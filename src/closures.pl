%%% PeTTa closures %%%
% Only the compiler installs code. Invocations use ordinary Prolog clauses
% and existing partial applications. The two tables describe enforced
% arrows on generated names and the shared adapter for each result type.
:- use_module(library(assoc), [list_to_assoc/2, get_assoc/3]).
:- dynamic guarded_lambda/3, arrow_adapter/2.

compile_lambda(Args, Body, Contract, Out) :-
    next_lambda_name(F),
    lambda_captures(Args, Body, Free),
    append(Free, Args, FullArgs),
    length(Free, K),
    install_lambda([=,[F|FullArgs],Body], K, Contract, Clause),
    maybe_print_compiled_clause(F, ['|->',Args,Body], Clause),
    ( Free == [] -> Out = F ; Out = partial(F,Free) ).

% Each clause invocation gets fresh variables. Pass only cells shared with
% the enclosing form into its generated head, in order of first free use.
% An eval of run-time data has no enclosing source. Its free variables are
% existing cells, even when unbound.
lambda_captures(Args, Body, Captures) :-
    lambda_free(Args, Body, Free),
    ( Free == [] -> Captures = []
    ; nb_current(petta_translation, unit(Head, Source, _, Locals))
      -> ( var(Locals) -> unit_locals(Head, Source, Locals) ; true ),
         exclude(scope_member(Locals), Free, Captures)
    ; Captures = Free ).

% Compute once per source unit, only if a lambda needs it. In this view a
% lambda contributes each free variable once. Direct uses count twice so
% that only a name private to one child lambda can be a singleton.
unit_locals(Head, Source, Locals) :-
    ( Head = [_|Args] -> maplist(pattern_view(_), Args, Patterns) ; Patterns = [] ),
    scope_view(Source, View, _),
    term_singletons(unit(Patterns,View), Singletons),
    scope_set(Singletons, Locals).

% Small sets are common. Index larger ones once, keeping the order of the
% original variable list for the generated clause.
scope_set([], empty) :- !.
scope_set([X], one(X)) :- !.
scope_set(Vars, many(Tree)) :-
    maplist(scope_key, Vars, Keys), list_to_assoc(Keys, Tree).

scope_key(V, V-true).
scope_member(one(X), V) :- V == X.
scope_member(many(Tree), V) :- get_assoc(V, Tree, _).

lambda_free(Args, Body, Free) :-
    scope_view(Body, View, _),
    term_variables(View, All),
    term_variables(Args, Params),
    scope_set(Params, Bound), exclude(scope_member(Bound), All, Free).

% Only executable lambda parameters shadow names. Quotation, stored data
% and Atom inputs keep their original variables, even in lambda-shaped data.
scope_view(Term, View, Found) :-
    ( var(Term) -> View = cell(Term, Term)
    ; Term = [H|T], is_list(T)
      -> ( H == '|->', T = [Args,Body] -> Found = true, lambda_free(Args,Body,View)
         ; (H == quote ; H == eval), T = [_] -> View = data(T,T)
         ; (H == 'add-atom' ; H == 'remove-atom'), T = [S,A]
           -> scope_view(S, SV, Found), View = stored(SV,A,A)
         ; H == match, T = [S,P,B]
           -> scope_view(S, SV, Found), scope_view(B, BV, Found), View = match(SV,P,P,BV)
         ; H == case, T = [Key,Cases], is_list(Cases)
           -> scope_view(Key, KV, Found), maplist(case_view(Found), Cases, Arms),
              View = case(KV,Arms)
         ; scope_view(H, Op, Found),
           maplist(scope_child(Nested), T, Views),
           ( var(Nested) -> View = [Op|Views]
           ; Found = true, scope_inputs(H, T, Views, Inputs), View = [Op|Inputs] ) )
    ; View = Term ).

scope_child(Found, Term, View) :- scope_view(Term, View, Found).

case_view(Found, Case, View) :-
    ( nonvar(Case), Case = [Pattern,Body]
      -> pattern_view(Found, Pattern, PV), scope_view(Body, BV, Found),
         View = arm(PV,BV)
    ; scope_view(Case, View, Found) ).

% A lambda-shaped pattern is data. A lambda in a callable constraint runs.
pattern_view(Found, Pattern, View) :-
    ( var(Pattern) -> View = cell(Pattern,Pattern)
    ; is_list(Pattern) ->
        pattern_kind(Pattern, Kind),
        ( Kind == call -> scope_view(Pattern, View, Found)
        ; maplist(pattern_view(Found), Pattern, View) )
    ; View = Pattern ).

scope_inputs(F, Args, Views, Inputs) :-
    ( atom(F), length(Args, N), read_obs(scope_held(F,N), Held), Held \== []
      -> scope_inputs(Args, Views, 0, Held, Inputs)
    ; Inputs = Views ).

scope_inputs([], [], _, _, []).
scope_inputs([A|As], [V|Vs], I, Held, [X|Xs]) :-
    ( Held = [I|Rest] -> X = data(A,A) ; X = V, Rest = Held ),
    J is I+1, scope_inputs(As,Vs,J,Rest,Xs).

%Generate a readable name, with a shared counter for lambdas compiled in workers:
next_lambda_name(Name) :- flag(lambda_counter, Prev, Prev + 1),
                          N is Prev + 1,
                          format(atom(Candidate), 'lambda_~d', [N]),
                          ( ( fun(Candidate) ; current_predicate(Candidate/_) ; declaration(Candidate, _) )
                            -> next_lambda_name(Name)
                            ; Name = Candidate ).

% Only a single, concrete arrow shared by all applicable declarations
% supplies a contract for the returned value. Atom still holds the body.
declared_body_mode(F,N,Mode) :-
    A is N+1,
    findall(T, (declaration(F,Row), is_list(Row), Row = [Op|Ts],
                Op == (->), length(Ts,A), last(Ts,T)), Results),
    ( member(T,Results), T == 'Atom' -> Mode = held
    ; sort(Results,[Arrow]), concrete_arrow(Arrow)
      -> Mode = arrow(Arrow)
    ; Mode = evaluated ).

concrete_arrow(Type) :- ground(Type), is_list(Type), Type = [->,_|_].

% Enforce an arrow on the callable, without running it at creation.
% For a literal lambda put the same checks in the generated clause itself.
% Other producers can return any callable, including a partial or a choice.
translate_arrow(Body, Type, Goals, Out) :-
    ( nonvar(Body), Body = [H,Args,Expr], H == '|->', is_list(Args),
      Type = [->,_|More], same_length(Args, More),
      read_obs(rule_dispatch(H,2),none)
      -> Goals = [], compile_lambda(Args, Expr, Type, Out)
    ; translate_expr(Body, Steps, Value),
      adapter_for(Type, Adapter),
      append(Steps, [guard_return(Adapter,Value,Out)], Goals) ).

adapter_for(Type,F) :- arrow_adapter(Type,F), !.
adapter_for(Type,F) :-
    Type = [->,_|More], same_length(More,Args),
    next_lambda_name(F),
    append(Args,[Out],All), Head =.. [F,Callable|All],
    guarded_call(Type,Args,Value,reduce([Callable|Args],Value),Out,Conj),
    assertz((Head :- Conj)), register_fun(F),
    assertz(guarded_lambda(F,1,Type)), assertz(arrow_adapter(Type,F)).

% If the body itself returns a function, deliver its guarded value. Resolve
% the next adapter during compilation so applying the closure installs no code.
guarded_call([->|Types], Args, Value, Body, Out, Conj) :-
    append(Domains,[Range],Types),
    maplist(contract_goal,Args,Domains,Checks),
    ( concrete_arrow(Range)
      -> adapter_for(Range, Adapter), Return = guard_return(Adapter,Value,Out)
    ; Out = Value, contract_goal(Value,Range,Return) ),
    append(Checks,[Body,Return],Goals),
    goals_list_to_conj(Goals,Conj).

contract_goal(Value,Type,Goal) :-
    type_spec(Type,Spec),
    ( unchecked_spec(Spec) -> Goal = true
    ; ground_type_check(Value,Type,Goal) ).

% Preserve existing type evidence and identity. In particular a declaration
% for a different function type cannot be replaced by the requested one.
guard_return(Adapter, Value, Out) :-
    arrow_adapter(Type,Adapter),
    ( get_type_candidate(Value, _) ->
        once(get_type_candidate(Value, Type)), Out = Value
    ; Type = [->|Ts], length(Ts,A),
      ( atom(Value) -> arity(Value,A)
      ; nonvar(Value), Value = partial(Base,Args), atom(Base), is_list(Args),
        length(Args,K), N is A+K, arity(Base,N),
        \+ guarded_lambda(Base,_,_), compatible_partial(Base,N,Args,Ts) ),
      Out = partial(Adapter,[Value]) ).

% A partial can carry a declaration even when get-type has no result for
% the partial itself. Keep type variables shared with the captured inputs.
compatible_partial(Base,Arity,Args,Remaining) :-
    findall(Ts, (declaration(Base,Row), is_list(Row), Row = [Op|Ts],
                 Op == (->), length(Ts,Arity)), Choices),
    ( Choices == [] -> true
    ; once((member(Types,Choices), same_length(Args,Used),
            append(Used,Remaining,Types), maplist(type_spec,Used,Checks),
            maplist(value_type_matches,Args,Checks))) ).
