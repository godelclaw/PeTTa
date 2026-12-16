:- ensure_loaded('../src/metta').
:- use_module(library(plunit)).
:- set_test_options([load(always)]).

:- begin_tests(closures).

program(Source, Answers) :- user:process_metta_string(Source, Answers).

test(private_temporaries_in_a_query_and_a_stored_body) :-
    program("(= (cl_pair $k)
                (let $f (|-> ($x) (let $y (+ $k $x) $y)) (pair ($f 1) ($f 2))))
             !(let $k 7 (let $f (|-> ($x) (let $y (+ $k $x) $y)) (pair ($f 1) ($f 2))))
             !(cl_pair 7)", Results),
    assertion(Results == [[pair,8,9],[pair,8,9]]).

test(pattern_and_match_temporaries) :-
    program("(cl_row 1 A) (cl_row 2 B)
             !(let $f (|-> ($x) (match &self (cl_row $x $y) $y)) (pair ($f 1) ($f 2)))
             !(let $f (|-> ($x) (let* (((p $t) (p $x)) ($z (+ $t 1))) $z))
                   (pair ($f 1) ($f 2)))",Results),
    assertion(Results == [[pair,'A','B'],[pair,2,3]]).

test(open_outputs_share_within_one_invocation) :-
    program("!(let $f (|-> ($x) (p $y $y)) (pair ($f 1) ($f 2)))", [Pair]),
    assertion(Pair =@= [pair,[p,A,A],[p,B,B]]).

test(later_input_and_outer_output) :-
    program("!(let $f (|-> ($x) (p $k $x)) (let $j $k (let $j 7 ($f 1))))
             !(let $f (|-> ($x) (let $y $x $y)) (pair ($f 3) $y))
             !(let $f (|-> ($x) (let $y $x $y)) (pair ($f 3) ($f 4) $y))", Results),
    assertion(Results == [[p,7,1],[pair,3,3]]).

test(sibling_free_names_share_but_formals_shadow) :-
    program("!(let $f (|-> ($x) (let $t $x $t))
                (let $g (|-> ($y) (p $t $y)) (pair ($f 1) ($g 2))))
             !(let $f (|-> ($x) (let $t $x $t))
                (let $g (|-> ($t) (+ $t 3)) (pair ($f 1) ($f 2) ($g 4))))", Results),
    assertion(Results == [[pair,1,[p,1,2]],[pair,1,2,7]]).

test(escaping_lambda_keeps_the_right_activation) :-
    program("!(let $f (|-> ($x) (let $t $x (box (|-> ($y) (p $t $y)))))
                (let (box $g) ($f 1) (let (box $h) ($f 2) (pair ($g a) ($h b)))))", Results),
    assertion(Results == [[pair,[p,1,a],[p,2,b]]]).

test(closed_role_and_first_use_order) :-
    program("!(let $f (|-> ($x) (let $y $x $y)) (is-ground $f))
             !(let $a 1 (let $b 2 (|-> ($x) (p $b $a $b $x))))", [true,Closure]),
    Closure = partial(_,Args), assertion(Args == [2,1]).

test(held_data_does_not_bind_parameters) :-
    program("!(let $f (|-> ($x) (let $t $x $t))
                (let $r ($f 1) (quote (|-> ($t) $t))))
             !(let $f (|-> ($x) (let $t $x $t))
                (let $r ($f 2) (let $u (add-atom &self (cl_store (|-> ($t) $t)))
                    (match &self (cl_store $w) $w))))", Results),
    assertion(Results == [['|->',[1],1],['|->',[2],2]]).

test(case_pattern_shares_cells_with_the_selected_closure) :-
    program("!(let $f (case (quote (|-> (p) q))
                       (((|-> ($a) $b) (|-> ($z) (pair $a $z)))))
                ($f 1))
             !(let $f (|-> ($x) (let $t $x $t)) (let $u ($f 1)
                (case (quote (|-> (2) 2)) (((|-> ($t) $t) yes) ($_ no)))))", Results),
    assertion(Results == [[pair,p,1],no]).

test(lambda_in_a_head_constraint_has_private_locals) :-
    program("(= (cl_twice $f) (pair ($f 1) ($f 2)))
             (= (cl_pattern (cl_twice (|-> ($x) (let $y (+ $x 1) $y)))) ok)
             !(cl_pattern (pair 2 3))
             !(collapse (cl_pattern (pair 2 2)))", Results),
    assertion(Results == [ok,[]]).

test(case_constraints_follow_changes_to_callability) :-
    program("(= (cl_select_pattern)
                (case (pair (item 1 a) (item 2 b))
                  (((cl_constraint (|-> ($x) (item $x $y))) yes) ($_ no))))
             !(cl_select_pattern)
             !(add-atom &self (= (cl_constraint $f) (pair ($f 1) ($f 2))))
             !(cl_select_pattern)
             !(remove-atom &self (= (cl_constraint $f) (pair ($f 1) ($f 2))))
             !(cl_select_pattern)", Results),
    assertion(Results == [no,true,yes,true,no]).

test(generated_names_skip_literal_declarations) :-
    flag(lambda_counter, Prev, Prev),
    Next is Prev + 1,
    format(string(Source),
           "(: $proof (Member A B))
            (: lambda_~d (-> Number Atom))
            !(let $f (|-> ($x) (+ $x 1)) ($f 1))", [Next]),
    program(Source, Results),
    assertion(Results == [2]).

test(changing_atom_demand_refreshes_scope) :-
    program("(= (cl_hold $x) $x)
             (= (cl_join $n) (let $f (|-> ($x) (let $t $x $t))
                (let $v ($f $n) (cl_hold (|-> ($t) $t)))))
             !(get-metatype (cl_join 1))
             !(add-atom &self (: cl_hold (-> Atom %Undefined%)))
             !(cl_join 2)
             !(remove-atom &self (: cl_hold (-> Atom %Undefined%)))
             !(get-metatype (cl_join 3))", Results),
    assertion(Results == ['Grounded',true,['|->',[2],2],true,'Grounded']).

test(eval_keeps_external_cells) :-
    program("!(let $f (eval (|-> ($x) (p $k $x))) (let $k 7 ($f 1)))
             !(let $f (eval (|-> ($x) (let $t $x $t))) (let $r ($f 3) (pair $r $t)))", Results),
    assertion(Results == [[p,7,1],[pair,3,3]]).

test(sealed_keeps_a_preexisting_constraint) :-
    program("!(let $f (|-> ($x) (sealed ($t) (let $t $x $t))) (let $t 7 ($f 2)))
             !(let $f (|-> ($x) (sealed ($t) (let $t $x $t))) (pair ($f 1) ($f 2)))", Results),
    assertion(Results == [[pair,1,2]]).

test(maker_choice_is_shared_across_calls) :-
    program("(= (cl_choose $k) (|-> ($x) (left $k $x)))
             (= (cl_choose $k) (|-> ($x) (right $k $x)))
             !(let $f (cl_choose 7) (pair ($f 1) ($f 2)))", Results),
    msort(Results, Sorted),
    assertion(Sorted == [[pair,[left,7,1],[left,7,2]],[pair,[right,7,1],[right,7,2]]]).

test(pure_partials_also_choose_once) :-
    program("(= (cl_offset) (+ 1)) (= (cl_offset) (+ 10))
             !(let $f (cl_offset) (pair ($f 1) ($f 2)))", Results),
    msort(Results, Sorted), assertion(Sorted == [[pair,2,3],[pair,11,12]]).

test(duplicate_makers_retain_multiplicity) :-
    program("(= (cl_equal $k) (|-> ($x) (+ $k $x)))
             (= (cl_equal $k) (|-> ($x) (+ $k $x)))
             !(let $f (cl_equal 7) (pair ($f 1) ($f 2)))", Results),
    assertion(Results == [[pair,8,9],[pair,8,9]]).

test(the_body_can_still_choose_independently) :-
    program("(= (cl_actions $k) (|-> ($x) (superpose ((left $x) (right $k)))))
             !(let $f (cl_actions 7) (pair ($f 1) ($f 2)))", Results),
    msort(Results, Sorted),
    assertion(Sorted == [[pair,[left,1],[left,2]], [pair,[left,1],[right,7]],
                         [pair,[right,7],[left,2]], [pair,[right,7],[right,7]]]).

test(creation_and_body_effects) :-
    program("(= (cl_build $k) (let $u (add-atom &self (cl_built $k))
                            (|-> ($x) (let $v (add-atom &self (cl_called $x)) (+ $k $x)))))
             !(let $f (cl_build 7) (pair ($f 1) ($f 2)))
             !(let $f (cl_build 8) unused)
             !(collapse (match &self (cl_built $k) $k))
             !(collapse (match &self (cl_called $x) $x))", [Pair,Unused,Built,Called]),
    assertion(Pair == [pair,8,9]), assertion(Unused == unused),
    msort(Built,B), msort(Called,C),
    assertion(B == [7,8]), assertion(C == [1,2]).

test(an_extra_argument_does_not_enter_the_shorter_body) :-
    program("(= (cl_side $k) (let $u (add-atom &self cl_ran) (|-> ($x) (+ $k $x))))
             !(catch (cl_side 7 9))
             !(collapse (match &self cl_ran cl_ran))
             !((cl_side 7) 9)
             !(collapse (match &self cl_ran cl_ran))", Results),
    assertion(Results == [['Error',domain_error(function_input_arities(cl_side,[1]),2),none],
                          [],16,[cl_ran]]).

test(zero_argument_closure_requires_invocation) :-
    program("(= (cl_thunk $k) (|-> () (let $u (add-atom &self cl_tick) $k)))
             !(let $f (cl_thunk 7) unused)
             !(collapse (match &self cl_tick cl_tick))
             !((cl_thunk 8))
             !(collapse (match &self cl_tick cl_tick))", Results),
    assertion(Results == [unused,[],8,[cl_tick]]).

test(flat_and_grouped_calls_can_select_different_equations) :-
    program("(= (cl_select $k) (|-> ($x) (+ $k $x)))
             (= (cl_select $k $x) direct)
             !(cl_select 7 9)
             !((cl_select 7) 9)", Results),
    assertion(Results == [direct,16]).

test(arrow_results_are_checked_where_the_maker_returns) :-
    program("(: cl_direct (-> Number (-> Number Number)))
             (= (cl_direct $k) (|-> ($x) (+ $k $x)))
             (: cl_bound (-> Number (-> Number Number)))
             (= (cl_bound $k) (let $f (|-> ($x) (+ $x $k)) $f))
             (: cl_body (-> Number (-> Number Number)))
             (= (cl_body $k) (let $y $k (|-> ($x) (+ $x $y))))
             (: cl_add (-> Number (-> Number Number)))
             (= (cl_add $k) (+ $k))
             !(let $f (cl_direct 7) ($f 2))
             !(let $f (cl_bound 7) ($f 2))
             !((cl_body 7) 2)
             !((cl_add 7) 2)",Results),
    assertion(Results == [9,9,9,9]).

test(nested_arrow_delivers_a_typed_closure) :-
    program("(: cl_make2 (-> Number (-> Number (-> Number Number))))
             (= (cl_make2 $a) (|-> ($b) (|-> ($c) (+ $a (+ $b $c)))))
             !(((cl_make2 1) 2) 3)
             !(get-type ((cl_make2 1) 2))
             !(collapse (((cl_make2 1) bad) 3))
             !(collapse (((cl_make2 1) 2) bad))", Results),
    assertion(Results == [6,[->,'Number','Number'],[],[]]).

test(nested_arrow_checks_a_computed_callable_before_effects) :-
    program("(: cl_factory (-> Number (-> Number (-> Number Number))))
             (= (cl_factory $a)
                (let $f (|-> ($b) (|-> ($c)
                   (let $u (add-atom &self (cl_inner $c)) (+ $a (+ $b $c))))) $f))
             !(collapse (((cl_factory 1) 2) bad))
             !(collapse (((cl_factory 1) 2) 3))
             !(collapse (match &self (cl_inner $x) $x))", Results),
    assertion(Results == [[],[6],[3]]).

test(nested_arrow_retains_partial_evidence_and_checks_results) :-
    program("(: cl_staged (-> (-> Number (-> Number Number Number))))
             (= (cl_staged) (|-> ($a) (|-> ($b $c) (+ $a (+ $b $c)))))
             !(let $f (reduce (cl_staged)) (let $g ($f 1)
                (let $h ($g 2) (pair (get-type $h) ($h 3)))))
             !(collapse (let $g ((cl_staged) 1) (let $h ($g 2) ($h bad))))", Results),
    assertion(Results == [[pair,[->,'Number','Number'],6],[]]).

test(nested_arrow_rejects_bad_results_and_conflicting_evidence) :-
    program("(: cl_text_inner (-> String String))
             (= (cl_text_inner $s) $s)
             (: cl_nested (-> (-> Number (-> Number Number))))
             (= (cl_nested) (|-> ($n) (|-> ($x) bad)))
             (: cl_bad_inner (-> (-> Number (-> Number Number))))
             (= (cl_bad_inner) (|-> ($n) cl_text_inner))
             !(collapse (((cl_nested) 1) 2))
             !(collapse ((cl_bad_inner) 1))", Results),
    assertion(Results == [[],[]]).

test(reject_bad_input_before_entering_a_returned_function) :-
    program("(: cl_guarded (-> Number (-> Number Number)))
             (= (cl_guarded $n) (|-> ($x) (let $u (add-atom &self (cl_hit $x)) $n)))
             !(collapse (let $f (cl_guarded 7) ($f bad)))
             !(collapse (let $f (cl_guarded 7) ($f 2)))
             !(collapse (match &self (cl_hit $v) $v))",Results),
    assertion(Results == [[],[7],[2]]).

test(reject_bad_return_wrong_arity_and_plain_data) :-
    program("(: cl_bad (-> Number (-> Number Number)))
             (= (cl_bad $n) (|-> ($x) bad))
             (: cl_wide (-> Number (-> Number Number)))
             (= (cl_wide $n) (|-> ($x $y) (+ $n $y)))
             (: cl_data (-> Number (-> Number Number)))
             (= (cl_data $n) $n)
             !(collapse ((cl_bad 7) 2))
             !(collapse (cl_wide 7))
             !(collapse (cl_data 7))",Results),
    assertion(Results == [[],[],[]]).

test(existing_function_evidence_and_identity) :-
    program("(: cl_num (-> Number Number)) (= (cl_num $n) $n)
             (: cl_str (-> String String)) (= (cl_str $s) $s)
             (: cl_pass (-> (-> Number Number) (-> Number Number)))
             (= (cl_pass $f) $f)
             (: cl_wrong (-> (-> Number Number))) (= (cl_wrong) cl_str)
             !(== (cl_pass cl_num) cl_num)
             !(collapse (cl_wrong))",Results),
    assertion(Results == [true,[]]).

test(guarded_partial_retains_its_remaining_type) :-
    program("(: cl_sum (-> Number (-> Number Number Number)))
             (= (cl_sum $k) (|-> ($x $y) (+ $k (+ $x $y))))
             !(let $f (cl_sum 3) (let $g ($f 4) (get-type $g)))
             !(let $f (cl_sum 3) (let $g ($f 4) ($g 5)))
             !(collapse (let $f (cl_sum 3) (let $g ($f 4) ($g bad))))",Results),
    assertion(Results == [[->,'Number','Number'],12,[]]).

test(result_declaration_tracks_live_edits) :-
    program("(= (cl_live $k) (|-> ($x) (+ $k $x)))
             !(let $f (cl_live 7) (get-type $f))
             !(add-atom &self (: cl_live (-> Number (-> Number Number))))
             !(let $f (cl_live 7) (get-type $f))
             !(let $f (cl_live 7) ($f 2))
             !(remove-atom &self (: cl_live (-> Number (-> Number Number))))
             !(let $f (cl_live 7) (get-type $f))",Results),
    assertion(Results == ['%Undefined%',true,[->,'Number','Number'],9,true,'%Undefined%']).

test(incompatible_partial_does_not_run_the_callee) :-
    program("(: cl_text (-> String String String))
             (= (cl_text $s $x) (let $u (add-atom &self cl_touched) $s))
             (: cl_conflict (-> (-> Number Number)))
             (= (cl_conflict) (cl_text \"a\"))
             !(collapse (let $f (cl_conflict) ($f 1)))
             !(collapse (match &self cl_touched cl_touched))
             (: cl_compatible (-> (-> String String)))
             (= (cl_compatible) (cl_text \"a\"))
             !(let $f (cl_compatible) ($f \"b\"))", Results),
    assertion(Results == [[],[],"a"]).

test(one_type_variable_connects_captured_and_remaining_arguments) :-
    program("(: cl_poly (-> $t $t $t))
             (= (cl_poly $x $y) $y)
             (: cl_bad_poly (-> (-> Number Number)))
             (= (cl_bad_poly) (cl_poly \"a\"))
             !(collapse (cl_bad_poly))
             (: cl_good_poly (-> (-> Number Number)))
             (= (cl_good_poly) (cl_poly 7))
             !((cl_good_poly) 2)",Results),
    assertion(Results == [[],2]).

test(number_guard_retains_symbolic_evidence) :-
    program("(: cl_n Number)
             (: cl_numerical (-> (-> Number Number)))
             (= (cl_numerical) (|-> ($x) $x))
             !((cl_numerical) cl_n)
             !(collapse ((cl_numerical) \"wrong\"))", Results),
    assertion(Results == [cl_n,[]]).

:- end_tests(closures).
