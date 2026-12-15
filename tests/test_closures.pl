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

:- end_tests(closures).
