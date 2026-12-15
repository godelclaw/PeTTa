; State both helpers’ arities explicitly, including the argument to division.

(= (div10 $d) (/ 10 $d))
(= (inc $n) (+ 1 $n))

!(test (div10 2)
       5)
!(test (inc 2)
       3)
