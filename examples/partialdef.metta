(= (mp $a $b) (+ $a $b))

!(test (mp 1 1) 2)

(= (.. $f1 $f2 $arg) ($f1 ($f2 $arg)))

(= (plus1times2 $x) (.. (* 2) (+ 1) $x))

!(test (plus1times2 1) 4)
