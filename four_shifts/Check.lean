import Finite

open FourShifts

#check FourShifts.degree_four
#print axioms FourShifts.prime_support
#print axioms FourShifts.support_nodup
#print axioms FourShifts.radical_iff
#print axioms FourShifts.degree_four
#print axioms FourShifts.countB_full
#print axioms FourShifts.countB_split

-- These are kernel-checked test cases, with no native decision procedure.
example : fullB 10 0 3 6 9 = false := by decide
example : splitB 10 0 3 6 9 = true := by decide
example : fullB 4 0 1 2 3 = true := by decide
example : splitB 18 0 1 2 17 = false := by decide

-- Numerical regression checks against direct enumeration of the small boxes.
#eval [0, 1, 2, 3, 4, 5, 7, 10, 13, 18].map fun h =>
  (h, countB splitB h, countB fullB h)
