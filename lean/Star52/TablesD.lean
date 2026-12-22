/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Witness

/-! Tables checked by the kernel; see `Star52/Tables.lean`. -/

set_option maxRecDepth 100000

namespace Star52

theorem tab2 : beside (chkLines reps2) (joins (joins [[262, 419]] (three 9)) (two 10 2)) wit2 = true :=
  beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (by decide +kernel))

theorem tab2b : beside (chkLines reps2) (joins (joins [[262, 563]] (three 9)) (two 10 3)) wit2b = true :=
  beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (by decide +kernel))

theorem tab3 : beside (chkLines type3) (joins [[1427]] (threeAny 9)) wit3 = true := by decide +kernel

theorem tab3b : beside (chkLines reps3) (joins type3 (threeAny 10)) wit3b = true := by decide +kernel

theorem tabP : beside (chkMiss [pat0, pat1, pat2]) patterns witP = true := by decide +kernel

theorem tabE : beside (chkMiss (ends.map (pat0 ++ ·))) (joins (joins [pat0] (twoOf 7)) (twoOf 8))
    witE = true := by decide +kernel

theorem tabL : beside (chkLines [[262]]) linesOne witL = true := by decide +kernel

theorem tabM : beside (chkLines [[262, 419], [262, 563], [262, 275]]) linesTwo witM = true := by
  decide +kernel

end Star52
