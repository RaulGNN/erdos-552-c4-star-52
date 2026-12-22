/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Witness

/-! Tables checked by the kernel; see `Star52/Tables.lean`. -/

set_option maxRecDepth 100000

namespace Star52

theorem tab1 : beside (chkLines reps1) (joins (joins [[262]] (three 9)) (full 11)) wit1 = true :=
  beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (by decide +kernel)))))

end Star52
