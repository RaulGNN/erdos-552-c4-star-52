/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Witness

/-! Tables checked by the kernel; see `Star52/Tables.lean`. -/

set_option maxRecDepth 100000

namespace Star52

theorem tab0_1 : beside (chkLines reps0) (joins (joins [[189, 357, 669, 969]] (full 10)) (full 11))
    wit0_1 = true :=
  beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (beside_split 800 (by decide +kernel)
  (by decide +kernel))))

end Star52
