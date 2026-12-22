/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.TablesA
import Star52.TablesB
import Star52.TablesC
import Star52.TablesD

/-!
# The tables are correct (checked by the kernel)

The tables are in four files, and the long ones are checked in parts, to save time and memory.
-/

set_option maxRecDepth 100000

namespace Star52

theorem cases_length : cases.length = 3653 := by decide +kernel

end Star52
