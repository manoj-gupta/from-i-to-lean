module

import Mathlib

/-!
Basic arithmetic theorems in Lean.
-/
public theorem first : 2 + 2 = 4 := by
  norm_num

theorem second : 3 + 4 = 7 := by
  norm_num

theorem third : 5 * 6 = 30 := by
  norm_num

theorem fourth : 10 - 3 = 7 := by
  norm_num

theorem fifth (a : Nat) : a = a := by
  rfl

theorem addition_commutativity (a b : Nat) :
  a + b = b + a := by
  omega
