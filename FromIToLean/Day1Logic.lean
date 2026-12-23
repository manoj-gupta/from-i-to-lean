module

import Mathlib

/-!
Basic logic theorems in Lean.
-/

public section

-- Refelexivity
theorem equality_one (a : Nat) : a = a := by
  rfl

-- A concrete equality
theorem equality_two : 2 + 2 = 4 := by
  rfl

-- A less obvious equality
theorem equality_three (a : Nat) : a + 0 = a := by
  simp

-- An example of implication
theorem implication_example (P : Prop)
    (h : P) : P := by
  exact h

-- Transitivity of implication
theorem implication_transitivity
    (P Q R : Prop)
    (h1 : P → Q)
    (h2 : Q → R) :
    P → R := by
  intro hp
  -- hp : P
  -- goal: R
  apply h2
  -- hp : P
  -- goal: Q
  apply h1
  -- hp : P
  -- goal: P
  exact hp
  -- done

-- Commutativity of addition
theorem addition_commutativity (a b : Nat) :
    a + b = b + a := by
    omega

-- reflexivity example
theorem ex1 (n : Nat) : n = n := by
  rfl

-- Simplification example
theorem ex2 (n : Nat) : n + 0 = n := by
  simp

-- Successor simplification example
theorem ex3 (n : Nat) : n + 1 = Nat.succ n := by
  simp

-- Modus ponens example
theorem ex4 (P Q : Prop) (h1 : P → Q) (h2 : P) : Q := by
    apply h1
    exact h2

theorem equality_transitivity (a b c : Nat)
    (h1 : a = b) (h2 : b = c) : a = c := by
    rw [h1, h2]
