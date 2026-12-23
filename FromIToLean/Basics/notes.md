# Lean Day 1 Notes

## Module and Imports

- `module` enables the module system. A module name can be omitted in a source file; Lean derives it from the file path.
- `import Mathlib` imports the Mathlib library for use in the file.
- `/-! ... -/` defines a module documentation comment.

## Theorems

- `theorem name : statement := by` declares a theorem and provides a tactic proof.
- `public theorem` exposes the theorem when module declarations are otherwise kept private.
- `(a b : Nat)` declares natural-number arguments.

## Tactics

- `rfl` means **reflexivity**. It proves that two expressions are definitionally equal.
- `norm_num` means **normalize numerals**. It evaluates concrete numeric expressions and proves numerical equations.
- `omega` is a decision procedure for linear arithmetic. It uses hypotheses and arithmetic constraints to prove a goal.
- `simp` means **simplify**. It rewrites expressions using known simplification rules.
- `rw [h1, h2]` means **rewrite**. It replaces expressions using the given hypotheses or equations, from left to right.
- `intro hp` introduces the assumption on the left side of an implication and names it `hp`.
- `apply h` works backward from a goal by using a hypothesis or theorem ending in the goal.
- `exact h` finishes the current goal when `h` is already a proof of it.

## Examples

```lean
theorem fifth (a : Nat) : a = a := by
  rfl

theorem addition_commutativity (a b : Nat) :
  a + b = b + a := by
  omega
```

## Logic

- `Prop` is the type of propositions: statements that can be proved true.
- `P → Q` means `P` implies `Q`. It is proved by assuming `P` and producing `Q`.
- A hypothesis is an assumption with a proof, for example `h : P`.
- `exact h` uses `h` directly when it matches the current goal.
- `intro hp` changes a goal `P → R` into the hypothesis `hp : P` and the goal `R`.
- `apply h2` is used backward: if `h2 : Q → R`, it changes the goal `R` into `Q`.
- `apply h1` can then change `Q` into `P` when `h1 : P → Q`.

```lean
theorem implication_example (P : Prop)
    (h : P) : P := by
  exact h

theorem implication_transitivity
    (P Q R : Prop)
    (h1 : P → Q)
    (h2 : Q → R) :
    P → R := by
  intro hp
  apply h2
  apply h1
  exact hp
```

This proves transitivity of implication: if `P → Q` and `Q → R`, then `P → R`.

## Equality and Rewriting

- `rfl` proves an equality when both sides are definitionally equal.
- `simp` proves less direct equalities, such as `n + 0 = n`, using rewrite rules.
- `rw [h1, h2]` chains equalities by rewriting the goal:
  - `h1 : a = b` replaces `a` with `b`.
  - `h2 : b = c` replaces `b` with `c`.
  - The resulting goal is `c = c`, which `rw` can close by reflexivity.
- `h1.trans h2` combines `h1 : a = b` and `h2 : b = c` into `a = c`.

```lean
theorem equality_three (a : Nat) : a + 0 = a := by
  simp

theorem equality_transitivity (a b c : Nat)
    (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]

theorem equality_transitivity_alt (a b c : Nat)
    (h1 : a = b) (h2 : b = c) : a = c := by
  exact h1.trans h2
```

## Modus Ponens

Modus ponens says that from `P → Q` and `P`, we can conclude `Q`.

```lean
theorem modus_ponens (P Q : Prop)
    (h1 : P → Q) (h2 : P) : Q := by
  apply h1
  exact h2
```
