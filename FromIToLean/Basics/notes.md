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

## Examples

```lean
theorem fifth (a : Nat) : a = a := by
  rfl

theorem addition_commutativity (a b : Nat) :
  a + b = b + a := by
  omega
```
