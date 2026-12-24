# Day 1 — December 23, 2026

## Topics
- Lean 4 and Mathlib setup
- Propositions and proofs
- Reflexivity and equality
- Simplification
- Arithmetic tactics
- Implication and function application
- Equality rewriting and transitivity

## Key insight
Lean tactics construct proof terms, which are
independently checked by the Lean kernel.

## Conjunction and Data Structure

Conjunction behaves like a pair:

- Constructing `P ∧ Q` requires proofs of both `P` and `Q`.
- Eliminating `P ∧ Q` lets us extract either proof:
  - `.1` extracts `P`.
  - `.2` extracts `Q`.

```lean
theorem and_commutativity (P Q : Prop) :
    P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.2
  · exact h.1
