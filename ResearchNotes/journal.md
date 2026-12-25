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
```


# Day 2 — Propositional Logic and Quantifiers

**Date:** December 24, 2026

## 1. Learning Objectives

- Understand propositions as types and proofs as terms (Curry–Howard correspondence).
- Learn how to construct and decompose logical conjunctions and disjunctions.
- Work with universal and existential quantifiers.
- Become familiar with Lean tactics for propositional reasoning.

## 2. Concepts Covered

### 2.1 Propositions and Proofs

Lean represents propositions as types, and a proof of a proposition as a term inhabiting that type.

This is the foundation of the Curry–Howard correspondence:

- Proposition ↔ Type
- Proof ↔ Term
- Proving a proposition ↔ Constructing a term

### 2.2 Conjunction — `P ∧ Q`

To prove `P ∧ Q`, we must prove both `P` and `Q`.

```lean
theorem and_example (P Q : Prop) (hP : P) (hQ : Q) :
    P ∧ Q := by
  constructor
  · exact hP
  · exact hQ
```

To extract the components of a conjunction, we can use:

- `h.1` — first component
- `h.2` — second component

### 2.3 Disjunction — `P ∨ Q`

To prove `P ∨ Q`, it is sufficient to prove either `P` or `Q`.

```lean
theorem or_example (P Q : Prop) (hP : P) :
    P ∨ Q := by
  left
  exact hP
```

To use a disjunction as a hypothesis, we reason by cases:

```lean
theorem or_elimination (P Q R : Prop)
    (h : P ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  cases h with
  | inl hP => exact hp hP
  | inr hQ => exact hq hQ
```

### 2.4 Universal Quantifier — `∀`

A universal statement requires a proof for an arbitrary element.

```lean
theorem forall_example : ∀ n : Nat, n + 0 = n := by
  intro n
  simp
```

The `intro` tactic introduces an arbitrary natural number into the proof context.

### 2.5 Existential Quantifier — `∃`

To prove an existential statement, we provide a witness and prove that it satisfies the required property.

```lean
theorem exists_example : ∃ n : Nat, n > 5 := by
  use 6
  omega
```

The `use` tactic supplies the witness.

## 3. Exercises Completed

All five exercises were solved successfully.

### Exercise 1 — Conjunction Introduction

```lean
theorem exercise1 (P Q : Prop) (hP : P) (hQ : Q) :
    P ∧ Q := by
  constructor
  · exact hP
  · exact hQ
```

### Exercise 2 — Disjunction Introduction

```lean
theorem exercise2 (P Q : Prop) (hQ : Q) :
    P ∨ Q := by
  right
  exact hQ
```

### Exercise 3 — Disjunction Elimination

```lean
theorem exercise3 (P Q R : Prop) (h : P ∨ Q)
    (hp : P → R) (hq : Q → R) : R := by
  cases h with
  | inl hP => exact hp hP
  | inr hQ => exact hq hQ
```

### Exercise 4 — Universal Quantification

```lean
theorem exercise4 : ∀ n : Nat, n + 0 = n := by
  intro n
  exact Nat.add_zero n
```

This exercise also demonstrated how to reuse an existing Mathlib theorem.

### Exercise 5 — Existential Quantification

```lean
theorem exercise5 : ∃ n : Nat, n > 100 := by
  use 101
  norm_num
```

## 4. Final Challenge — Commutativity of Conjunction

Proved that conjunction is commutative:

```lean
theorem and_commutativity (P Q : Prop) :
    P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.2
  · exact h.1
```

An alternative proof using pattern matching:

```lean
theorem and_commutativity' (P Q : Prop) :
    P ∧ Q → Q ∧ P := by
  intro ⟨hP, hQ⟩
  exact ⟨hQ, hP⟩
```

Both proofs are valid.

## 5. Key Learnings

1. Conjunction corresponds to constructing a pair of proofs.
2. Disjunction corresponds to choosing one of two alternatives.
3. Universal quantification requires reasoning about an arbitrary element.
4. Existential quantification requires providing a concrete witness.
5. `constructor` builds logical structures by splitting goals.
6. `cases` decomposes hypotheses into their constituent cases.
7. `intro`, `exact`, `left`, `right`, and `use` are fundamental tactics for propositional reasoning.
8. Lean's logical structures have a close correspondence with ordinary programming-language data structures.

## 6. Research Reflections

The Curry–Howard correspondence provides a powerful conceptual connection between logic, mathematics, and programming languages.

The relationship between logical conjunction and pairs, and between existential statements and witnesses, is particularly useful for understanding how Lean represents mathematical reasoning computationally.

This is also relevant to AI-assisted theorem proving: a model must learn to decompose a logical goal into smaller proof obligations and construct valid proof terms that satisfy Lean's kernel.

## 7. Questions for Further Exploration

- How do inductive types relate to logical propositions?
- How does Lean implement existential quantification internally?
- How can theorem decomposition help an AI system generate proofs more reliably?
- How do dependent types extend the Curry–Howard correspondence?

## 8. Next Steps

Day 3: Implication, Negation, and Proof Strategies.

Planned topics:

- Implication introduction and elimination.
- Negation as implication to `False`.
- Direct proofs of negation.
- Proof by contradiction.
- Constructive versus classical reasoning.

# Day 3 — Implication and Negation

## Topics
- Implication introduction and elimination
- Negation as implication to False
- Direct proofs of negation
- Proof by contradiction
- Double negation
- Arithmetic contradictions with omega

## Key insight
Negation is not a separate mysterious operation:
it is a function from a proposition to False.

## Questions
- When is a direct proof easier than proof by contradiction?
- Which logical principles require classical reasoning?
- How does Lean represent contradiction in its proof terms?

## Next
Study universal and existential reasoning in more depth,
then move toward induction.
