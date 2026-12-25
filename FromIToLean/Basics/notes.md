# Lean Learning Notes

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
- Function application such as `hP hp` applies a proof-producing function to its required proof argument.
- `constructor` splits an `And` goal into its separate component goals.
- `left` chooses the left alternative of an `Or` goal.
- `right` chooses the right alternative of an `Or` goal.
- `cases h` examines an existing proof and handles each possible case.
- `inl hP` and `inr hQ` name the left and right cases of an `Or` proof in a `cases` pattern.
- `use value` supplies a witness for an `Exists` goal.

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

An implication can be viewed as a function between proofs: `h1 : P → Q` takes a proof `hp : P` and returns a proof `h1 hp : Q`. Function application can compose such proof transformations.

## Negation

In Lean, negation is defined through implication:

```text
¬ P = P → False
```

Thus, a proof of `¬ P` is a function that turns any proof of `P` into `False`, a contradiction.

```lean
theorem not_example (P : Prop)
    (h : ¬ P) (hp : P) : False := by
  exact h hp
```

Here, `h hp` applies `h : P → False` to `hp : P` to produce `False`.

For example, if `P` implies both `Q` and `¬ Q`, assuming `P` leads to a contradiction. Therefore `P` must be false:

```lean
theorem final_challenge (P Q : Prop)
    (h1 : P → Q) (h2 : P → ¬ Q) : ¬ P := by
  intro hp
  apply h2 hp
  exact h1 hp
```

After `intro hp`, the goal is `False`. Applying `h2 hp : ¬ Q` turns that into the goal `Q`, which `h1 hp` proves. The same contradiction can be written directly as `(h2 hp) (h1 hp) : False`.

`exact proof` supplies a complete proof of the current goal. `apply f` works backward from the goal and creates subgoals for the inputs needed by `f`; direct application such as `f argument` constructs the result by supplying an argument explicitly.

## The `intro` Tactic

`intro` introduces assumptions or arbitrary values based on the goal:

- For `P → Q`, `intro hP` introduces `hP : P`.
- For `∀ n : Nat, ...`, `intro n` introduces an arbitrary natural number.
- The name after `intro` is chosen by the user.

```lean
theorem intro_implication (P Q : Prop) : P → Q → P := by
  intro hP
  intro hQ
  exact hP

theorem forall_example : ∀ n : Nat, n + 0 = n := by
  intro n
  simp
```

For a goal such as `∀ n : Nat, P n → P n`, Lean distinguishes values and proofs:

- `n : Nat` is a natural-number value.
- `P n` is a proposition about `n`.
- `h : P n` is a proof of that proposition.

```lean
theorem intro_exercise (P : Nat → Prop) :
    ∀ n : Nat, P n → P n := by
  intro n
  intro h
  exact h
```

## Universal and Existential Quantifiers

`∀ n : Nat, P n` means that `P n` holds for every natural number. Prove it by introducing an arbitrary `n` with `intro n`.

```lean
theorem forall_example2 : ∀ n : Nat, n + 0 = n := by
  intro n
  exact Nat.add_zero n

theorem forall_example3 : ∀ n : Nat, 0 + n = n := by
  intro n
  exact Nat.zero_add n
```

`∃ n : Nat, P n` means that at least one natural number satisfies `P n`. Prove it by choosing a witness with `use`.

```lean
theorem exists_example : ∃ n : Nat, n > 5 := by
  use 6
  omega

theorem exists_example2 : ∃ n : Nat, n > 100 := by
  use 101
  omega
```

The existential witness can also be followed by `norm_num` when the remaining goal is a concrete numeric fact:

```lean
theorem exists_example3 : ∃ n : Nat, n > 100 := by
  use 101
  norm_num
```

- `omega` solves linear arithmetic goals involving variables, equations, and inequalities.
- `norm_num` proves concrete numeric expressions and facts.
- A universal statement is proved by handling an arbitrary value.
- An existential statement is proved by supplying a particular witness.

## Propositions and Proofs

- `P` represents a proposition: a mathematical statement that can be proved.
- `hP : P` represents a hypothesis or proof that `P` is true.
- Lean constructs proofs rather than evaluating propositions like Boolean values.

## Logical AND

`P ∧ Q` means both `P` and `Q` must be proved.

```lean
theorem and_intro (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  · exact hP
  · exact hQ
```

`constructor` creates one subgoal for `P` and one for `Q`. The subgoal order follows the order in the conclusion:

```lean
theorem reverse_and_intro (P Q : Prop) (hP : P) (hQ : Q) : Q ∧ P := by
  constructor
  · exact hQ
  · exact hP
```

From an existing `h : P ∧ Q`, extract its components with `.1` and `.2`:

```lean
theorem and_left (P Q : Prop) (h : P ∧ Q) : P := h.1

theorem and_right (P Q : Prop) (h : P ∧ Q) : Q := h.2
```

## Logical OR

`P ∨ Q` means at least one of `P` or `Q` must be proved. It is false only when both alternatives are false.

Use `left` to select the left alternative:

```lean
theorem or_left (P Q : Prop) (hP : P) : P ∨ Q := by
  left
  exact hP
```

Use `right` to select the right alternative:

```lean
theorem or_right (P Q : Prop) (hQ : Q) : P ∨ Q := by
  right
  exact hQ
```

If both proofs are available, either alternative may be chosen. If an existing `h : P ∨ Q` is uncertain, use `cases h` to handle both possibilities:

```lean
theorem reverse_or (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hP =>
      right
      exact hP
  | inr hQ =>
      left
      exact hQ
```

- `inl hP` is the case where `hP : P`.
- `inr hQ` is the case where `hQ : Q`.
- In the `P ∨ Q` goal, `left` proves `P` and `right` proves `Q`.
- In the `Q ∨ P` goal, `left` proves `Q` and `right` proves `P`.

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
