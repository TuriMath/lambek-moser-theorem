# Lambek–Moser theorem

Let `f` be a non-decreasing, unbounded function from positive integers to non-negative integers, and `f*(n)` the number of `x` with `f(x) < n`. With `F(n) = f(n) + n` and `F*(n) = f*(n) + n`, every positive integer occurs exactly once among the values of `F` or `F*` (the two value sets are complementary). Conversely, for any two complementary increasing sequences `s` and `s*` of positive integers, `f(n) = s_n − n` is non-decreasing and unbounded, and `f*(n) = s*_n − n`. The Lean statement has both parts.

**Source:** Wikipedia, "Lambek–Moser theorem"; J. Lambek and L. Moser, Amer. Math. Monthly 61 (1954), 454–458; Honsberger, *Ingenuity in Mathematics* (1970).
**Status:** verified, Tier 3.

## What is checked

`Theorems/LambekMoser/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Elementary; `B.Statement` was proved and transferred to `A` by the locked equivalence. **Part 1:** `F` and `F*` never collide (case on `f m < n`), both are strictly increasing, and every `k ≥ 1` is hit via the least `m₀` with `k ≤ F(m₀+1)`: either `F(m₀+1) = k` or `F*(k − m₀) = k`. **Part 2:** one induction on `M` shows the values `≤ M` are `s₁..s_a` and `t₁..t_b` with `a + b = M`; non-negativity, monotonicity, unboundedness and `f*(n) = t_n − n` follow by specialising `M`.

Main Mathlib lemmas: `Nat.find`, `Nat.find_spec`, `Nat.find_min`, `Nat.sub_add_cancel`, `le_antisymm`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
