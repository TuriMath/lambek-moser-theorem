import Mathlib

/-!
# Lambek–Moser theorem: statement A (Noether)

Source: J. Lambek and L. Moser, "Inverse and complementary sequences of natural numbers",
*Amer. Math. Monthly* 61 (1954), 454–458; quoted from Wikipedia, "Lambek–Moser theorem"
(issue TuriMath/lambek-moser-theorem#1).

Choices:
* Functions "from positive integers" are `ℕ → ℕ`; only arguments `n ≥ 1` are ever used
  (every quantifier over an argument carries `1 ≤ n`). The value at `0` is irrelevant.
* Values "non-negative integers" are `ℕ` (in Part 1). In Part 2 the function `s n - n` is
  written with `ℕ` subtraction, so the statement first asserts `n ≤ s n` (that is,
  `s n - n ≥ 0` as an integer), which makes the truncated subtraction exact.
* `f*(n)` is the source's equivalent definition: the number of positive integers `x` with
  `f x < n`, as `Set.ncard`. (`ncard` is `0` on infinite sets; under the hypotheses the set
  is finite, so this is the true count.)
-/

namespace TuriMath.LambekMoser.A

/-- `f*(n)` := the number of positive integers `x` with `f x < n`. -/
noncomputable def fStar (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ | 1 ≤ x ∧ f x < n}

/-- The Lambek–Moser theorem (both parts).

Mapping to the source quote:
* "f … from positive integers to non-negative integers" ↦ `f : ℕ → ℕ`, used at `n ≥ 1`.
* "non-decreasing" ↦ `∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n`.
* "unbounded (eventually increases past any fixed value)" ↦ `∀ B, ∃ n, 1 ≤ n ∧ B < f n`.
* "f*(n) … the number of values x for which f(x) < n" ↦ `fStar f n`.
* "F(n) = f(n) + n, F*(n) = f*(n) + n" ↦ `f n + n`, `fStar f n + n`.
* "each positive integer occurs exactly once among the values of either F or F*" ↦ for each
  `k ≥ 1`: either `F` takes value `k` at exactly one `n ≥ 1` and `F*` never does, or
  `F*` takes value `k` at exactly one `n ≥ 1` and `F` never does.
* "S = s₁, s₂, … and S* = s*₁, s*₂, … any two complementary increasing sequences of
  integers" ↦ `s sStar : ℕ → ℕ` indexed from 1, strictly increasing on `n ≥ 1`, values
  positive, value sets disjoint and together covering every positive integer.
  (Both are infinite automatically: they are strictly increasing on all `n ≥ 1`.)
* "define f(n) = s_n − n" ↦ `fun x => s x - x`; it is a valid Part 1 input:
  non-negative (`n ≤ s n`), non-decreasing, unbounded.
* "f*(n) = s*_n − n" ↦ the `f*` of Part 1 built from that `f` satisfies
  `fStar (fun x => s x - x) n + n = sStar n` for `n ≥ 1` (stated additively, no subtraction).
-/
def Statement : Prop :=
  -- Part 1: from functions to partitions.
  (∀ f : ℕ → ℕ,
    (∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n) →
    (∀ B, ∃ n, 1 ≤ n ∧ B < f n) →
    ∀ k, 1 ≤ k →
      ((∃! n, 1 ≤ n ∧ f n + n = k) ∧ ¬ ∃ n, 1 ≤ n ∧ fStar f n + n = k) ∨
      ((∃! n, 1 ≤ n ∧ fStar f n + n = k) ∧ ¬ ∃ n, 1 ≤ n ∧ f n + n = k)) ∧
  -- Part 2: from partitions to functions.
  (∀ s sStar : ℕ → ℕ,
    (∀ m n, 1 ≤ m → m < n → s m < s n) →
    (∀ m n, 1 ≤ m → m < n → sStar m < sStar n) →
    (∀ n, 1 ≤ n → 1 ≤ s n) →
    (∀ n, 1 ≤ n → 1 ≤ sStar n) →
    (∀ m n, 1 ≤ m → 1 ≤ n → s m ≠ sStar n) →
    (∀ k, 1 ≤ k → (∃ n, 1 ≤ n ∧ s n = k) ∨ (∃ n, 1 ≤ n ∧ sStar n = k)) →
      (∀ n, 1 ≤ n → n ≤ s n) ∧
      (∀ m n, 1 ≤ m → m ≤ n → s m - m ≤ s n - n) ∧
      (∀ B, ∃ n, 1 ≤ n ∧ B < s n - n) ∧
      (∀ n, 1 ≤ n → fStar (fun x => s x - x) n + n = sStar n))

/-! ## Sanity section: the hypotheses of each part can all hold at once. -/

/-- Part 1 hypotheses hold for `f n = n`. -/
example :
    let f : ℕ → ℕ := fun n => n
    (∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n) ∧ (∀ B, ∃ n, 1 ≤ n ∧ B < f n) := by
  intro f
  dsimp only [f]
  refine ⟨fun m n _ h => h, fun B => ⟨B + 1, by omega, by omega⟩⟩

/-- Part 2 hypotheses hold for the evens `s n = 2n` and the odds `s* n = 2n - 1`. -/
example :
    let s : ℕ → ℕ := fun n => 2 * n
    let sStar : ℕ → ℕ := fun n => 2 * n - 1
    (∀ m n, 1 ≤ m → m < n → s m < s n) ∧
    (∀ m n, 1 ≤ m → m < n → sStar m < sStar n) ∧
    (∀ n, 1 ≤ n → 1 ≤ s n) ∧
    (∀ n, 1 ≤ n → 1 ≤ sStar n) ∧
    (∀ m n, 1 ≤ m → 1 ≤ n → s m ≠ sStar n) ∧
    (∀ k, 1 ≤ k → (∃ n, 1 ≤ n ∧ s n = k) ∨ (∃ n, 1 ≤ n ∧ sStar n = k)) := by
  intro s sStar
  dsimp only [s, sStar]
  refine ⟨fun m n _ h => by omega, fun m n hm h => by omega, fun n h => by omega,
    fun n h => by omega, fun m n hm hn => by omega, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, by omega, by omega⟩
  · exact Or.inr ⟨j + 1, by omega, by omega⟩

end TuriMath.LambekMoser.A
