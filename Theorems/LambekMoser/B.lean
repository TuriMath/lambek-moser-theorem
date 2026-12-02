import Mathlib

/-!
# Lambek–Moser theorem, statement B (Gauss, blind to A)

Source: Wikipedia, "Lambek–Moser theorem" (sections "From functions to partitions" and
"From partitions to functions"); J. Lambek and L. Moser, Amer. Math. Monthly 61 (1954), 454–458.
Quote and scope: TuriMath/lambek-moser-theorem#1.

Conventions. All functions are `ℕ → ℕ`; only their values at positive arguments matter, and every
hypothesis and conclusion is guarded by `1 ≤ n`, so the value at `0` is never used.

Mapping from the source quote to the Lean, one line each:
* "f from positive integers to non-negative integers"            → `f : ℕ → ℕ`, used only at `n ≥ 1`
* "non-decreasing"                                                 → `NonDecr f`: `1 ≤ a → a ≤ b → f a ≤ f b`
* "unbounded (eventually increases past any fixed value)"          → `Unbdd f`: `∀ M, ∃ n ≥ 1, M < f n`
* "f*(n) = the number of values x for which f(x) < n"            → `IsStar f g`: for `n ≥ 1`, the positive
    `x` with `f x < n` are exactly `1, …, g n` (so there are `g n` of them). Because `f` is
    non-decreasing, the set `{x ≥ 1 | f x < n}` is an initial segment, so "has `g n` elements" and
    "is `{1, …, g n}`" say the same thing; the elementary form is used on purpose. `Statement` quantifies
    over every such `g` (it exists and is unique on `n ≥ 1`; existence for a concrete `f` is checked below).
* "F(n) = f(n) + n, F*(n) = f*(n) + n"                             → `f n + n`, `g n + n`
* "each positive integer occurs exactly once among the values of either F or F*"
                                                                   → `ExactlyOnce f g k` for every `k ≥ 1`:
    `k` is a value of `F` or of `F*` (at a positive argument), not of both, and each of `F`, `F*` takes
    the value `k` at most once.
* "S, S* any two complementary increasing sequences of integers"  → `s t : ℕ → ℕ` with `StrictIncr s`,
    `StrictIncr t` (on `n ≥ 1`, so both are infinite), values positive, `s a ≠ t b`, and every `k ≥ 1`
    equal to some `s n` or some `t n`.
* "define f(n) = s_n − n"                                          → `fun n => s n - n`, together with
    `n ≤ s n` so the truncated subtraction is the true difference ("non-negative").
* "f is non-decreasing and unbounded" (scope, Part 2)              → `NonDecr`, `Unbdd` of `fun n => s n - n`
* "f*(n) = s*_n − n"                                               → every `g` with `IsStar (fun n => s n - n) g`
    has `g n + n = t n` for `n ≥ 1` (this also forces `n ≤ t n`, i.e. no truncation).
-/

namespace TuriMath.LambekMoser.B

/-- `f` is non-decreasing on the positive integers. -/
def NonDecr (f : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ b → f a ≤ f b

/-- `f` is unbounded on the positive integers. -/
def Unbdd (f : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧ M < f n

/-- `g` is `f*`: for every `n ≥ 1`, the positive `x` with `f x < n` are exactly `1, …, g n`. -/
def IsStar (f g : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ, 1 ≤ x → (f x < n ↔ x ≤ g n)

/-- The positive integer `k` occurs exactly once among the values of `F n = f n + n` and
`F* n = g n + n` (arguments `n ≥ 1`). -/
def ExactlyOnce (f g : ℕ → ℕ) (k : ℕ) : Prop :=
  ((∃ n : ℕ, 1 ≤ n ∧ f n + n = k) ∨ (∃ n : ℕ, 1 ≤ n ∧ g n + n = k)) ∧
  ¬ ((∃ n : ℕ, 1 ≤ n ∧ f n + n = k) ∧ (∃ n : ℕ, 1 ≤ n ∧ g n + n = k)) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f a + a = k → f b + b = k → a = b) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → g a + a = k → g b + b = k → a = b)

/-- `s` is strictly increasing on the positive integers. -/
def StrictIncr (s : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a < b → s a < s b

/-- `s₁, s₂, …` and `t₁, t₂, …` are complementary increasing sequences of positive integers. -/
def Complementary (s t : ℕ → ℕ) : Prop :=
  StrictIncr s ∧ StrictIncr t ∧
  (∀ n : ℕ, 1 ≤ n → 1 ≤ s n) ∧ (∀ n : ℕ, 1 ≤ n → 1 ≤ t n) ∧
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → s a ≠ t b) ∧
  (∀ k : ℕ, 1 ≤ k → (∃ n : ℕ, 1 ≤ n ∧ s n = k) ∨ (∃ n : ℕ, 1 ≤ n ∧ t n = k))

/-- Part 1: from functions to partitions. -/
def Part1 : Prop :=
  ∀ f g : ℕ → ℕ, NonDecr f → Unbdd f → IsStar f g →
    ∀ k : ℕ, 1 ≤ k → ExactlyOnce f g k

/-- Part 2: from partitions to functions. -/
def Part2 : Prop :=
  ∀ s t : ℕ → ℕ, Complementary s t →
    (∀ n : ℕ, 1 ≤ n → n ≤ s n) ∧
    NonDecr (fun n => s n - n) ∧
    Unbdd (fun n => s n - n) ∧
    (∀ g : ℕ → ℕ, IsStar (fun n => s n - n) g → ∀ n : ℕ, 1 ≤ n → g n + n = t n)

/-- The Lambek–Moser theorem (both parts). -/
def Statement : Prop := Part1 ∧ Part2

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- Part 1 hypotheses hold together: `f n = n`, `f* n = n - 1`. -/
example : NonDecr (fun n => n) ∧ Unbdd (fun n => n) ∧ IsStar (fun n => n) (fun n => n - 1) := by
  refine ⟨fun a b _ h => h, fun M => ⟨M + 1, by omega, by simp only; omega⟩, ?_⟩
  intro n hn x hx
  simp only
  omega

/-- Part 1 hypotheses hold together for a non-injective `f`: `f n = n / 2`
(values 0,1,1,2,2,… at 1,2,3,…), with `f* n = 2 n - 1`. -/
example : NonDecr (fun n => n / 2) ∧ Unbdd (fun n => n / 2) ∧
    IsStar (fun n => n / 2) (fun n => 2 * n - 1) := by
  refine ⟨fun a b _ h => Nat.div_le_div_right h, fun M => ⟨2 * M + 2, by omega, by simp only; omega⟩, ?_⟩
  intro n hn x hx
  simp only
  omega

/-- Part 2 hypotheses hold together: evens `s n = 2 n` and odds `t n = 2 n - 1`. -/
example : Complementary (fun n => 2 * n) (fun n => 2 * n - 1) := by
  refine ⟨fun a b _ h => by simp only; omega, fun a b _ h => by simp only; omega,
    fun n hn => by simp only; omega, fun n hn => by simp only; omega,
    fun a b _ _ => by simp only; omega, ?_⟩
  intro k hk
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, by omega, by simp only; omega⟩
  · exact Or.inr ⟨m + 1, by omega, by simp only; omega⟩

/-! ## Concrete checks -/

/-- `f n = n`, `f* n = n - 1`: `F` gives 2, 4, 6, …, `F*` gives 1, 3, 5, …. For `k = 5`:
`F*(3) = 2 + 3 = 5` and no `F n = 2n` equals 5. -/
example : (fun n : ℕ => n - 1) 3 + 3 = 5 ∧ ∀ n ≤ 5, n + n ≠ 5 := by decide

/-- `f n = n / 2` (0,1,1,2,2,3,…): `f*(3) = #{x ≥ 1 | x / 2 < 3} = #{1,…,5} = 5`, matching `2·3 - 1`. -/
example : ((Finset.Icc 1 20).filter (fun x => x / 2 < 3)).card = 2 * 3 - 1 := by decide

/-- For `f n = n / 2`: `F` = 1, 3, 4, 6, 7, 9, … and `F*` = 2, 5, 8, 11, …; the values of `F` and `F*`
on `1..6` cover `1..9` with no overlap and no repeats. -/
example : ((Finset.Icc 1 6).image (fun n => n / 2 + n) ∪ (Finset.Icc 1 3).image (fun n => (2 * n - 1) + n))
      = Finset.Icc 1 9 ∧
    Disjoint ((Finset.Icc 1 6).image (fun n => n / 2 + n)) ((Finset.Icc 1 3).image (fun n => (2 * n - 1) + n)) := by
  decide

/-- Part 2 on evens/odds: `f n = 2n - n = n`, and `f*(4) = #{x ≥ 1 | x < 4} = 3`, so `f*(4) + 4 = 7 = t 4`. -/
example : ((Finset.Icc 1 20).filter (fun x => 2 * x - x < 4)).card + 4 = 2 * 4 - 1 := by decide

end TuriMath.LambekMoser.B
