import Theorems.LambekMoser.Equiv

/-!
# Lambek–Moser theorem: proof (Euler)

We prove statement B (where `f*` is any `g` with `f x < n ↔ x ≤ g n`) by elementary
arguments, then transfer to A through the locked equivalence `TuriMath.LambekMoser.equiv`.

Part 1. `F` and `F*` are strictly increasing, never share a value (compare `f m` with `n`),
and every `k ≥ 1` is hit: take the least `m₀` with `k ≤ F (m₀ + 1)`; either `F (m₀ + 1) = k`
or `F* (k - m₀) = k`.

Part 2. By induction on `M`, the values of `s` and `t` that are `≤ M` are exactly
`s 1, …, s a` and `t 1, …, t b` with `a + b = M`. Everything follows from this count.
-/

namespace TuriMath.LambekMoser

open B

/-! ## Part 1 -/

lemma part1 : B.Part1 := by
  intro f g hm _hu hg k hk
  have gmono : ∀ a b, 1 ≤ a → a ≤ b → g a ≤ g b := by
    intro a b ha hab
    rcases Nat.eq_zero_or_pos (g a) with h0 | hpos
    · omega
    · have h1 := (hg a ha (g a) hpos).2 le_rfl
      exact (hg b (by omega) (g a) hpos).1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- every `k ≥ 1` is a value of `F` or `F*`
    have hex : ∃ m, k ≤ f (m + 1) + (m + 1) := ⟨k, by omega⟩
    classical
    set m0 := Nat.find hex with hm0
    have hspec : k ≤ f (m0 + 1) + (m0 + 1) := Nat.find_spec hex
    have hmin : ∀ m < m0, f (m + 1) + (m + 1) < k := fun m h => by
      have := Nat.find_min hex h; omega
    rcases Nat.eq_or_lt_of_le hspec with heq | hlt
    · exact Or.inl ⟨m0 + 1, by omega, heq.symm⟩
    · have hm0k : m0 < k := by
        rcases Nat.eq_zero_or_pos m0 with h | h
        · omega
        · have := hmin (m0 - 1) (by omega)
          rw [Nat.sub_add_cancel h] at this; omega
      have hn : 1 ≤ k - m0 := by omega
      have hle : g (k - m0) ≤ m0 := by
        by_contra hc
        have := (hg (k - m0) hn (m0 + 1) (by omega)).2 (by omega)
        omega
      have hge : m0 ≤ g (k - m0) := by
        rcases Nat.eq_zero_or_pos m0 with h | h
        · omega
        · have h' := hmin (m0 - 1) (by omega)
          rw [Nat.sub_add_cancel h] at h'
          exact (hg (k - m0) hn m0 h).1 (by omega)
      exact Or.inr ⟨k - m0, hn, by omega⟩
  · -- not a value of both
    rintro ⟨⟨m, hm1, em⟩, ⟨n, hn1, en⟩⟩
    by_cases h : f m < n
    · have := (hg n hn1 m hm1).1 h; omega
    · have : ¬ m ≤ g n := fun hle => h ((hg n hn1 m hm1).2 hle)
      omega
  · -- `F` is injective
    intro a b ha hb ea eb
    rcases lt_trichotomy a b with h | h | h
    · have := hm a b ha h.le; omega
    · exact h
    · have := hm b a hb h.le; omega
  · -- `F*` is injective
    intro a b ha hb ea eb
    rcases lt_trichotomy a b with h | h | h
    · have := gmono a b ha h.le; omega
    · exact h
    · have := gmono b a hb h.le; omega

/-! ## Part 2 -/

/-- Adding the next value `M + 1 = s n₀` to the count of `s`-values. -/
lemma count_step {s : ℕ → ℕ} (hs : StrictIncr s) {M a n0 : ℕ}
    (ha : ∀ x, 1 ≤ x → (s x ≤ M ↔ x ≤ a)) (hn0 : 1 ≤ n0) (e : s n0 = M + 1) :
    ∀ x, 1 ≤ x → (s x ≤ M + 1 ↔ x ≤ a + 1) := by
  have hna : n0 = a + 1 := by
    have h1 : ¬ n0 ≤ a := fun h => by have := (ha n0 hn0).2 h; omega
    by_contra hne
    have hlt : a + 1 < n0 := by omega
    have := hs (a + 1) n0 (by omega) hlt
    have := (ha (a + 1) (by omega)).1 (by omega)
    omega
  subst hna
  intro x hx
  constructor
  · intro h
    rcases Nat.lt_or_ge (s x) (M + 1) with h' | h'
    · have := (ha x hx).1 (by omega); omega
    · have hx' : s x = s (a + 1) := by omega
      by_contra hc
      have := hs (a + 1) x (by omega) (by omega)
      omega
  · intro h
    rcases Nat.lt_or_ge x (a + 1) with h' | h'
    · have := (ha x hx).2 (by omega); omega
    · have : x = a + 1 := by omega
      subst this; omega

/-- The counting lemma: the values `≤ M` are `s 1, …, s a` and `t 1, …, t b`, `a + b = M`. -/
lemma count {s t : ℕ → ℕ} (h : Complementary s t) :
    ∀ M, ∃ a b, a + b = M ∧ (∀ x, 1 ≤ x → (s x ≤ M ↔ x ≤ a)) ∧
      (∀ n, 1 ≤ n → (t n ≤ M ↔ n ≤ b)) := by
  obtain ⟨hs, ht, hs1, ht1, hd, hc⟩ := h
  intro M
  induction M with
  | zero =>
    refine ⟨0, 0, rfl, fun x hx => ?_, fun n hn => ?_⟩
    · have := hs1 x hx; omega
    · have := ht1 n hn; omega
  | succ M ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := ih
    rcases hc (M + 1) (by omega) with ⟨n0, hn0, e⟩ | ⟨n0, hn0, e⟩
    · refine ⟨a + 1, b, by omega, count_step hs ha hn0 e, fun n hn => ?_⟩
      have hne : t n ≠ M + 1 := fun he => hd n0 n hn0 hn (e.trans he.symm)
      rw [← hb n hn]; omega
    · refine ⟨a, b + 1, by omega, fun x hx => ?_, count_step ht hb hn0 e⟩
      have hne : s x ≠ M + 1 := fun he => hd x n0 hx hn0 (he.trans e.symm)
      rw [← ha x hx]; omega

/-- At `M = s y` the `s`-count is `y`, and the `t`-values below `s y` are the first `s y - y`. -/
lemma at_s {s t : ℕ → ℕ} (h : Complementary s t) {y : ℕ} (hy : 1 ≤ y) :
    y ≤ s y ∧ ∀ n, 1 ≤ n → (t n < s y ↔ n ≤ s y - y) := by
  obtain ⟨a, b, hab, ha, hb⟩ := count h (s y)
  have hay : a = y := by
    have h1 := (ha y hy).1 le_rfl
    by_contra hne
    have := (ha (y + 1) (by omega)).2 (by omega)
    have := h.1 y (y + 1) hy (by omega)
    omega
  subst hay
  refine ⟨by omega, fun n hn => ?_⟩
  have hne : t n ≠ s a := fun he => h.2.2.2.2.1 a n hy hn he.symm
  rw [show s a - a = b by omega, ← hb n hn]; omega

/-- At `M = t n` the `t`-count is `n`, and the `s`-values below `t n` are the first `t n - n`. -/
lemma at_t {s t : ℕ → ℕ} (h : Complementary s t) {n : ℕ} (hn : 1 ≤ n) :
    n ≤ t n ∧ ∀ x, 1 ≤ x → (s x < t n ↔ x ≤ t n - n) := by
  obtain ⟨a, b, hab, ha, hb⟩ := count h (t n)
  have hbn : b = n := by
    have h1 := (hb n hn).1 le_rfl
    by_contra hne
    have := (hb (n + 1) (by omega)).2 (by omega)
    have := h.2.1 n (n + 1) hn (by omega)
    omega
  subst hbn
  refine ⟨by omega, fun x hx => ?_⟩
  have hne : s x ≠ t b := h.2.2.2.2.1 x b hx hn
  rw [show t b - b = a by omega, ← ha x hx]; omega

lemma part2 : B.Part2 := by
  intro s t h
  have hle : ∀ n, 1 ≤ n → n ≤ s n := fun n hn => (at_s h hn).1
  refine ⟨hle, ?_, ?_, ?_⟩
  · -- non-decreasing
    intro a b ha hab
    show s a - a ≤ s b - b
    rcases Nat.eq_zero_or_pos (s a - a) with h0 | hpos
    · omega
    · have h1 := ((at_s h ha).2 (s a - a) hpos).2 le_rfl
      have hsab : s a ≤ s b := by
        rcases Nat.eq_or_lt_of_le hab with e | lt
        · rw [e]
        · exact (h.1 a b ha lt).le
      exact ((at_s h (by omega : 1 ≤ b)).2 (s a - a) hpos).1 (by omega)
  · -- unbounded
    intro M
    refine ⟨t (M + 1) + 1, by omega, ?_⟩
    show M < s (t (M + 1) + 1) - (t (M + 1) + 1)
    have hy := hle (t (M + 1) + 1) (by omega)
    have := ((at_s h (by omega : 1 ≤ t (M + 1) + 1)).2 (M + 1) (by omega)).1 (by omega)
    omega
  · -- `f*` is `t n - n`
    intro g hg n hn
    obtain ⟨hnt, hst⟩ := at_t h hn
    have key : ∀ x, 1 ≤ x → (x ≤ g n ↔ x ≤ t n - n) := by
      intro x hx
      rw [← hg n hn x hx, ← hst x hx]
      show s x - x < n ↔ s x < t n
      obtain ⟨hxs, hts⟩ := at_s h hx
      have hne : s x ≠ t n := h.2.2.2.2.1 x n hx hn
      rw [← not_le, ← not_le, ← hts n hn]
      constructor
      · intro h1 h2; exact h1 (by omega)
      · intro h1 h2; apply h1; omega
    have : g n = t n - n := by
      apply le_antisymm
      · rcases Nat.eq_zero_or_pos (g n) with h0 | hp
        · omega
        · exact (key (g n) hp).1 le_rfl
      · rcases Nat.eq_zero_or_pos (t n - n) with h0 | hp
        · omega
        · exact (key _ hp).2 le_rfl
    omega

/-- The Lambek–Moser theorem, statement A. -/
theorem main : A.Statement := equiv.2 ⟨part1, part2⟩

end TuriMath.LambekMoser
