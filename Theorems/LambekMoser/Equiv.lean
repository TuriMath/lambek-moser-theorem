import Theorems.LambekMoser.A
import Theorems.LambekMoser.B

/-!
# Lambek–Moser: statements A and B are equivalent (Euler)

The two statements differ in how `f*` is given (A: `Set.ncard` count; B: any `g` with
`IsStar`) and in the shape of "exactly once". We match them: `IsStar f g` for a non-decreasing
unbounded `f` forces `g n = fStar f n` for `n ≥ 1`, and `fStar f` is such a `g`. No part of the
theorem itself is proved here.
-/

namespace TuriMath.LambekMoser

open A B

/-- If `g` satisfies `IsStar`, the set counted by `fStar` is `{1, …, g n}`. -/
lemma set_eq_of_isStar {f g : ℕ → ℕ} (h : B.IsStar f g) {n : ℕ} (hn : 1 ≤ n) :
    {x : ℕ | 1 ≤ x ∧ f x < n} = Set.Icc 1 (g n) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hx, hf⟩; exact ⟨hx, (h n hn x hx).1 hf⟩
  · rintro ⟨hx, hg⟩; exact ⟨hx, (h n hn x hx).2 hg⟩

lemma fStar_eq_of_isStar {f g : ℕ → ℕ} (h : B.IsStar f g) {n : ℕ} (hn : 1 ≤ n) :
    A.fStar f n = g n := by
  unfold A.fStar
  rw [set_eq_of_isStar h hn, ← Finset.coe_Icc, Set.ncard_coe_finset]
  simp

/-- Existence of `f*` in the elementary (B) form, for non-decreasing unbounded `f`. -/
lemma isStar_fStar {f : ℕ → ℕ} (hm : ∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hu : ∀ M, ∃ n, 1 ≤ n ∧ M < f n) : B.IsStar f (A.fStar f) := by
  intro n hn x hx
  have hex : ∃ x, 1 ≤ x ∧ n ≤ f x := by
    obtain ⟨y, hy, hy2⟩ := hu n
    exact ⟨y, hy, hy2.le⟩
  classical
  let x0 := Nat.find hex
  have hx0 : 1 ≤ x0 ∧ n ≤ f x0 := Nat.find_spec hex
  have key : ∀ x, 1 ≤ x → (f x < n ↔ x ≤ x0 - 1) := by
    intro x hx
    constructor
    · intro hf
      by_contra hlt
      have : x0 ≤ x := by omega
      have := hm x0 x hx0.1 this
      omega
    · intro hle
      by_contra hge
      have hmin := Nat.find_min hex (m := x) (by omega)
      exact hmin ⟨hx, by omega⟩
  have hset : {x : ℕ | 1 ≤ x ∧ f x < n} = Set.Icc 1 (x0 - 1) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (key y h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (key y h1).2 h2⟩
  have hc : A.fStar f n = x0 - 1 := by
    unfold A.fStar
    rw [hset, ← Finset.coe_Icc, Set.ncard_coe_finset]
    simp
  rw [hc]
  exact key x hx

/-- With `IsStar`, the `F*`-side of A and B agree. -/
lemma starSide_iff {f g : ℕ → ℕ} (h : B.IsStar f g) (k : ℕ) :
    (∃ n, 1 ≤ n ∧ A.fStar f n + n = k) ↔ (∃ n, 1 ≤ n ∧ g n + n = k) := by
  constructor
  · rintro ⟨n, hn, e⟩; exact ⟨n, hn, by rwa [← fStar_eq_of_isStar h hn]⟩
  · rintro ⟨n, hn, e⟩; exact ⟨n, hn, by rwa [fStar_eq_of_isStar h hn]⟩

lemma starUniq_iff {f g : ℕ → ℕ} (h : B.IsStar f g) (k : ℕ) :
    (∃! n, 1 ≤ n ∧ A.fStar f n + n = k) ↔ (∃! n, 1 ≤ n ∧ g n + n = k) := by
  have : ∀ n, 1 ≤ n → (A.fStar f n = g n) := fun n hn => fStar_eq_of_isStar h hn
  constructor
  · rintro ⟨n, ⟨hn, e⟩, u⟩
    refine ⟨n, ⟨hn, by rwa [← this n hn]⟩, fun y ⟨hy, ey⟩ => u y ⟨hy, by rwa [this y hy]⟩⟩
  · rintro ⟨n, ⟨hn, e⟩, u⟩
    refine ⟨n, ⟨hn, by rwa [this n hn]⟩, fun y ⟨hy, ey⟩ => u y ⟨hy, by rwa [← this y hy]⟩⟩

theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement B.Part1 B.Part2 B.Complementary B.NonDecr B.Unbdd B.StrictIncr
    B.ExactlyOnce
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro f g hm hu hg k hk
      have hs := starSide_iff hg k
      have hsu := starUniq_iff hg k
      rcases h1 f hm hu k hk with ⟨hF, hno⟩ | ⟨hS, hno⟩
      · obtain ⟨n0, ⟨hn0, e0⟩, hFu⟩ := hF
        refine ⟨Or.inl ⟨n0, hn0, e0⟩, ?_, ?_, ?_⟩
        · rintro ⟨_, hgk⟩; exact hno (hs.2 hgk)
        · intro a b ha hb ea eb
          have := hFu a ⟨ha, ea⟩; have := hFu b ⟨hb, eb⟩; omega
        · intro a b ha hb ea eb
          exact absurd (hs.2 ⟨a, ha, ea⟩) hno
      · have hS' := hsu.1 hS
        refine ⟨Or.inr ?_, ?_, ?_, ?_⟩
        · obtain ⟨n, ⟨hn, e⟩, _⟩ := hS'; exact ⟨n, hn, e⟩
        · rintro ⟨hfk, _⟩; exact hno hfk
        · intro a b ha hb ea eb; exact absurd ⟨a, ha, ea⟩ hno
        · intro a b ha hb ea eb
          obtain ⟨n, _, u⟩ := hS'
          have := u a ⟨ha, ea⟩; have := u b ⟨hb, eb⟩; omega
    · intro s t ⟨hs, ht, hs1, ht1, hdisj, hcov⟩
      obtain ⟨hle, hnd, hub, hst⟩ := h2 s t hs ht hs1 ht1 hdisj hcov
      refine ⟨hle, hnd, hub, ?_⟩
      intro g hg n hn
      rw [← fStar_eq_of_isStar hg hn]
      exact hst n hn
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro f hm hu k hk
      have hg := isStar_fStar hm hu
      obtain ⟨hex, hnot, hF, hS⟩ := h1 f _ hm hu hg k hk
      rcases hex with hFk | hSk
      · refine Or.inl ⟨?_, fun hh => hnot ⟨hFk, hh⟩⟩
        obtain ⟨n, hn, e⟩ := hFk
        exact ⟨n, ⟨hn, e⟩, fun y ⟨hy, ey⟩ => hF y n hy hn ey e⟩
      · refine Or.inr ⟨?_, fun hh => hnot ⟨hh, hSk⟩⟩
        obtain ⟨n, hn, e⟩ := hSk
        exact ⟨n, ⟨hn, e⟩, fun y ⟨hy, ey⟩ => hS y n hy hn ey e⟩
    · intro s t hs ht hs1 ht1 hdisj hcov
      obtain ⟨hle, hnd, hub, hst⟩ := h2 s t ⟨hs, ht, hs1, ht1, hdisj, hcov⟩
      refine ⟨hle, hnd, hub, ?_⟩
      intro n hn
      exact hst _ (isStar_fStar hnd hub) n hn

end TuriMath.LambekMoser
