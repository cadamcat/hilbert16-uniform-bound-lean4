import Hilbert16.Blueprint.FlagGeometry
/-!
# Subsequences of flag sequences

A strictly monotone reindexing of a flag sequence is again a flag sequence,
with saturation preserved. This supplies the flag half of the regime-witness
transfer (C2 route a): points move to a retained subsequence while the flag
moves with them, so index alignment is kept.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Reindex a flag sequence along a strictly monotone subsequence. -/
def flagComap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) : FlagSequence F where
  scale := fun q => A.scale (sub q)
  positive := fun q i => A.positive (sub q) i
  diverges := fun i => (A.diverges i).comp hsub.tendsto_atTop
  hierarchy := fun i j hij => (A.hierarchy i j hij).comp hsub.tendsto_atTop
  background := fun q => A.background (sub q)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp hsub.tendsto_atTop
  exact_dependency := fun q i hi => A.exact_dependency (sub q) i hi

/-- Eventually statements pull back along a subsequence tending to infinity. -/
theorem eventually_comap {P : ℕ → Prop} {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : ∀ᶠ q in atTop, P q) : ∀ᶠ q in atTop, P (sub q) :=
  hsub.tendsto_atTop.eventually h

/-- Same-height is symmetric. -/
theorem sameHeight_symm {m k : ℕ} {F : FlagSignature m k} (B : FlagSequence F)
    {i j : Fin m} (h : SameHeight B i j) : SameHeight B j i := by
  unfold SameHeight at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨h2, h1⟩

/-- Same-height comparisons persist under reindexing. -/
theorem sameHeight_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {i j : Fin m}
    (h : SameHeight A i j) : SameHeight (flagComap A hsub) i j := by
  obtain ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ := h
  exact ⟨⟨N₁, eventually_comap hsub h₁⟩, ⟨N₂, eventually_comap hsub h₂⟩⟩

/-- Height separation persists under reindexing. -/
theorem heightSeparated_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : HeightSeparated A) : HeightSeparated (flagComap A hsub) := by
  intro i j hij
  rcases h i j hij with hsame | hbig
  · exact Or.inl (sameHeight_comap A hsub hsame)
  · exact Or.inr (fun N => eventually_comap hsub (hbig N))

/-- Bigness in every exponential implies the upper bound half of same-height
is impossible on the same sequence. -/
theorem not_sameHeight_of_big {m k : ℕ} {F : FlagSignature m k} (B : FlagSequence F)
    {i j : Fin m} (hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (B.scale q j) < B.scale q i)
    (hsame : SameHeight B i j) : False := by
  obtain ⟨⟨N₁, h₁⟩, _⟩ := hsame
  have h₂ := hbig N₁
  have hboth : ∀ᶠ q in atTop,
      (Real.exp^[N₁]) (B.scale q j) < B.scale q i ∧ B.scale q i ≤ (Real.exp^[N₁]) (B.scale q j) :=
    h₂.and h₁
  obtain ⟨q, hq⟩ := hboth.exists
  exact lt_irrefl _ (lt_of_lt_of_le hq.1 hq.2)

/-- Pull a bigness barrier back along the subsequence. -/
theorem big_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) {i j : Fin m}
    (hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q j) < A.scale q i) :
    ∀ N : ℕ, ∀ᶠ q in atTop,
      (Real.exp^[N]) ((flagComap A hsub).scale q j) < (flagComap A hsub).scale q i :=
  fun N => eventually_comap hsub (hbig N)

/-- Saturation persists under reindexing. Given same-height on the subsequence,
bigness for the original sequence in either direction contradicts it, so
same-height holds originally and both the strict inequality and the logarithmic
limit transfer. -/
theorem saturated_comap {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (h : Saturated A) : Saturated (flagComap A hsub) := by
  refine ⟨heightSeparated_comap A hsub h.1, ?_⟩
  intro i j hi hj hsame
  have hsame_symm : SameHeight (flagComap A hsub) j i := sameHeight_symm _ hsame
  rcases lt_trichotomy i j with hlt | heq | hgt
  · -- i < j: bigness for A contradicts same-height for the comap.
    have hA : SameHeight A i j := by
      by_contra hcon
      have hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q j) < A.scale q i := by
        rcases h.1 i j hlt with hsameA | hbigA
        · exact absurd hsameA hcon
        · exact hbigA
      exact not_sameHeight_of_big _ (big_comap A hsub hbig) hsame
    obtain ⟨_, hlim⟩ := h.2 i j hi hj hA
    refine ⟨hlt, ?_⟩
    have heqfun : (fun q => Real.log ((flagComap A hsub).scale q j) /
        Real.log ((flagComap A hsub).scale q i)) =
        (fun q' => Real.log (A.scale q' j) / Real.log (A.scale q' i)) ∘ sub := rfl
    rw [heqfun]
    exact hlim.comp hsub.tendsto_atTop
  · -- i = j contradicts the free/dependent side conditions.
    subst heq
    exact absurd hj (hi)
  · -- j < i: bigness the other way around contradicts the symmetric same-height,
    -- and same-height the other way gives i < j against the hypothesis.
    have hA : SameHeight A i j := by
      by_contra hcon
      have hAji : SameHeight A j i := by
        by_contra hconji
        have hbig : ∀ N : ℕ, ∀ᶠ q in atTop, (Real.exp^[N]) (A.scale q i) < A.scale q j := by
          rcases h.1 j i hgt with hsameA | hbigA
          · exact absurd hsameA hconji
          · exact hbigA
        exact not_sameHeight_of_big _ (big_comap A hsub hbig) hsame_symm
      exact hcon (sameHeight_symm _ hAji)
    obtain ⟨hlt', _⟩ := h.2 i j hi hj hA
    exact absurd hlt' (lt_asymm hgt)

end Hilbert16.ExactZeroCharts
