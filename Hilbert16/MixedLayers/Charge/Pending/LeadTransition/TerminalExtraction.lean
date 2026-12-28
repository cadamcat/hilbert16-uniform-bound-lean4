import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary dependence of terminal extractions -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem firstIndex_lt {p : ℕ} {ν : Space p}
    (hpos : 0 < exponentOfCoordinates p ν) : flagFirstIndex ν < p := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hno
    have h0 : ν = 0 := funext fun l => by
      by_contra hl
      exact hno ⟨l.val, l.isLt, hl⟩
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  unfold flagFirstIndex
  rw [dif_pos hex]
  obtain ⟨hl, -⟩ := Nat.find_spec hex
  exact hl

/-- At the terminal band an extraction depends only on the ordinary input. -/
theorem extract_band_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (e : Space m) (x y : ComplexSpace (n + k))
    (hxy : complexOrdinaryPart x = complexOrdinaryPart y) :
    P.extract m le_rfl e x = P.extract m le_rfl e y := by
  classical
  have hpt : ∀ u, P.pointAt m u = (fun _ => (0 : ℂ), complexOrdinaryPart u) := by
    intro u
    refine Prod.ext ?_ rfl
    funext s
    rw [FlagPresentation.pointAt]
    exact if_pos (firstIndex_lt (P.exponent_positive s))
  have hsh : ∀ u s, P.shifted m s u = P.factor s (complexOrdinaryPart u) := by
    intro u s
    unfold FlagPresentation.shifted flagShiftFrom
    have hsum : (∑ l : Fin m, if m ≤ l.val then
        ((P.exponent s l : ℂ) * flagScales E u l) else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [not_le.mpr l.isLt]
    rw [hsum, neg_zero, Complex.exp_zero, one_mul]
  rw [P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) x,
    P.extract_eq_sum m le_rfl e (P.matches_finite m le_rfl e) y]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hpt x, hpt y, hxy]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [hsh x, hsh y, hxy]

/-- Transporting a tuple along an equality of lengths preserves its coordinates. -/
theorem cast_space_apply {p q : ℕ} (h : p = q) (α : Space p) (i : Fin q) :
    (h ▸ α) i = α (Fin.cast h.symm i) := by
  cases h
  rfl

/-- An extraction is unchanged by reindexing its band and prefix along an equality. -/
theorem extract_reindex {E : FlagChartExtension D} (P : FlagPresentation E)
    {j₁ j₂ : ℕ} (h : j₂ = j₁) (hj₁ : j₁ ≤ m) (hj₂ : j₂ ≤ m)
    (α₁ : Space j₁) (α₂ : Space j₂) (hα : α₁ = h ▸ α₂) (x : ComplexSpace (n + k)) :
    P.extract j₁ hj₁ α₁ x = P.extract j₂ hj₂ α₂ x := by
  cases h
  cases hα
  rfl

end Hilbert16.MixedLayers.ChargeLeadTransition
