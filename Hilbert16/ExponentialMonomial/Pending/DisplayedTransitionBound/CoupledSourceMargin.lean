import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceCountMargin
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A joint source margin for raw factors and next-band base growth -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original side guard pays a common raw-factor margin and a base-term
margin whose total cost remains below one owning phase, even for two
retained source counts and one extra raw seed. -/
theorem displayedSideNeed_coupled_source_margin
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) (N0 : ℕ)
    (hN0 : (N0 : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives) :
    let a := displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
    let S := displayedSideNeed F C γ scaleCoeff R K
    let etaR := 2 * (|K| + 1) / S
    let etaB := 2 * (a + 1) / S
    0 < etaR ∧ 0 < etaB ∧
      2 * (|K| + 1) / etaR ≤ S ∧ 2 * (a + 1) / etaB ≤ S ∧
      (2 * (N0 : ℝ) + 1) * etaR + etaB < 1 := by
  intro a S etaR etaB
  have ha : 0 ≤ a := displayedRequestConst_nonneg F C γ _ _
  have hR := displayedRequestConst_nonneg F C γ R.labels R.derivatives
  have hmargin := displayedSourceMargin_spec F C γ scaleCoeff R
  have hnum0 : 0 ≤ 4 * (displayedGrowthTransport F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) := by
    linarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K, abs_nonneg K]
  have hfringe : 4 * (displayedGrowthTransport F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) ≤
      displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    rw [le_div_iff₀ hmargin.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmargin.2.1 hnum0
  have hS : 4 * (|K| + 3) * a + 8 * (|K| + 2) ≤ S := by
    dsimp [S, displayedSideNeed]
    have habs := le_abs_self (displayedFringeSideNeed F C γ scaleCoeff R K)
    have bound : (|K| + 3) * a + |K| + 1 ≤
        displayedGrowthTransport F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K :=
      displayedGrowthTransport_ge_labels F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K
    nlinarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff R K, abs_nonneg K]
  have hSpos : 0 < S := by nlinarith [abs_nonneg K, mul_nonneg (by positivity : 0 ≤ |K| + 3) ha]
  have hr0 : 0 < 2 * (|K| + 1) := by positivity
  have hb0 : 0 < 2 * (a + 1) := by positivity
  have hr : 0 < etaR := div_pos hr0 hSpos
  have hb : 0 < etaB := div_pos hb0 hSpos
  refine ⟨hr, hb, ?_, ?_, ?_⟩
  · have heq : 2 * (|K| + 1) / etaR = S := by
      dsimp [etaR]
      field_simp [ne_of_gt hSpos, ne_of_gt (by positivity : 0 < |K| + 1)]
    exact le_of_eq heq
  · have heq : 2 * (a + 1) / etaB = S := by
      dsimp [etaB]
      field_simp [ne_of_gt hSpos, ne_of_gt (by positivity : 0 < a + 1)]
    exact le_of_eq heq
  · have hnumerator : (2 * (N0 : ℝ) + 1) * (2 * (|K| + 1)) + 2 * (a + 1) < S := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (|K| + 1)) (sub_nonneg.mpr hN0), abs_nonneg K]
    have heq : (2 * (N0 : ℝ) + 1) * etaR + etaB =
        ((2 * (N0 : ℝ) + 1) * (2 * (|K| + 1)) + 2 * (a + 1)) / S := by
      dsimp [etaR, etaB]
      ring
    rw [heq, div_lt_one hSpos]
    exact hnumerator

end Hilbert16.ExponentialMonomial
