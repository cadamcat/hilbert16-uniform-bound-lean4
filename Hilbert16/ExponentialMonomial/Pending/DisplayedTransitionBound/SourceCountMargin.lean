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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermComplexity
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Fixed side margins for source coefficient factor counts -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The full displayed side guard pays one extra raw factor beyond the
source child request's growth coefficient. -/
theorem displayedSideNeed_source_factor_count
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) (Nf : ℕ)
    (hNf : (Nf : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) :
    4 * (|K| + 1) * ((Nf : ℝ) + 1) ≤ displayedSideNeed F C γ scaleCoeff R K := by
  let a := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  have ha : 0 ≤ a := displayedRequestConst_nonneg F C γ _ _
  have hR := displayedRequestConst_nonneg F C γ R.labels R.derivatives
  have hmargin := displayedSourceMargin_spec F C γ scaleCoeff R
  have hTL : 0 ≤ 4 * (displayedGrowthTransport F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) := by
    linarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K, abs_nonneg K]
  have hfringe : 4 * (displayedGrowthTransport F C γ scaleCoeff
      (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) ≤
      displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    rw [le_div_iff₀ hmargin.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmargin.2.1 hTL
  have hcount : 4 * (|K| + 1) * ((Nf : ℝ) + 1) ≤ 4 * (|K| + 1) * (a + 2) :=
    mul_le_mul_of_nonneg_left (by dsimp [a]; linarith) (by positivity)
  have hbudget : 4 * (|K| + 1) * (a + 2) ≤
      4 * (displayedGrowthTransport F C γ scaleCoeff R K + 1) +
      4 * (displayedGrowthTransport F C γ scaleCoeff
        (displayedSourceChildRequest F C γ scaleCoeff R) K + 1) := by
    have bound : (|K| + 3) * a + |K| + 1 ≤
        displayedGrowthTransport F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K :=
      displayedGrowthTransport_ge_labels F C γ scaleCoeff (displayedSourceChildRequest F C γ scaleCoeff R) K
    nlinarith [displayedGrowthTransport_ge_abs F C γ scaleCoeff R K, abs_nonneg K]
  exact hcount.trans (hbudget.trans (by
    unfold displayedSideNeed
    linarith [le_abs_self (displayedFringeSideNeed F C γ scaleCoeff R K)]))

/-- A factor count paid by the source request has a common per-factor
loss whose sum is at most one half of the owning phase. -/
theorem displayedSourceCount_margin
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) (Nf : ℕ)
    (hNf : (Nf : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) :
    let eta := 1 / (2 * ((Nf : ℝ) + 1))
    0 < eta ∧ (Nf : ℝ) * eta ≤ 1 / 2 ∧
      2 * (|K| + 1) / eta ≤ displayedSideNeed F C γ scaleCoeff R K := by
  intro eta
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨heta, ?_, ?_⟩
  · dsimp [eta]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2 * ((Nf : ℝ) + 1))]
    linarith
  · have heq : 2 * (|K| + 1) / eta = 4 * (|K| + 1) * ((Nf : ℝ) + 1) := by
      dsimp [eta]
      field_simp
      <;> ring
    rw [heq]
    exact displayedSideNeed_source_factor_count F C γ scaleCoeff R K Nf hNf

end Hilbert16.ExponentialMonomial
