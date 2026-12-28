import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The displayed side guard pays for a quarter of the current phase -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The two existing side contributions pay the raw coefficient demand.
Use displayedSourceMargin_spec (positive and at most one) and nonnegativity
of both displayedRequestConst sums. Each displayedGrowthTransport is at
least |K|+1; each side contribution is at least 4*(|K|+2). No side guard or
source margin definition is changed.
Source: 04-calculus.tex:291–308; 03-separation.tex:142–155. -/
theorem eight_mul_abs_growth_le_displayedSideNeed {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ) :
    8 * (|K| + 1) ≤ displayedSideNeed F C γ scaleCoeff R K := by
  have hm := displayedSourceMargin_spec F C γ scaleCoeff R
  have hmpos : 0 < displayedSourceMargin F C γ scaleCoeff R := hm.1
  have hmle : displayedSourceMargin F C γ scaleCoeff R ≤ 1 := hm.2.1
  have hTR := displayedGrowthTransport_ge_abs F C γ scaleCoeff R K
  have hTQ := displayedGrowthTransport_ge_abs F C γ scaleCoeff
    (displayedSourceChildRequest F C γ scaleCoeff R) K
  have habs : (0 : ℝ) ≤ |K| := abs_nonneg K
  have hfringe_nonneg : 0 ≤ displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    exact div_nonneg (by linarith) (le_of_lt hmpos)
  have hfringe : 4 * (|K| + 2) ≤ displayedFringeSideNeed F C γ scaleCoeff R K := by
    unfold displayedFringeSideNeed
    rw [le_div_iff₀ hmpos]
    nlinarith [habs, hmle, hTQ]
  unfold displayedSideNeed
  rw [abs_of_nonneg hfringe_nonneg]
  linarith

end Hilbert16.ExponentialMonomial
