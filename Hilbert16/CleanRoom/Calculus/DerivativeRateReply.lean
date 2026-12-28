import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedRateReply
/-! # Rate-only differentiated bounds on the overlay

The bounds of a prepared derivative on the same tests keep rate and gap
thresholds when its prepared input uses only those comparisons. Finite
compositions can therefore retain a view with no anchor-clock condition.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RateFamily

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- With its demand weakened, the restricted comparison list remains the
same list on the same weakened tests. -/
theorem weaken_eq (A : ControlledPacketTests F b W ι) (h : R.Refines W)
    (taylor : R.taylorOrder = W.taylorOrder) :
    (rateFamily A).weaken h taylor = rateFamily (A.weaken h taylor) := rfl

/-- The selected derivative's bounds and numerical losses on the overlay
can be obtained from the rate-only view of its prepared input. -/
theorem exists_bounds_on_overlay (M : LooseEvaluationMap C Q) (h : (M.prepare R).Refines W)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds (rateFamily A) E) (K : ℝ)
    (grow : PacketLabelGrowth (rateFamily A) E (M.prepare R) K) (side : M.sideNeed R K ≤ R.minimumSideWeight) :
    let A' := A.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans h)) rfl
    let E' : ∀ i, PacketEvaluation Q (A'.test i) := fun i => M.evaluateOverlay h (E i)
    ∃ B' : DifferentiatedPacketBounds (rateFamily A') E',
      CommonFar A' B'.threshold ∧ NumericalSourceLossesOn E' (bounds B') := by
  dsimp only
  obtain ⟨B', _⟩ := M.boundsOfBase ι R W h (rateFamily A) E K B grow side
  have B'' : DifferentiatedPacketBounds
      (rateFamily (A.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans h)) rfl))
      (fun i => M.evaluateOverlay h (E i)) := B'
  exact ⟨B'', rates B''.threshold_expressions, losses B''⟩

/-- Transporting a smaller growth demand retains the same numerical
comparison list on the derivative's evaluation. -/
theorem growth_on_overlay (M : LooseEvaluationMap C Q) (h : (M.prepare R).Refines W)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    {L : PacketRequest m n k b} {K : ℝ}
    (items : L.GrowthExtension R) (grow : PacketLabelGrowth (rateFamily A) E (M.prepare L) K) :
    let A' := A.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans h)) rfl
    let E' : ∀ i, PacketEvaluation Q (A'.test i) := fun i => M.evaluateOverlay h (E i)
    PacketLabelGrowth (rateFamily A') E' L (M.growthTransport L K) :=
  M.growthOfBase ι R W h (rateFamily A) E L K items grow

#print axioms weaken_eq
#print axioms exists_bounds_on_overlay
#print axioms growth_on_overlay

end Hilbert16.CleanRoom.RateFamily
