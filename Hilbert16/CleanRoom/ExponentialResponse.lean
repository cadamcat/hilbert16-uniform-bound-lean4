import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
/-! # Evaluation of the source response on the current monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)
  (R : PacketRequest m n k b) {ι : Type}
  (A : ControlledPacketTests F b (plan C source γ R).working ι)
  (seed : ∀ q, PacketFlagEvaluation (currentCore C γ) (A.test q))
  (O : FlagPacketResponse (baseFamily C source γ R A) (baseSeed C source γ R A seed))

def sourceGrowth : Prop :=
  let demand := displayedSourceRequest F C γ (coeff C) (rep C) R
  PacketLabelGrowth O.family O.evaluation demand
    (source.data.uniform_forward_anchors.growthBound demand)

/-- The finite exponential expansion uses the same cutoffs, lifted
tests, angular domains and threshold comparisons as the input
response. The side margin pays for all of its Taylor operands.
Source: `03-separation.tex:91–112,174–204`, `04-calculus.tex:288–354,407–452`. -/
def displayedResponse (growth : sourceGrowth C source γ R A seed O) : FlagPacketResponse A seed := by
  let src := displayedSourceRequest F C γ (coeff C) (rep C) R
  let Q := sourcePlan C source γ R
  let enough := paid C source γ R
  let M := source.data.uniform_forward_anchors.growthBound src
  have side : displayedSideNeed F C γ (coeff C) R M ≤ Q.working.minimumSideWeight :=
    (displayedSideNeed_le_base F C γ (coeff C) (rep C) source.data R).trans Q.refines.2.2.2.2.1
  let receipt := Classical.choice (displayedBaseRawInput_with_constants C γ (coeff C) (rep C)
    enough ι O.family O.evaluation O.bounds M growth side)
  let bounds := displayedDifferentiatedBoundsOfBase F C γ (coeff C) (rep C) enough ι
    O.family O.evaluation O.bounds 0 receipt.toDisplayedBaseRawInput
  let weak := displayedPlan_refines_base F C γ (coeff C) (rep C) source.data R
  exact {
    family := O.family.weaken weak rfl
    evaluation := fun q => displayedEvaluationOfBase F C γ (coeff C) (rep C) enough (O.evaluation q)
    bounds := bounds
    same_inputs := fun q => O.same_inputs q
    domain_subset := fun q s j _ hz => O.domain_subset q s j
      ((O.family.test q).weaken_domain_subset weak hz)
    side_weight := fun q => O.side_weight q
    side_power := fun q => O.side_power q
    epsilon := fun q j => O.epsilon q j
    contours := fun q s j u hu hv => O.contours q s j u
      (by rw [(O.family.test q).geometry.common_start]; exact
        ((O.family.test q).commonStart_le_weakenCut weak).trans_lt hu) hv
    side_defining := fun q s j z hz => O.side_defining q s j z
      ((O.family.test q).weaken_domain_subset weak hz)
    cutoff_overlap := fun q c w z hz hv => O.cutoff_overlap q c w z hz hv
    threshold := O.threshold
    threshold_expressions := O.threshold_expressions
    seed_coverage := fun q z time => displayedEvaluationOfBase_coverAt F C γ (coeff C) (rep C)
      enough (O.evaluation q) (O.seed_coverage q z time)
    retained_threshold_expressions := O.retained_threshold_expressions
    family_threshold_expressions := O.family_threshold_expressions
    family_ready := O.family_ready
    family_logarithm := fun q s j z hz => O.family_logarithm q s j z
      ((O.family.test q).weaken_domain_subset weak hz)
    full_forward_ray := fun q u hu hr s =>
      (O.family.test q).mem_weaken_domain_of_backstep weak rfl
        (O.full_forward_ray q u hu hr s)
    lifts := fun q s j => O.lifts q s j }

theorem displayedResponse_cuts (growth : sourceGrowth C source γ R A seed O)
    (cuts : PlannedCuts (sourcePlan C source γ R) O) :
    PlannedCuts (plan C source γ R) (displayedResponse C source γ R A seed O growth) :=
  ⟨fun _ _ => rfl,fun l s j t ht matchAt => cuts.2 l s j t
    (displayedPlan_base_transition F C γ (coeff C) (rep C) source.data R ht) matchAt⟩

#print axioms displayedResponse
#print axioms displayedResponse_cuts

end Hilbert16.CleanRoom.Calculation.Exponential
