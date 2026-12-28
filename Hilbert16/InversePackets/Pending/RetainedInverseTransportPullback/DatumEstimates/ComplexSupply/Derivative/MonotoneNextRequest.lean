import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
/-! # The prepared request for the next derivative step

Source: 03-separation.tex:91–147,191–205; 04-calculus.tex:101–158,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The raised derivative demand, fixed before the family and its evaluations. -/
def derivativeMonotoneRaised (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let W := (derivativeMonotoneControlPlan K R).working
  W.raiseSideWeight (K.evaluationMap.sideNeed W
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare W)))

/-- The source working request of a derivative plan. -/
def derivativeMonotoneSrc (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  (derivativeMonotoneControlPlan K R).working

/-- The side weight by which the control request is raised. -/
def derivativeMonotoneRaise (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) : ℝ :=
  K.evaluationMap.sideNeed (derivativeMonotoneSrc K R)
    (D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivativeMonotoneSrc K R)))

theorem derivativeMonotoneRaisedPrep_eq (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) :
    K.evaluationMap.prepare (derivativeMonotoneRaised D K R) = derivativeMonotoneBaseRequest D K R :=
  K.evaluationMap.prepare_raiseSideWeight _ _

def derivativeMonotoneNextRequest (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) : PacketRequest m n k b :=
  (laterWordRequestJoin Q (K.evaluationMap.prepare (derivativeMonotoneSrc K R'))).raiseSideWeight
    (derivativeMonotoneRaise D K R')

theorem derivativeMonotonePrep_growthExtension_next (D : PacketData C) (K : DerivativeConstruction C S slot)
    (Q R' : PacketRequest m n k b) :
    (K.evaluationMap.prepare (derivativeMonotoneSrc K R')).GrowthExtension
      (derivativeMonotoneNextRequest D K Q R') :=
  ⟨(laterWordRequestJoin_refines_right Q _).trans
      (PacketRequest.growthExtension_raiseSideWeight _ _).refines,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem derivativeMonotoneNextRequest_wordsKept {D : PacketData C}
    {K : DerivativeConstruction C S slot} {Q R R' : PacketRequest m n k b}
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (refines : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).Refines Q)
    (words : WordsKept ((derivativeMonotoneRaised D K R).overlay Q) R') :
    WordsKept Q (derivativeMonotoneNextRequest D K Q R') := by
  intro held
  have kept : (derivativeMonotoneSrc K R').derivatives ⊆ (derivativeMonotoneSrc K R).derivatives :=
    words held
  have paid : (K.evaluationMap.prepare (derivativeMonotoneSrc K R)).derivatives ⊆ Q.derivatives := by
    rw [derivativeMonotoneRaisedPrep_eq] at refines
    exact refines.2.2.1
  change Q.derivatives ∪ (K.evaluationMap.prepare (derivativeMonotoneSrc K R')).derivatives ⊆ Q.derivatives
  exact Finset.union_subset Finset.Subset.rfl ((reads kept).trans paid)

end Hilbert16.InversePackets.DatumEstimates
