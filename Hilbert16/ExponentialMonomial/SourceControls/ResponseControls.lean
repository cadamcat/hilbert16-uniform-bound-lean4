import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Source controls on the same displayed planned response -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Numerical source comparisons and loss transport refer to one fixed pair
of base and displayed responses, including their actual source lists. -/
structure DisplayedResponseControls {C Q : PacketCore Tag F n b}
    {R S : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {A' : ControlledPacketTests F b S ι}
    {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {E' : ∀ i, PacketFlagEvaluation Q (A'.test i)}
    (base : FlagPacketResponse A E) (output : FlagPacketResponse A' E') : Prop where
  transport : PreparedBoundsOutput base.bounds output.bounds
  join_precision : output.bounds.joinPrecision = base.bounds.joinPrecision
  join_weight : output.bounds.joinWeight = base.bounds.joinWeight
  join_reserve : base.bounds.joinReserve ≤ output.bounds.joinReserve
  factors : ∀ so : PacketSourceIndex output.bounds.toUniformPacketBounds,
    ∃ si : PacketSourceIndex base.bounds.toUniformPacketBounds,
      si.member = so.member ∧ si.sign = so.sign ∧ si.band = so.band ∧
      so.term.mechanism.joinIndex = si.term.mechanism.joinIndex ∧
      so.term.cost = si.term.cost ∧
      (1 / 2 : ℝ) * si.term.precision ≤ so.term.precision ∧
      (1 / 2 : ℝ) * si.term.costLower ≤ so.term.costLower ∧ so.active ⊆ si.active
  path : ∀ i, (output.family.test i).path = (base.family.test i).path
  geometry : ∀ i, HEq (output.family.test i).geometry (base.family.test i).geometry

/-- The actual base response selected on the retyped displayed tests. -/
def displayedPlannedBaseResponse (C : PacketCore Tag F n b) (D : PacketData C)
    (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b ((displayedPlan F C gamma scaleCoeff scaleRep D) R).working ι)
    (hA : A.Covers ((displayedPlan F C gamma scaleCoeff scaleRep D) R).comparisons)
    (hr : displayedFamilyRooms C D gamma scaleCoeff scaleRep R ι A)
    (E : ∀ i, PacketFlagEvaluation (displayedCore F C gamma scaleCoeff scaleRep) (A.test i)) :=
  let Rsrc := displayedBaseRequest F C gamma scaleCoeff scaleRep D R
  let P := D.plan Rsrc
  let A0 := displayedRetypeControlledPacketTests C gamma scaleCoeff scaleRep R P.working A
  have hCov : A0.Covers P.comparisons := by
    change A.Covers P.comparisons
    simpa [P, displayedPlan] using hA
  let E0 : ∀ i, PacketFlagEvaluation C (A0.test i) := fun i => {
    lift := (E i).lift
    root_lifts := (E i).root_lifts
    background := fun sign j l => (E i).background sign j l
    logarithm := fun sign j l => (E i).logarithm sign j l
    background_lift := (E i).background_lift
    logarithm_lift := (E i).logarithm_lift
    background_identity := (E i).background_identity
    logarithm_identity := (E i).logarithm_identity
    cutoffDomain := (E i).cutoffDomain
    cutoff := (E i).cutoff }
  D.planned_response Rsrc ι A0 hCov hr E0

end Hilbert16.ExponentialMonomial
