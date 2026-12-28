import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFactors
import Hilbert16.CleanRoom.ExponentialReadiness
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedPlannedEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Actual source tests of a monomial calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)

abbrev sourcePlan (R : PacketRequest m n k b) := source.data.plan (demandOn C γ source.data R)

abbrev plan (R : PacketRequest m n k b) := (datumOn C γ source.data).plan R

def baseTest (R : PacketRequest m n k b)
    (t : PacketTest F n b (plan C source γ R).working) :
    PacketTest F n b (sourcePlan C source γ R).working :=
  displayedRetypeTest C γ (coeff C) (rep C) R (sourcePlan C source γ R).working t

variable (R : PacketRequest m n k b) {ι : Type}
  (A : ControlledPacketTests F b (plan C source γ R).working ι)

def baseFamily : ControlledPacketTests F b (sourcePlan C source γ R).working ι :=
  displayedRetypeControlledPacketTests C γ (coeff C) (rep C) R (sourcePlan C source γ R).working A

/-- The selected flag retains all the same backgrounds, logarithms
and cutoffs on the original tests.
Source: `04-calculus.tex:46–77,93–122,315–354`. -/
def baseSeed (seed : ∀ q, PacketFlagEvaluation (currentCore C γ) (A.test q)) :
    ∀ q, PacketFlagEvaluation C ((baseFamily C source γ R A).test q) :=
  fun q => {
    lift := (seed q).lift
    root_lifts := (seed q).root_lifts
    background := (seed q).background
    logarithm := (seed q).logarithm
    background_lift := (seed q).background_lift
    logarithm_lift := (seed q).logarithm_lift
    background_identity := (seed q).background_identity
    logarithm_identity := (seed q).logarithm_identity
    cutoffDomain := (seed q).cutoffDomain
    cutoff := (seed q).cutoff }

def rooms : SupplyRooms (currentCore C γ) (datumOn C γ source.data) where
  holds W ι tests := source.path.rooms.holds (demandOn C γ source.data W) ι
    (baseTest C source γ W ∘ tests)
  family_of W ι B h := source.path.rooms.family_of _ ι (baseFamily C source γ W B) h
  selected_angular W ι B admission flags :=
    source.path.rooms.selected_angular _ ι (baseFamily C source γ W B)
      (displayedRetype_admitted C source.data.carrier γ (coeff C) (rep C) W _ admission)
      (baseSeed C source γ W B flags)

/-- Every admitted evaluation is the restriction to the current
finite factors of one accepted original evaluation on the same
source input. Source: `04-calculus.tex:93–109,223–241,315–354`. -/
def admission : DatumEvaluationRooms (currentCore C γ) (datumOn C γ source.data) where
  accepts W ι B computed :=
    ∃ (original : ControlledPacketTests F b (sourcePlan C source γ W).working ι)
      (inputs : ∀ q, PacketEvaluation C (original.test q)),
      source.path.evaluations.accepts (demandOn C γ source.data W) ι original inputs ∧
      B = original.weaken (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data W) rfl ∧
      HEq computed (fun q => evaluate γ (inputs q) (paid C source γ W))

#print axioms baseSeed
#print axioms rooms
#print axioms admission

end Hilbert16.CleanRoom.Calculation.Exponential
