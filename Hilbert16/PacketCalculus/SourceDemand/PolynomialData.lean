import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedBackground
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedCoherence
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedForwardAnchors
import Hilbert16.PacketCalculus.SourceDemand.Pending.CapturedTransition
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsRefines
import Hilbert16.PacketCalculus.SourceDemand.PolynomialAvailability
import Hilbert16.PacketCalculus.SourceDemand.PolynomialGrowth
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialResponse
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
/-!
# Polynomial data with a captured base demand

The polynomial data use the actual canonical-demand plan, its availability
and its single selected base-response construction. The output core and
polynomial evaluation map retain the original polynomial construction.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Full polynomial data assembled at the captured base request. -/
def polyCapturedOrdinaryPacketData (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare) : PacketData (polyOrdinaryTerminalCore A p) where
  regime := polyOrdinaryRegime A p D
  plan := polyCapturedPreparedPlan A evalMap p D
  familyRooms := polyCapturedFamilyRooms A evalMap p D
  carrier := D.carrier.transfer _ (polyRealDomain_subset A) (fun _ _ => rfl) fun _ _ => rfl
  familyReserve R := D.familyReserve (polyCapturedBaseRequest A evalMap p D R)
  familyReserve_nonnegative R := D.familyReserve_nonnegative (polyCapturedBaseRequest A evalMap p D R)
  familyRooms_angular := polyCapturedFamilyRooms_angular A evalMap p D
  coherenceOrder := polyCoherenceOrder A p D
  coherence := polyCapturedCoherence A evalMap p D
  availability := polyCapturedAvailability A evalMap p D reads
  uniform_forward_anchors := polyCapturedForwardAnchors A evalMap p D reads
  ordinary_room := by
    intro R t ht
    let U := withUniformCaps R 1 zero_lt_one
    let M := polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p
    have h_src : (polyControlPlan A p D U).working.Refines (polyBaseRequest A evalMap p D U) :=
      (M.refines _).trans (polyPrepared_growthExtension_base A evalMap p D U).refines
    have h_ref := (restrictCaps_refines h_src R.maximumJoinEpsilon R.maximumJoinEpsilon_positive).trans
      (D.plan (polyCapturedBaseRequest A evalMap p D R)).refines
    exact polyOrdinaryPlan_ordinaryRoom A p D (withZeros C U) t (h_ref.2.2.2.2.2.2.2.2.2.2.2.2.1 ht)
  independent_tests R T :=
    ⟨((polyCapturedAvailability A evalMap p D reads).through_anchors R T).choose⟩
  planned_response := polyCapturedPlannedResponse A evalMap p D
  planned_transition := polyCapturedPlannedTransition A evalMap p D
  planned_background := polyCapturedPlannedBackground A evalMap p D
  planned_growth := by
    intro R ι A' h hr E L hL
    exact polyCapturedPlannedGrowth A evalMap p D R ι A' h hr E L hL

/-- A polynomial packet using the captured-data constructor and the original
prepared polynomial evaluation map. -/
def polyCapturedPolynomialPacket (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (hsame : ∀ i (R : PacketRequest m n k b), ((evalMap i).prepare R).ControlsSame R)
    (hinv : ∀ (i : Fin s) (L L' : PacketRequest m n k b), L.SameGrowthShape L' →
      (∀ K, (evalMap i).growthTransport L K = (evalMap i).growthTransport L' K) ∧
        ((evalMap i).prepare L).SameGrowthShape ((evalMap i).prepare L')) : PolynomialPacket A p where
  core := polyOrdinaryTerminalCore A p
  data := polyCapturedOrdinaryPacketData A evalMap p D
    (fun i => PreparationReadsWords.of_controlsSame (hsame i))
  path_supply := (polyCapturedOrdinaryPacketData A evalMap p D
    (fun i => PreparationReadsWords.of_controlsSame (hsame i))).availability
  evaluationMap := polyOrdinaryPreparedMap (polySourceTuple A evalMap) p hsame hinv
  free_domain := polyOrdinaryTerminalCore_free_domain A p
  actual := polyOrdinaryCentralOperation A p
  formal := polyOrdinaryTerminalCore_formal A p

end Hilbert16.PacketCalculus.SourceDemand
