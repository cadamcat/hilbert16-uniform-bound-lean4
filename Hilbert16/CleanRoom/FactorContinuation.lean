import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPlan
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Reusing a continuation on a larger finite operand request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected source first prepares for the output and all of
its factors. The extra uses of the eventual input are paid by
readiness under enlargement. Source: `04-calculus.tex:46–77,223–241,
356–402,692–705`. -/
def factorReady (R Q : PacketRequest m n k b) : Prop :=
  law.choose_spec.1.some.ready (factorRequest C law i R) Q

theorem factorReady_expanded {R Q : PacketRequest m n k b} (h : factorReady C law i R Q) :
    law.choose_spec.1.some.ready (factorRequest C law i R) (factorRequest C law i Q) :=
  law.choose_spec.1.some.ready_enlarge _ Q _ h (factorRequest_extends C law i Q)
    rfl (fun _ hp => hp) le_rfl le_rfl

/-- Only the request at which a family is presented changes.
In particular the histories through the interpolated points use
the actual source supply returned for those points. All incident
bands, free paths and affine constraints are kept.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,692–705`. -/
def factorContinuation : RoomComplexPathSupply C (factorDatum C law i) where
  rooms := factorRooms C law i
  evaluations := factorEvaluations C law i
  ready := factorReady C law i
  ready_exists R := law.choose_spec.1.some.ready_exists (factorRequest C law i R)
  ready_enlarge R := law.choose_spec.1.some.ready_enlarge (factorRequest C law i R)
  refines R Q h := (factorRequest_extends C law i R).trans
    (law.choose_spec.1.some.refines (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h))
  retained_joins R Q h :=
    law.choose_spec.1.some.retained_joins (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h)
  buffer_requests R Q h :=
    law.choose_spec.1.some.buffer_requests (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h)
  safe_interval R Q h :=
    law.choose_spec.1.some.safe_interval (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h)
  collar_window R Q h :=
    law.choose_spec.1.some.collar_window (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h)
  order R Q h := law.choose_spec.1.some.order (factorRequest C law i R) (factorRequest C law i Q)
      (factorReady_expanded C law i h)
  planned R Q h := law.choose_spec.1.some.planned (factorRequest C law i R) Q h
  controlled_response := by
    intro R Q h ι A seed cov room jets
    obtain ⟨response,admitted,inside,taylor,ordinary,anchor,cuts,growth,keeps⟩ :=
      law.choose_spec.1.some.controlled_response _ _ (factorReady_expanded C law i h)
        ι A seed cov room jets
    exact ⟨response,admitted,inside,taylor,ordinary,anchor,cuts,
      fun L le => growth L (le.trans (factorRequest_growth C law i Q)),keeps⟩
  lifts := by
    intro R Q h ι A E admitted cov room jets atoms order μ
    obtain ⟨K,H,far,produce⟩ := law.choose_spec.1.some.lifts _ _
      (factorReady_expanded C law i h) ι A E admitted cov room jets atoms order μ
    refine ⟨K,H,far,?_⟩
    intro points anchor sampled ready dom samples occurrences nonreal incident ordinary
    obtain ⟨L,eq,rooms,accepted,retained,zero,constraints⟩ :=
      produce points anchor sampled ready dom samples occurrences nonreal incident ordinary
    cases L with
    | mk demand family evaluation covers order supply history req test lifts freeLog
        jets input anchor ready bound small geometry poly buffer domains germs =>
      change demand = factorRequest C law i R at eq
      subst demand
      let S : PacketAvailability C (factorPlan C law i) := {
        supply with
        initial_joins := fun B => supply.initial_joins (factorRequest C law i B)
        through_anchors := fun B => supply.through_anchors (factorRequest C law i B) }
      let lift : ComplexPacketLiftFamily (D := factorDatum C law i) (R := Q) A E atoms points K :=
        ⟨R,family,evaluation,covers,order,S,history,req,test,lifts,freeLog,
          jets,input,anchor,ready,bound,small,geometry,poly,buffer,domains,germs⟩
      exact ⟨lift,rfl,rooms,accepted,⟨retained.growth,retained.bands⟩,zero,constraints⟩

#print axioms factorContinuation

end Hilbert16.CleanRoom.Calculation
