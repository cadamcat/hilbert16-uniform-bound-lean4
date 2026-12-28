import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ConstantAtoms
import Hilbert16.CleanRoom.ConstantControlled
import Hilbert16.CleanRoom.ConstantFamilies
import Hilbert16.CleanRoom.ConstantPaths
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.ConstantSupply
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Root
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The constant operation of the independent arithmetic -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation.Constant

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)

/-- The nullary polynomial keeps the tested base backgrounds,
cutoffs and free inputs. Its lifted family and later histories
come from the same source continuation.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:95–109,185–196,223–241,245–313`. -/
def continuation : RoomComplexPathSupply (core C r) (datum C law r) where
  rooms := rooms C law r
  evaluations := admission C law r
  ready := ready C law r
  ready_exists := ready_exists C law r
  ready_enlarge _ _ _ h le join buffer safe collar :=
    ⟨h.1.trans le,law.choose_spec.1.some.ready_enlarge _ _ _ h.2 le join buffer safe collar⟩
  refines _ _ h := (ready_plan C law r h).1
  retained_joins _ _ h := (ready_plan C law r h).2.1
  buffer_requests _ _ h := (ready_plan C law r h).2.2.1
  safe_interval _ _ h := (ready_plan C law r h).2.2.2.1
  collar_window _ _ h := (ready_plan C law r h).2.2.2.2.1
  order _ _ h := (ready_plan C law r h).2.2.2.2.2.1
  planned _ _ h := (ready_plan C law r h).2.2.2.2.2.2
  controlled_response := controlled C law r
  lifts := by
    intro R Q h ι A E accepted covers selected jets terms order μ
    obtain ⟨original,evaluation,admitted,eq,agree⟩ := accepted
    subst A
    have same := eq_of_heq agree
    subst E
    let before := to_source C law r Q
    have oldRooms : law.choose_spec.1.some.rooms.familyRoom (demand C law r Q) ι original := by
      change law.choose_spec.1.some.rooms.familyRoom (demand C law r Q) ι
        (original.weaken (PacketRequest.refines_refl _) rfl) at selected
      rwa [sameCut_family] at selected
    change OrdinaryTaylorControl (original.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan C law r Q).working.taylorOrder at jets
    rw [sameCut_family] at jets
    let items := terms.flatMap (atoms C r)
    obtain ⟨cost,H,far,lift⟩ := law.choose_spec.1.some.lifts _ _
      (source_ready C law r h) ι original evaluation admitted covers oldRooms jets items order μ
    refine ⟨cost,H,far,?_⟩
    intro points anchor sampled enough dom samples occurrences nonreal incident ordinary
    have needed (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        points q ∈ a.domain (evaluation q) := by
      obtain ⟨u,hu,uses⟩ := List.mem_flatMap.mp ha
      exact paid_atoms C law r (Q := Q) (evaluation q) u (samples q u hu) a uses
    have readAt (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        a.OccursAt (original.test q) (points q) := by
      obtain ⟨u, hu, uses⟩ := List.mem_flatMap.mp ha
      cases u with
      | raw => contradiction
      | backgroundRaw j s α =>
        obtain rfl : a = .backgroundRaw j s α := List.mem_singleton.mp uses
        exact PacketTest.RawSampleOccurrence.of_weaken before (occurrences q _ hu)
      | background s j l =>
        obtain rfl : a = .background s j l := List.mem_singleton.mp uses
        trivial
      | logarithm s j l =>
        obtain rfl : a = .logarithm s j l := List.mem_singleton.mp uses
        trivial
      | cutoff c =>
        obtain rfl : a = .cutoff c := List.mem_singleton.mp uses
        trivial
    have oldBands (q : ι) : ∃ s j, points q ∈ ((original.test q).geometry.room s j).domain := by
      obtain ⟨s,j,hz⟩ := incident q
      exact ⟨s,j,(original.test q).weaken_domain_subset before hz⟩
    obtain ⟨L,req,inRoom,ok,held,zero,constraints⟩ :=
      lift points anchor sampled enough dom needed readAt nonreal oldBands ordinary
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        matchedJets input start atPoint bound small geometry poly buffer domains germs =>
      change target = demand C law r R at req
      subst target
      let V : ComplexPacketLiftFamily (D := law.choose) (R := demand C law r Q)
          original evaluation items points cost :=
        ⟨_,family,output,cov,ord,service,history,ask,test,marks,freeLog,matchedJets,
          input,start,atPoint,bound,small,geometry,poly,buffer,domains,germs⟩
      let B := family.weaken (to_source C law r R) rfl
      let out := fun q => evaluate C law r R (output q)
      let old := fun q => evaluate C law r Q (evaluation q)
      let path := fun q => initial C law r V R (history q) (ask q)
      have actual (q : ι) := initial_spec C law r V held R (history q) (ask q)
        (family.test q) (test q)
      have preserved (q : ι) (u : PacketAtom (core C r)) (hu : u ∈ terms) :
          points q ∈ u.domain (out q) ∧
          ∀ (v : RepresentativeAt u.function (u.evaluation (old q)).lift
                ((original.test q).input (points q)))
            (w : RepresentativeAt u.function (u.evaluation (out q)).lift
                ((B.test q).input (points q))),
            u.function.value v.representative =ᶠ[𝓝 ((original.test q).input (points q))]
              u.function.value w.representative := by
        obtain ⟨Z,hz,rest⟩ := matched C law r (R := R) (Q := Q) V held q u (samples q u hu)
          (fun a ha => List.mem_flatMap.mpr ⟨u,hu,ha⟩) rfl
        have ez : output q = Z := eq_of_heq hz
        subst Z
        exact rest
      let result : ComplexPacketLiftFamily (D := datum C law r) (R := Q)
          (original.weaken (to_source C law r Q) rfl) old terms points cost :=
        ⟨R,B,out,cov,ord,supply C law r V held,path,fun q => (actual q).1,
          fun q => (actual q).2.1,fun q => (actual q).2.2.trans ((marks q).trans
            ((mapping C r).evaluateOverlay_lift (prepared C law r R) (output q)).symm),
          freeLog,matchedJets,input,start,atPoint,bound,small,geometry,poly,buffer,
          fun q u hu => (preserved q u hu).1,fun q u hu => (preserved q u hu).2⟩
      have kept : (rooms C law r).familyRoom R ι B := by
        change law.choose_spec.1.some.rooms.familyRoom (demand C law r R) ι
          (family.weaken (PacketRequest.refines_refl _) rfl)
        rw [sameCut_family]
        exact inRoom
      exact ⟨result,rfl,kept,⟨family,output,ok,rfl,HEq.rfl⟩,
        ⟨supply_growth C law r V held, fun q s k hz =>
          (family.test q).mem_weaken_domain_of_backstep (to_source C law r R) rfl
            (held.bands q s k ((original.test q).weaken_domain_subset before hz))⟩,zero,constraints⟩

include law in
theorem core_law : ComplexDatumLaw (core C r) :=
  ⟨datum C law r,⟨continuation C law r⟩,starts C law r,rebase C law r,growth C law r⟩

#print axioms continuation
#print axioms core_law

end Calculation.Constant

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K}
  {c : Space N} {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The selected constant on the complete stage. -/
def StageHistory.ConstantPacket (H : StageHistory source Y B) (r : ℝ) : Prop :=
  (H.packet (.const r)).isSome

end Hilbert16.CleanRoom
