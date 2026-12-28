import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Atoms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardReceipts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Paths
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Response
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Supply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Complex continuation of a captured polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (X : PacketTuple C s)
  (maps : ∀ i, LooseEvaluationMap C (X.core i)) (p : PacketPolynomial s) (law : ComplexDatumLaw C)
  (reads : ∀ i, PreparationReadsWords (maps i).prepare)
  (rawReads : RawSampleTransport X maps p law)

/-- The captured polynomial keeps the tested base backgrounds,
cutoffs and free inputs. Its lifted family and later histories
come from the same source continuation.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:95–109,185–196,223–241,245–313`. -/
def continuation : RoomComplexPathSupply (polyOrdinaryTerminalCore X p) (datum X maps p law reads) where
  rooms := rooms X maps p law reads
  evaluations := admission X maps p law reads
  ready := ready X maps p law
  ready_exists := ready_exists X maps p law
  ready_enlarge _ _ _ h le join buffer safe collar :=
    ⟨h.1.trans le,law.choose_spec.1.some.ready_enlarge _ _ _ h.2 le join buffer safe collar⟩
  refines _ _ h := (ready_plan X maps p law reads h).1
  retained_joins _ _ h := (ready_plan X maps p law reads h).2.1
  buffer_requests _ _ h := (ready_plan X maps p law reads h).2.2.1
  safe_interval _ _ h := (ready_plan X maps p law reads h).2.2.2.1
  collar_window _ _ h := (ready_plan X maps p law reads h).2.2.2.2.1
  order _ _ h := (ready_plan X maps p law reads h).2.2.2.2.2.1
  planned _ _ h := (ready_plan X maps p law reads h).2.2.2.2.2.2
  controlled_response := controlled X maps p law reads
  lifts := by
    intro R Q h ι A E accepted covers selected jets terms order μ
    obtain ⟨original,evaluation,admitted,eq,agree⟩ := accepted
    subst A
    have same := eq_of_heq agree
    subst E
    let before := to_source X maps p law Q
    have oldRooms : law.choose_spec.1.some.rooms.familyRoom (demand X maps p law Q) ι original := by
      change law.choose_spec.1.some.rooms.familyRoom (demand X maps p law Q) ι
        (original.weaken (PacketRequest.refines_refl _) rfl) at selected
      rwa [sameCut_family] at selected
    change OrdinaryTaylorControl (original.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan X maps p law Q).working.taylorOrder at jets
    rw [sameCut_family] at jets
    let items := terms.flatMap (atoms X maps p law rawReads)
    obtain ⟨cost,H,far,lift⟩ := law.choose_spec.1.some.lifts _ _
      (source_ready X maps p law h) ι original evaluation admitted covers oldRooms jets items order μ
    refine ⟨cost,H,far,?_⟩
    intro points anchor sampled enough dom samples occurrences nonreal incident ordinary
    have needed (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        points q ∈ a.domain (evaluation q) := by
      obtain ⟨u,hu,uses⟩ := List.mem_flatMap.mp ha
      exact paid_atoms X maps p law rawReads (Q := Q) (evaluation q) u (samples q u hu) a uses
    have used (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        a.OccursAt (original.test q) (points q) := by
      obtain ⟨u, hu, reads⟩ := List.mem_flatMap.mp ha
      have occurrence := occurrences q u hu
      have originalOccurrence : u.OccursAt (original.test q) (points q) := by
        cases u <;> first | exact PacketTest.RawSampleOccurrence.of_weaken before occurrence | trivial
      exact occurs_atoms X maps p law rawReads u originalOccurrence a reads
    have oldBands (q : ι) : ∃ s j, points q ∈ ((original.test q).geometry.room s j).domain := by
      obtain ⟨s,j,hz⟩ := incident q
      exact ⟨s,j,(original.test q).weaken_domain_subset before hz⟩
    obtain ⟨L,req,inRoom,ok,held,zero,constraints⟩ :=
      lift points anchor sampled enough dom needed used nonreal oldBands ordinary
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        matchedJets input start atPoint bound small geometry poly buffer domains germs =>
      change target = demand X maps p law R at req
      subst target
      let V : ComplexPacketLiftFamily (D := law.choose) (R := demand X maps p law Q)
          original evaluation items points cost :=
        ⟨_,family,output,cov,ord,service,history,ask,test,marks,freeLog,matchedJets,
          input,start,atPoint,bound,small,geometry,poly,buffer,domains,germs⟩
      let B := family.weaken (to_source X maps p law R) rfl
      let out := fun q => evaluate X maps p law R (output q)
      let old := fun q => evaluate X maps p law Q (evaluation q)
      let path := fun q => initial X maps p law V R (history q) (ask q)
      have actual (q : ι) := initial_spec X maps p law V held R (history q) (ask q)
        (family.test q) (test q)
      have preserved (q : ι) (u : PacketAtom (polyOrdinaryTerminalCore X p)) (hu : u ∈ terms) :
          points q ∈ u.domain (out q) ∧
          ∀ (v : RepresentativeAt u.function (u.evaluation (old q)).lift
                ((original.test q).input (points q)))
            (w : RepresentativeAt u.function (u.evaluation (out q)).lift
                ((B.test q).input (points q))),
            u.function.value v.representative =ᶠ[𝓝 ((original.test q).input (points q))]
              u.function.value w.representative := by
        obtain ⟨Z,hz,rest⟩ := matched X maps p law rawReads (R := R) (Q := Q) V held q u (samples q u hu)
          (fun a ha => List.mem_flatMap.mpr ⟨u,hu,ha⟩) rfl
        have ez : output q = Z := eq_of_heq hz
        subst Z
        exact rest
      let result : ComplexPacketLiftFamily (D := datum X maps p law reads) (R := Q)
          (original.weaken (to_source X maps p law Q) rfl) old terms points cost :=
        ⟨R,B,out,cov,ord,supply X maps p law reads V held,path,fun q => (actual q).1,
          fun q => (actual q).2.1,fun q => (actual q).2.2.trans ((marks q).trans
            ((mapping X maps p).evaluateOverlay_lift (prepared X maps p law R) (output q)).symm),
          freeLog,matchedJets,input,start,atPoint,bound,small,geometry,poly,buffer,
          fun q u hu => (preserved q u hu).1,fun q u hu => (preserved q u hu).2⟩
      have kept : (rooms X maps p law reads).familyRoom R ι B := by
        change law.choose_spec.1.some.rooms.familyRoom (demand X maps p law R) ι
          (family.weaken (PacketRequest.refines_refl _) rfl)
        rw [sameCut_family]
        exact inRoom
      exact ⟨result,rfl,kept,⟨family,output,ok,rfl,HEq.rfl⟩,
        ⟨supply_growth X maps p law reads V held, fun q s k hz =>
          (family.test q).mem_weaken_domain_of_backstep (to_source X maps p law R) rfl
            (held.bands q s k ((original.test q).weaken_domain_subset before hz))⟩,zero,constraints⟩

include maps law reads rawReads in
theorem core_law : ComplexDatumLaw (polyOrdinaryTerminalCore X p) :=
  ⟨datum X maps p law reads, ⟨continuation X maps p law reads rawReads⟩,
    polynomialData_forwardReceipts X maps p law.choose reads
      law.choose_spec.2.1 law.choose_spec.2.2.1 law.choose_spec.2.2.2⟩

#print axioms continuation
#print axioms core_law

end Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
