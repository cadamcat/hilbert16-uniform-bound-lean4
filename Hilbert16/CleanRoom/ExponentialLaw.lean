import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialAtoms
import Hilbert16.CleanRoom.ExponentialControlled
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFactors
import Hilbert16.CleanRoom.ExponentialFamilies
import Hilbert16.CleanRoom.ExponentialPaths
import Hilbert16.CleanRoom.ExponentialReadiness
import Hilbert16.CleanRoom.ExponentialRooms
import Hilbert16.CleanRoom.ExponentialSamples
import Hilbert16.CleanRoom.ExponentialSupply
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlan
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Current monomials at arbitrary signed order -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation.Exponential

variable (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)

/-- Continue all the terms of the displayed exponential together
on the selected family. The finite list of factors depends on the
requested labels and is fixed before sampling.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:95–109,223–241,288–354,692–705`. -/
def continuationOn : RoomComplexPathSupply (currentCore C γ) (datumOn C γ source.data) where
  rooms := rooms C source γ
  evaluations := admission C source γ
  ready := ready C source γ
  ready_exists := ready_exists C source γ
  ready_enlarge := ready_enlarge C source γ
  refines _ _ h := (ready_plan C source γ h).1
  retained_joins _ _ h := (ready_plan C source γ h).2.1
  buffer_requests _ _ h := (ready_plan C source γ h).2.2.1
  safe_interval _ _ h := (ready_plan C source γ h).2.2.2.1
  collar_window _ _ h := (ready_plan C source γ h).2.2.2.2.1
  order _ _ h := (ready_plan C source γ h).2.2.2.2.2.1
  planned _ _ h := (ready_plan C source γ h).2.2.2.2.2.2
  controlled_response := controlled C source γ
  lifts := by
    intro R Q h ι A E accepted covers selected jets terms order μ
    obtain ⟨original,evaluation,admitted,eq,agree⟩ := accepted
    subst A
    have same := eq_of_heq agree
    subst E
    let before := displayedPlan_refines_base F C γ (coeff C) (rep C) source.data Q
    have oldRooms : source.path.rooms.familyRoom (demandOn C γ source.data Q) ι original := by
      change source.path.rooms.familyRoom (demandOn C γ source.data Q) ι
        (original.weaken (PacketRequest.refines_refl _) rfl) at selected
      rwa [sameCut_family] at selected
    change OrdinaryTaylorControl (original.weaken (PacketRequest.refines_refl _) rfl)
      (sourcePlan C source γ Q).working.taylorOrder at jets
    rw [sameCut_family] at jets
    let items := terms.flatMap (atoms C γ)
    obtain ⟨cost,H,far,lift⟩ := source.path.lifts _ _
      (source_ready C source γ h) ι original evaluation admitted covers oldRooms jets items order μ
    refine ⟨cost,H,far,?_⟩
    intro points anchor sampled enough dom samples occurrences nonreal incident ordinary
    have needed (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        points q ∈ a.domain (evaluation q) := by
      obtain ⟨u,hu,uses⟩ := List.mem_flatMap.mp ha
      exact paid_atoms γ (evaluation q) (paid C source γ Q) u (samples q u hu) a uses
    have readAt (q : ι) (a : PacketAtom C) (ha : a ∈ items) :
        a.OccursAt (original.test q) (points q) := by
      obtain ⟨u, hu, uses⟩ := List.mem_flatMap.mp ha
      exact paid_occurrences γ (evaluation q) (paid C source γ Q) u
        (samples q u hu) (occurrences q u hu) a uses
    have oldBands (q : ι) : ∃ s j, points q ∈ ((original.test q).geometry.room s j).domain := by
      obtain ⟨s,j,hz⟩ := incident q
      exact ⟨s,j,(original.test q).weaken_domain_subset before hz⟩
    obtain ⟨L,req,inRoom,ok,held,zero,constraints⟩ :=
      lift points anchor sampled enough dom needed readAt nonreal oldBands ordinary
    cases L with
    | mk target family output cov ord service history ask test marks freeLog
        matchedJets input start atPoint bound small geometry poly buffer domains germs =>
      change target = demandOn C γ source.data R at req
      subst target
      let V : ComplexPacketLiftFamily (D := source.data) (R := demandOn C γ source.data Q)
          original evaluation items points cost :=
        ⟨_,family,output,cov,ord,service,history,ask,test,marks,freeLog,matchedJets,
          input,start,atPoint,bound,small,geometry,poly,buffer,domains,germs⟩
      let B := family.weaken (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data R) rfl
      let out := fun q => evaluate γ (output q) (paid C source γ R)
      let path := fun q => initial C source γ V R (history q) (ask q)
      have actual (q : ι) := initial_spec C source γ V held R (history q) (ask q)
        (family.test q) (test q)
      have preserved (q : ι) (u : PacketAtom (currentCore C γ)) (hu : u ∈ terms) :=
        matched γ V q (paid C source γ Q) (paid C source γ R) held u (samples q u hu)
          (fun a ha => List.mem_flatMap.mpr ⟨u,hu,ha⟩)
      let result : ComplexPacketLiftFamily (D := datumOn C γ source.data) (R := Q)
          (original.weaken (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data Q) rfl)
          (fun q => evaluate γ (evaluation q) (paid C source γ Q)) terms points cost :=
        ⟨R,B,out,cov,ord,supply C source γ V held,path,fun q => (actual q).1,
          fun q => (actual q).2.1,fun q => (actual q).2.2.trans (marks q),
          freeLog,matchedJets,input,start,atPoint,bound,small,geometry,poly,buffer,
          fun q u hu => (preserved q u hu).1,fun q u hu => (preserved q u hu).2⟩
      have kept : (rooms C source γ).familyRoom R ι B := by
        change source.path.rooms.familyRoom (demandOn C γ source.data R) ι
          (family.weaken (PacketRequest.refines_refl _) rfl)
        rw [sameCut_family]
        exact inRoom
      exact ⟨result,rfl,kept,⟨family,output,ok,rfl,HEq.rfl⟩,
        ⟨supply_growth C source γ V held, fun q s k hz =>
          (family.test q).mem_weaken_domain_of_backstep (displayedPlan_refines_base F C γ (coeff C) (rep C) source.data R) rfl
            (held.bands q s k ((original.test q).weaken_domain_subset before hz))⟩,zero,constraints⟩

include source in
theorem current_law_of_source : ComplexDatumLaw (currentCore C γ) :=
  ⟨datumOn C γ source.data,⟨continuationOn C source γ⟩,datum_starts C source γ,
    datum_rebase C source γ,datum_growth C source γ⟩

def continuation (C : PacketCore T F n b) (law : ComplexDatumLaw C) (γ : Space m) :
    RoomComplexPathSupply (currentCore C γ) (datum C law γ) :=
  continuationOn C (SourceDatum.ofLaw law) γ

theorem current_law (C : PacketCore T F n b) (law : ComplexDatumLaw C) (γ : Space m) :
    ComplexDatumLaw (currentCore C γ) :=
  current_law_of_source C (SourceDatum.ofLaw law) γ

#print axioms continuation
#print axioms continuationOn
#print axioms current_law_of_source
#print axioms current_law

end Calculation.Exponential

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K}
  {c : Space N} {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The current independent coordinates and scale backgrounds
determine a packet also for an unbounded monomial.
Source: `04-calculus.tex:185–205,315–354`, `05-elimination.tex:264–294`. -/
def StageHistory.MonomialPacket (H : StageHistory source Y B) (γ : Space M) : Prop :=
  (H.packet (.monomial γ)).isSome

end Hilbert16.CleanRoom
