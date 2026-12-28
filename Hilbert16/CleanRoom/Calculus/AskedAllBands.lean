import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AskedReads
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # The angular estimates which a request asks at every band

A request asks the angular estimates for its own derivative words, at every band, at the forward targets a lead beyond
the backstep of the working request, the lead chosen after the family and the response; at each retained join it asks
the gap of the band as a zero-prefix transition. An answer reads the scalar at the clear points of
every family of its working request whose threshold reads rates and gaps only. The same tests with the rate and gap
comparisons of their threshold form such a family, with the same rooms, controls and paths, and its forward targets are
those of the original family; so the reads hold on every family of the working request. The working request refines
the request with its angles: at a retained join they are equal, and elsewhere they are at most those of the request.
The texts are those of `TargetAngularPacketBoundsFrom`, `TargetCleanedTransitionsFrom` and `TargetAngularAnswerAsked`,
under the names their readers here use.
Source: `03-separation.tex:91–112,132–141,263–265`; `04-calculus.tex:40–43,46–77,95–109,197–205,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- The angular positive estimates of `TargetAngularPacketBounds` which a request asks of a response at a later working
request: for its derivative words, at every band, at the forward targets which lie the lead of `leads` beyond the
backstep of the working request, the leads and constants given before the family.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:40–43,46–77,197–205,540–605`. -/
abbrev TargetAngularPacketBoundsAll (asked : PacketRequest m n k b) (leads : AngularLeads n k) {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  TargetAngularPacketBoundsFrom asked leads O

/-- The cleaned transitions of `TargetCleanedTransitions` which the request of the cuts asks: for its derivative words,
at every band, on the fringes at the forward targets which lie the lead of `leads` beyond the backstep of the working
request, the lead and the bound given before the family.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:40–43,46–77,101–109,494–537`. -/
abbrev TargetCleanedTransitionsAll {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
    (cut : CleanupTruncations C R) (leads : AngularLeads n k) {ι : Type} {tests : ControlledPacketTests F b W ι}
    {flags : ∀ i, PacketFlagEvaluation C (tests.test i)} (O : FlagPacketResponse tests flags) : Prop :=
  TargetCleanedTransitionsFrom cut leads O

/-- The answer of the angular estimates to one request: a demand, a prepared request and cleanup truncations whose
working request carries the estimates which the request asks, on families whose thresholds read rates and gaps only.
The demand refines the request apart from the angles: it may have wider angles. For every set of controls of the family the
leads and constants of the estimates are chosen before the families within these controls. The response is the reply on
the family itself: it keeps the angle and the good contour of every join, and it need not be admitted by the continuation.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:46–77,110–122,197–205,494–605`. -/
abbrev TargetAngularAnswerAll (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (request demand prepared : PacketRequest m n k b)
    (cut : CleanupTruncations C request) : Prop :=
  TargetAngularAnswerAsked C datum continuation mark request demand prepared cut

/-- One answer of the angular estimates which a request asks reads the scalar at the clear points of every family of its
working request, at every band, at the forward targets which lie a lead beyond the backstep of the working request,
the bound, the decay and the lead at each weight and accuracy fixed with the controls before the family.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
theorem bandReads_of_answerAll {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (full : FullForwardData D)
    (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswerAll K D continuation mark R demand prepared cut) :
    let W := (D.plan prepared).working
    let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
    let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
    R.RefinesExceptAngles W ∧
      (∀ j, W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) ∧
      ∀ controls : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧
        (∀ weight ε, 0 ≤ lead weight ε) ∧
      ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls controls →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
        (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m), ∀ z, ClearPoint (A.test i) sign j z →
            (A.test i).workingAnchor - (W.backstep - lead weight ε) < z.re →
            ForwardTargetFrom A (W.backstep - lead weight ε) far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r) :=
  bandReads_of_answerAsked full R answer

/-- The working request of an answer refines the request, angles included. -/
theorem TargetAngularAnswerAll.refines {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    {R demand prepared : PacketRequest m n k b} {cut : CleanupTruncations K R}
    (answer : TargetAngularAnswerAll K D continuation mark R demand prepared cut) :
    R.Refines (D.plan prepared).working :=
  answer.2.2.1

/-- One answer of the angular estimates which a request asks reads the scalar at the clear points of every family of its
working request, at every band, at the forward targets which lie a lead beyond the backstep of the working request,
the bound, the decay and the lead at each weight and accuracy fixed with the controls before the family.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:46–77,95–109,197–205,494–605`. -/
theorem bandReads_of_answerAll_all {D : PacketData K} {continuation : RoomComplexPathSupply K D}
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (full : FullForwardData D) (R : PacketRequest m n k b) {demand prepared : PacketRequest m n k b}
    {cut : CleanupTruncations K R} (answer : TargetAngularAnswerAll K D continuation mark R demand prepared cut) :
    let W := (D.plan prepared).working
    let reference := W.familyAdmission (D.familyReserve prepared) (D.familyReserve_nonnegative prepared)
    let fit := W.refines_familyAdmission (D.familyReserve_nonnegative prepared)
    R.Refines W ∧
      (∀ j, W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) ∧
      ∀ controls : FamilyControls m, ∃ (M p : ℝ) (lead : ℝ → ℝ → ℝ), 0 < M ∧ 0 < p ∧
        (∀ weight ε, 0 ≤ lead weight ε) ∧
      ∀ {ι : Type} (B : ControlledPacketTests F b reference ι),
      let A := B.weaken fit rfl
      ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), B.WithinControls controls →
        Nonempty (OrdinaryTaylorControl B reference.taylorOrder) → D.carrier.Carries B →
        (∀ i, (seed i).lift = mark (A.test i).path.freeLog) →
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i sign (j : Fin m) z, ClearPoint (A.test i) sign j z →
            (A.test i).workingAnchor - (W.backstep - lead weight ε) < z.re →
            ForwardTargetFrom A (W.backstep - lead weight ε) far i z →
            ∃ r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) ((seed i).lift sign j) ((A.test i).input z),
              BandRead K R M weight ε (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
              (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
                BandSeam K R (M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re))
                  (seed i).lift r) := by
  intro W reference fit
  obtain ⟨_, held, reads⟩ := bandReads_of_answerAll full R answer
  refine ⟨answer.refines, held, fun hard => ?_⟩
  obtain ⟨M, p, lead, M0, p0, lead0, read⟩ := reads hard
  refine ⟨M, p, lead, M0, p0, lead0, ?_⟩
  intro ι B A seed hardB taylor carried marks weight ε hε
  let rateReference := RateFamily.rateFamily B
  have carriedRate : D.carrier.Carries rateReference :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨far, common, at_far⟩ := read rateReference seed (RateFamily.withinControls hardB) taylor
    carriedRate marks (fun _ he => (rateGapThreshold_shape B he).1) weight ε hε
  exact ⟨far, common, fun i sign j z clear late target => at_far i sign j z clear late target.rateFamily⟩

#print axioms TargetAngularPacketBoundsAll
#print axioms TargetCleanedTransitionsAll
#print axioms TargetAngularAnswerAll
#print axioms bandReads_of_answerAll
#print axioms TargetAngularAnswerAll.refines
#print axioms bandReads_of_answerAll_all

end Hilbert16.CleanRoom
