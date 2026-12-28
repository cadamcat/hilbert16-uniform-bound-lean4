import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Output
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.GeneratedEvaluations
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.PulledLifts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.ResponseInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SourceInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Complex-point continuation of the transported datum

A new request is ready for another when their pushes are ready for the old
datum. A Taylor-controlled family of the transported datum in its rooms is
pushed to such a family of the old datum; the old continuation is asked at
the pushed requests, with the carried atoms and the same complex points, and
its returned lift is carried back to the new request.
Source: 04-calculus.tex:34–41,185–241,663–794.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.AffineSupply

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem atom_lift_eq_of_heq {C : PacketCore Tag F n b}
    {W W' : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (B : ControlledPacketTests F b W' ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (E' : ∀ i, PacketEvaluation C (B.test i))
    (hW : W = W') (hA : HEq A B) (hE : HEq E E') (i : ι) (a : PacketAtom C) :
    (a.evaluation (E i)).lift = (a.evaluation (E' i)).lift := by
  subst W'
  cases eq_of_heq hA
  cases eq_of_heq hE
  rfl

/-- The lifts of the affine datum at its admitted evaluations. An admitted
evaluation retains its full source family and evaluation at the pushed request
(`AffineRetainedEvaluation`); the old continuation is asked there, and its
returned admitted lift is carried back by `pull_retained_liftFamily_admitted`,
keeping the lifted determinations of the carried atoms. Pushing the demand
back to the source history gives its growth bound. The change of ordinary
inputs leaves each incident angular room unchanged.
Source: 03-separation.tex:91–112,1211–1218 and 04-calculus.tex:288–310,795–817.
Source: 04-calculus.tex:93–122,185–241,663–794. -/
theorem affinePathSupply_lifts (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (V : RoomComplexPathSupply P.core P.data) :
    ∀ (R Q : PacketRequest m n k c),
      V.ready (pushRequest b c L R) (pushRequest b c L Q) → ∀ (ι : Type)
      (A : ControlledPacketTests F c ((pullDatum b c L P).plan Q).working ι)
      (E : ∀ i, PacketEvaluation (affineCore b c L P.core) (A.test i)),
      (affineEvaluationRooms L P V.evaluations).accepts Q ι A E →
      A.Covers ((pullDatum b c L P).plan Q).comparisons →
      ((affineRooms c L P V.rooms).holds Q _ A.test) →
      OrdinaryTaylorControl A ((pullDatum b c L P).plan Q).working.taylorOrder →
      ∀ atoms : List (PacketAtom (affineCore b c L P.core)),
        (pullDatum b c L P).coherenceOrder ≤ ((pullDatum b c L P).plan R).working.jetOrder →
        ∀ μ : VanishingModulus, ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
          ∀ points : ι → ℂ,
            (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
            (∀ i j a, 0 < a → a ≤ ((pullDatum b c L P).plan Q).working.taylorOrder →
              ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ))
                (points i).re‖ ≤ μ.value (points i).re) →
            (∀ i, H.Ready (A.test i).path (points i).re) →
            (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
            (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
            (∀ i a, a ∈ atoms → a.OccursAt (A.test i) (points i)) →
            (∀ i, (points i).im ≠ 0) →
            (∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain) →
            (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
              ((pullDatum b c L P).plan R).working.ordinary.smaller) →
              ∃ C : ComplexPacketLiftFamily A E atoms points K,
                C.request = R ∧ ((affineRooms c L P V.rooms).holds C.request _ C.family.test) ∧
                (affineEvaluationRooms L P V.evaluations).accepts C.request ι C.family C.evaluation ∧
                LiftedPrefix C ∧
                (∀ i (j : Fin n), (∀ z, (A.test i).ordinary.value z j = 0) →
                  (∀ z, (C.family.test i).ordinary.value z j = 0) ∧
                    (∀ u, (C.family.test i).ordinary.real_reference u j = 0)) ∧
                ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
                  (∀ z, OrdinaryConstraint c M ((A.test i).ordinary.value z)) →
                    (∀ z, OrdinaryConstraint c M ((C.family.test i).ordinary.value z)) ∧
                    (∀ u, OrdinaryConstraint c M
                      (fun j => ((C.family.test i).ordinary.real_reference u j : ℂ))) := by
  intro R Q hQ ι A E hE hcov hrooms hTaylor atoms horder μ
  obtain ⟨ret⟩ := hE
  have hsourceRooms := ret.source_rooms V.rooms hrooms
  have hsourceCovers := ret.source_covers hcov
  have hsourceTaylor := ret.sourceTaylorControl _ hTaylor
  obtain ⟨source, evaluation, admitted, hfamily, hevaluation⟩ := ret
  subst A
  have hE := eq_of_heq hevaluation
  subst E
  let ν := scaleModulus μ (inverseBound L.symm) (inverseBound_pos L.symm).le
  obtain ⟨K, H, hH, lift⟩ := V.lifts (pushRequest b c L R) (pushRequest b c L Q)
    hQ ι source evaluation admitted hsourceCovers hsourceRooms hsourceTaylor
    (atoms.map (oldAtom b c L)) horder ν
  refine ⟨pullLiftControl b c L K, H, hH, ?_⟩
  intro points hanchor sampled hready hdomains hatoms hoccurs hnonreal hangular hsamples
  have sourceJets (i : ι) (j : Fin n) (a : ℕ) (hp : 0 < a)
      (ha : a ≤ (P.data.plan (pushRequest b c L Q)).working.taylorOrder) :
      ‖realJet a (fun u => ((source.test i).ordinary.real_reference u j : ℂ))
        (points i).re‖ ≤ ν.value (points i).re := by
    have ray := (source.test i).root_ray_of_anchor_le P.core.firstBand
      P.core.firstBand_zero true (hanchor i)
    have hu := ((source.test i).room_ordinary_range ray).1
    rw [← pushPacketTest_pullPacketTest (c := c) L (source.test i),
      realJet_push_reference b c L (pullPacketTest b c L (source.test i)) hu j hp]
    exact sum_coeff_le L.symm j (fun l => sampled i l a hp ha) (μ.nonnegative _)

  have hatoms' : ∀ i a, a ∈ atoms.map (oldAtom b c L) →
      points i ∈ a.domain (evaluation i) := by
    intro i a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    rw [← oldAtom_domain b c L (evaluation i) a']
    exact hatoms i a' ha'
  have hoccurs' : ∀ i a, a ∈ (atoms.map (oldAtom b c L)) → a.OccursAt (source.test i) (points i) := by
    intro i a ha
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    cases a' <;> exact hoccurs i _ ha'
  have hsamples' : ∀ i,
      (fun j => ((source.test i).ordinary.real_reference (points i).re j : ℂ)) ∈
        (P.data.plan (pushRequest b c L R)).working.ordinary.smaller := by
    intro i
    have h := pull_smaller_affine b c L _ (hsamples i)
    change (fun j => (affineOrdinaryMap b c L
      (affineOrdinaryMap c b L.symm ((source.test i).ordinary.real_reference (points i).re)) j : ℂ)) ∈
        (P.data.plan (pushRequest b c L R)).working.ordinary.smaller at h
    have hinverse (t : Space n) :
        affineOrdinaryMap b c L (affineOrdinaryMap c b L.symm t) = t := by
      simpa only [ContinuousLinearEquiv.symm_symm] using
        (affineOrdinaryMap_symm_apply (b := c) (c := b) L.symm t)
    rwa [hinverse] at h
  obtain ⟨C, hrequest, hrooms', hadmitted, hpref, _, hconstraints⟩ :=
    lift points hanchor sourceJets hready hdomains hatoms' hoccurs' hnonreal hangular hsamples'
  obtain ⟨C', same, incident, hrequest', hrooms'', hzero, hconstraints', _, _, hadmitted'⟩ :=
    pull_retained_liftFamily_admitted c L P V.rooms V.evaluations source evaluation
      atoms points K R hanchor hangular C hadmitted hrequest hrooms' hconstraints
  refine ⟨C', hrequest', hrooms'', hadmitted', ⟨?_, ?_⟩, hzero, hconstraints'⟩
  · rw [same]
    intro hist U hU
    exact pullLabelGrowth b c L
      (hpref.growth hist _ ((pushRequest_refines hU).trans (push_pull_refines _)))
  · intro i sign j hz
    rw [incident i]
    exact hpref.bands i sign j hz

/-- The responses of the affine datum that stay in its rooms. A family in the
affine rooms with common Taylor control is pushed to a family in the old rooms
with the old Taylor control; the old datum gives an admitted response in its
rooms with its Taylor control at the pushed retained determinations, and the
response is pulled back (`pullResponse`). The pulled response retains its full
old evaluations (`AffineRetainedEvaluation`).
The whole ordinary test and the later working anchor are retained under the
inverse affine change.
Uniformity: one fixed finite request and one fixed family.
Source: 03-separation.tex:91–100; 04-calculus.tex:34–41,46–77,185–241,780–786. -/
theorem affinePathSupply_controlled_response (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (V : RoomComplexPathSupply P.core P.data) :
    ∀ (R Q : PacketRequest m n k c),
      V.ready (pushRequest b c L R) (pushRequest b c L Q) → ∀ (ι : Type)
      (A : ControlledPacketTests F c ((pullDatum b c L P).plan Q).working ι)
      (seed : ∀ i, PacketFlagEvaluation (affineCore b c L P.core) (A.test i)),
      A.Covers ((pullDatum b c L P).plan Q).comparisons →
      ((affineRooms c L P V.rooms).holds Q _ A.test) →
      OrdinaryTaylorControl A ((pullDatum b c L P).plan Q).working.taylorOrder →
      ∃ response : FlagPacketResponse A seed,
        (affineEvaluationRooms L P V.evaluations).accepts Q ι response.family
          response.evaluation ∧
        ((affineRooms c L P V.rooms).holds Q _ response.family.test) ∧
        Nonempty (OrdinaryTaylorControl response.family
          ((pullDatum b c L P).plan Q).working.taylorOrder) ∧
        (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
        (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
        PlannedCuts ((pullDatum b c L P).plan Q) response ∧
        (∀ Lr : PacketRequest m n k c, Lr.GrowthExtension Q →
          PacketLabelGrowth response.family response.evaluation Lr
            ((pullDatum b c L P).uniform_forward_anchors.growthBound Lr)) ∧
        response.KeepsJoins := by
  intro R Q hready ι A seed hcov hrooms hTaylor
  have hTaylor' : OrdinaryTaylorControl (pushControlled b c L A)
      (P.data.plan (pushRequest b c L Q)).working.taylorOrder :=
    affinePushTaylorControl L A P.core.firstBand P.core.firstBand_zero _ hTaylor
  obtain ⟨O, hadmitted, hOrooms, ⟨hOTaylor⟩, hordinary, hanchor, hcuts, hgrowth, hkeeps⟩ :=
    V.controlled_response (pushRequest b c L R) (pushRequest b c L Q) hready ι
      (pushControlled b c L A) (fun i => pushFlagEvaluation b c L (seed i))
      hcov hrooms hTaylor'
  refine ⟨pullResponse b c L O, ?_, ?_, ?_,
    pullResponse_ordinary L O hordinary, pullResponse_anchor_later L O hanchor,
    ⟨fun t ht => congrArg (affineTruncation b c L) (hcuts.1 t ht),
      fun l sign j t ht matchAt =>
        congrArg (affineTruncation b c L) (hcuts.2 l sign j t ht matchAt)⟩,
    fun Lr hLr => pullLabelGrowth b c L
      (hgrowth (pushRequest b c L Lr) (pushRequest_growthExtension b c L hLr)),
    ⟨fun i j => hkeeps.1 i j, fun i sign j u hf hA => hkeeps.2 i sign j u hf hA⟩⟩
  · refine ⟨{
      family := O.family
      evaluation := O.evaluation
      admitted := hadmitted
      output_family := rfl
      output_evaluation := HEq.rfl }⟩
  · exact V.rooms.holds_of_eq hOrooms (fun i =>
      pushPacketTest_pullPacketTest (c := c) L (O.family.test i))
  · exact ⟨affinePullTaylorControl L O.family P.core.firstBand P.core.firstBand_zero _ hOTaylor⟩

/-- The complex-point continuation of the datum transported by an affine change
of the ordinary inputs. Source: 04-calculus.tex:185–241,663–794. -/
def affinePathSupply (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (V : RoomComplexPathSupply P.core P.data) :
    RoomComplexPathSupply (affineCore b c L P.core) (pullDatum b c L P) where
  rooms := affineRooms c L P V.rooms
  evaluations := affineEvaluationRooms L P V.evaluations
  ready R Q := V.ready (pushRequest b c L R) (pushRequest b c L Q)
  ready_exists R := V.affine_ready_exists L R
  ready_enlarge R Q Q' h hQ hj hb hs hc :=
    V.ready_enlarge _ _ _ h (pushRequest_refines hQ) hj hb hs hc
  refines R Q h := refines_trans (refines_pull_push R) (pullRequest_refines (V.refines _ _ h))
  retained_joins R Q h := V.retained_joins _ _ h
  buffer_requests R Q h := V.buffer_requests _ _ h
  safe_interval R Q h := V.safe_interval _ _ h
  collar_window R Q h := V.collar_window _ _ h
  order R Q h := V.order _ _ h
  planned R Q h := (affine_planned_controls_iff L P R Q).mpr (V.planned _ _ h)
  controlled_response := affinePathSupply_controlled_response c L P V
  lifts := affinePathSupply_lifts c L P V

end Hilbert16.InversePackets.DatumEstimates.AffineSupply
