import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.RestrictedBounds.Evaluation
/-! # Retained label growth on smaller chart rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}
  {rs : FlagPacketResponse B seed}

private theorem AngularGeometry.determination_scale_eq_of_path_heq
    {P Q : FreePath F} (G : AngularGeometry P) (H : AngularGeometry Q)
    (path : P = Q) (determination : HEq G.determination H.determination)
    (sign : Bool) (j : Fin m) :
    (G.determination sign j).scale j = (H.determination sign j).scale j := by
  cases path
  have h := eq_of_heq determination
  rw [h]

/-- The original label-growth constant and threshold serve the native
narrowed response. All independent jet maps are unchanged, and the new bands
and fringes lie inside the old ones.
Source: 03-separation.tex:93–112; 04-calculus.tex:288–304. -/
theorem NarrowedResponse.labelGrowth (W : NarrowedResponse rs)
    (L : PacketRequest m n k b) (K : ℝ)
    (growth : PacketLabelGrowth rs.family rs.evaluation L K) :
    PacketLabelGrowth W.family W.restrictedEvaluation L K := by
  rcases growth with ⟨H, hthreshold, G⟩
  have hstart : ∀ i, (rs.family.test i).workingAnchor - R.backstep ≤
      (W.family.test i).workingAnchor - R.backstep := fun i =>
    sub_le_sub_right (W.anchor_response i) _
  have hready : ∀ i u, H.Ready (W.family.test i).path u → H.Ready (rs.family.test i).path u :=
    fun i u h => by rwa [W.path i] at h
  have hwindow : ∀ i u, (W.family.test i).InWindow H u → (rs.family.test i).InWindow H u :=
    fun i u h => ⟨(hstart i).trans h.1, hready i u h.2⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, heq⟩ := hthreshold e he
    exact ⟨t, by simpa only [W.threshold] using ht, heq⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i sign j α word hword z hz
      have hz' : z ∈ (rs.family.test i).mainRegion L H sign j α :=
        PacketTest.mainRegion_mono (W.ownerRegion_subset i) (hstart i) (hready i) hz
      have hjet : (((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z) =
          (((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (W.restrictedEvaluation i) (.raw sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (rs.evaluation i) (.raw sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((W.evaluationAgreement i).atom_jets (.raw sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (W.family.test i).geometry (rs.family.test i).geometry
        (W.path i) (W.determination i) sign j]
      simpa only [W.path i] using
        G.raw_growth i sign j α word hword z hz'
    · intro i sign j α word hword z hz hdem
      have hz' : z ∈ (rs.family.test i).admittedRegion H sign j .fringe :=
        PacketTest.admittedRegion_mono (W.ownerRegion_subset i sign j .fringe) (hstart i)
          (hready i) hz
      have hdem' := PacketTest.mainDemandAt_mono (W.ownerRegion_subset i) hdem
      have hjet : (((W.restrictedEvaluation i).raw sign ⟨j.castSucc, α⟩).jet word z) =
          (((rs.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (W.restrictedEvaluation i) (.raw sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (rs.evaluation i) (.raw sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((W.evaluationAgreement i).atom_jets (.raw sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (W.family.test i).geometry (rs.family.test i).geometry
        (W.path i) (W.determination i) sign j]
      exact G.side_growth i sign j α word hword z hz' hdem'
    · intro i sign j α l hlabel word hword z hz hwin hdem
      have hz' : z ∈ ((rs.family.test i).geometry.room sign j).belowSide := by
        have hdom := BandRoom.belowSide_subset_domain _ hz
        have hdomOld := W.domains i sign j hdom
        have hside := W.side i sign j
        change z ∈ ((W.family.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((W.family.test i).geometry.room sign j).side z.re at hz
        change z ∈ ((rs.family.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((rs.family.test i).geometry.room sign j).side z.re
        exact ⟨hdomOld, by simpa only [hside] using hz.2⟩
      have hjet : (((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) =
          (((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (W.restrictedEvaluation i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (rs.evaluation i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((W.evaluationAgreement i).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (W.family.test i).geometry (rs.family.test i).geometry
        (W.path i) (W.determination i) sign j]
      simpa only [W.path i] using
        G.background_raw_growth i sign j α l hlabel word hword z hz' (hwindow i _ hwin)
          (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)
    · intro i sign j α l hlabel word hword z hz hwin hdem
      have hz' : z ∈ ((rs.family.test i).geometry.room sign j).fringe := by
        exact W.fringes i sign j hz
      have hjet : (((W.restrictedEvaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) =
          (((rs.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (W.restrictedEvaluation i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (rs.evaluation i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((W.evaluationAgreement i).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (W.family.test i).geometry (rs.family.test i).geometry
        (W.path i) (W.determination i) sign j]
      exact G.background_raw_side i sign j α l hlabel word hword z hz' (hwindow i _ hwin)
        (PacketTest.backgroundDemandAt_mono (W.ownerRegion_subset i) hdem)

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
