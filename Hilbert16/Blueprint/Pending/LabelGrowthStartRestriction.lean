import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem AngularGeometry.determination_scale_eq_of_path_heq
    {P Q : FreePath F} (G : AngularGeometry P) (H : AngularGeometry Q)
    (path : P = Q) (determination : HEq G.determination H.determination)
    (sign : Bool) (j : Fin m) :
    (G.determination sign j).scale j = (H.determination sign j).scale j := by
  cases path
  have h := eq_of_heq determination
  rw [h]

/-- Any earlier label-growth constant remains valid after a later start.
Keep its numerical threshold, whose expressions remain in Q.family.threshold.
In the four growth clauses use the room inclusions, retained side functions,
unchanged determinations and paths, and global equality of raw atom jets.
Source: 03-separation.tex:93–112; 04-calculus.tex:288–304. -/
theorem labelGrowth_startRestriction {A : ControlledPacketTests F b R ι}
    {s a : ι → ℝ} (Q : ControlledPacketStartRestriction A s a)
    (ha : ∀ i, (A.test i).workingAnchor ≤ a i)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {E' : ∀ i, PacketEvaluation C (Q.family.test i)}
    (agree : ∀ i, PacketStartEvaluationAgreement (E i) (E' i))
    (L : PacketRequest m n k b) (K : ℝ) (growth : PacketLabelGrowth A E L K) :
    PacketLabelGrowth Q.family E' L K := by
  rcases growth with ⟨H, hthreshold, G⟩
  have hstart : ∀ i, (A.test i).workingAnchor - R.backstep ≤
      (Q.family.test i).workingAnchor - R.backstep := fun i =>
    sub_le_sub_right ((ha i).trans_eq ((Q.tests i).anchor).symm) _
  have hready : ∀ i u, H.Ready (Q.family.test i).path u → H.Ready (A.test i).path u :=
    fun i u h => by rwa [(Q.tests i).path] at h
  have hwindow : ∀ i u, (Q.family.test i).InWindow H u → (A.test i).InWindow H u :=
    fun i u h => ⟨(hstart i).trans h.1, hready i u h.2⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, heq⟩ := hthreshold e he
    exact ⟨t, by simpa only [Q.threshold] using ht, heq⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i sign j α word hword z hz
      have hz' : z ∈ (A.test i).mainRegion L H sign j α :=
        PacketTest.mainRegion_mono (Q.tests i).ownerRegion_subset (hstart i) (hready i) hz
      have hjet : (((E' i).raw sign ⟨j.castSucc, α⟩).jet word z) =
          (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (E' i) (.raw sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (E i) (.raw sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((agree i).atom_jets (.raw sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (Q.family.test i).geometry (A.test i).geometry
        (Q.tests i).path (Q.tests i).determination sign j]
      simpa only [(Q.tests i).path] using
        G.raw_growth i sign j α word hword z hz'
    · intro i sign j α word hword z hz hdem
      have hz' : z ∈ (A.test i).admittedRegion H sign j .fringe :=
        PacketTest.admittedRegion_mono ((Q.tests i).ownerRegion_subset sign j .fringe) (hstart i)
          (hready i) hz
      have hdem' := PacketTest.mainDemandAt_mono (Q.tests i).ownerRegion_subset hdem
      have hjet : (((E' i).raw sign ⟨j.castSucc, α⟩).jet word z) =
          (((E i).raw sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (E' i) (.raw sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (E i) (.raw sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((agree i).atom_jets (.raw sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (Q.family.test i).geometry (A.test i).geometry
        (Q.tests i).path (Q.tests i).determination sign j]
      exact G.side_growth i sign j α word hword z hz' hdem'
    · intro i sign j α l hlabel word hword z hz hwin hdem
      have hz' : z ∈ ((A.test i).geometry.room sign j).belowSide := by
        have hdom := BandRoom.belowSide_subset_domain _ hz
        rw [(Q.tests i).domains sign j] at hdom
        have hside := (Q.tests i).rooms sign j |>.2.2.1
        change z ∈ ((Q.family.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((Q.family.test i).geometry.room sign j).side z.re at hz
        change z ∈ ((A.test i).geometry.room sign j).domain ∧
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re
        exact ⟨hdom.1, by simpa only [hside] using hz.2⟩
      have hjet : (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) =
          (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (E' i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (E i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((agree i).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (Q.family.test i).geometry (A.test i).geometry
        (Q.tests i).path (Q.tests i).determination sign j]
      simpa only [(Q.tests i).path] using
        G.background_raw_growth i sign j α l hlabel word hword z hz' (hwindow i _ hwin)
          (PacketTest.backgroundDemandAt_mono (Q.tests i).ownerRegion_subset hdem)
    · intro i sign j α l hlabel word hword z hz hwin hdem
      have hz' : z ∈ ((A.test i).geometry.room sign j).fringe := by
        rw [(Q.tests i).fringes sign j] at hz
        exact hz.1
      have hjet : (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) =
          (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z) := by
        change (PacketAtom.evaluation (E' i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z =
          (PacketAtom.evaluation (E i) (.backgroundRaw l sign ⟨j.castSucc, α⟩)).jet word z
        exact congrFun (congrFun
          ((agree i).atom_jets (.backgroundRaw l sign ⟨j.castSucc, α⟩)) word) z
      rw [hjet, AngularGeometry.determination_scale_eq_of_path_heq
        (Q.family.test i).geometry (A.test i).geometry
        (Q.tests i).path (Q.tests i).determination sign j]
      exact G.background_raw_side i sign j α l hlabel word hword z hz' (hwindow i _ hwin)
        (PacketTest.backgroundDemandAt_mono (Q.tests i).ownerRegion_subset hdem)

end Hilbert16.Blueprint
