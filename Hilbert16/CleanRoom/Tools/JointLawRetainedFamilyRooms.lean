import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.RequestRooms.AngularRooms
/-! # Retained collars on a whole selected family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι : Type}

/-- Restrict all later collar rooms at once, keeping the chosen thresholds,
working anchors, ordinary tests, band lifts and angular parameters of the
family. Each retained collar is contained in the corresponding old collar.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287; 04-calculus.tex:34–77,95–109. -/
theorem prepareRetainedFamilyRooms_with_readback (old : ι → PacketTest F n b R)
    (A : ControlledPacketTests F b S ι) (angular : A.InAngularRooms)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (same : ∀ i, SamePacketPath (old i) (A.test i))
    (later : ∀ i, (old i).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (constant : ∀ i, (old i).geometry.constant ≤ (A.test i).geometry.constant)
    (angles : ∀ i j, j ∈ R.retainedJoins → (A.test i).geometry.epsilon j = (old i).geometry.epsilon j)
    (contours : ∀ i sign j, j ∈ R.retainedJoins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).good u = ((old i).geometry.room sign j).good u) :
    ∃ B : ControlledPacketTests F b S ι, ∃ E : ∀ i, PacketFlagEvaluation C (B.test i),
      B.InAngularRooms ∧ RoomComparisonReadback A B ∧
      (∀ i, SamePacketPath (A.test i) (B.test i) ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart ∧
        (E i).lift = (seed i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good) ∧
      (∀ i sign j, j ∈ R.retainedJoins → ((B.test i).geometry.room sign j).collar ⊆
        ((old i).geometry.room sign j).collar) ∧
      ∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N) := by
  have realRates (i : ι) : (old i).path.rate = (A.test i).path.rate := by
    unfold FreePath.rate
    rw [(same i).2.1]
  choose G start det bound side power epsilon error order logPower buffer rooms starts root lower width domains using
    fun i => AngularGeometry.exists_retainedCollars_of_same_rate (A.test i).geometry (old i).geometry
      (realRates i) R.retainedJoins (A.test i).geometry.commonStart le_rfl (later i) (constant i)
      (angles i) (contours i)
  obtain ⟨B, tests, comparisons, _, taylor⟩ := ControlledPacketTests.onSubgeometry A G
    (fun i => (start i).ge) domains det side epsilon order error logPower A.commonBound
    (fun i => (bound i).le.trans ((A.geometry_bound i).trans (le_max_left _ _)))
    A.bufferBound (fun i => (buffer i).le.trans (A.buffer_bound i))
  have read (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have path (i : ι) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let E (i : ι) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (seed i)
      (funext fun z => PacketTest.SameInputs.input_eq (path i) z)
      (fun sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ domains i sign j)
      (fun sign j l z => by rw [read i (fun D => (D.determination sign j).background z l), det i])
      (fun sign j l z => by rw [read i (fun D => (D.determination sign j).logarithm l z), det i])
  have anchor (i : ι) : (B.test i).workingAnchor = (A.test i).workingAnchor := by
    rw [(tests i).2.2.2, start i, (A.test i).geometry_backstep]
    ring
  have keepEpsilon (i : ι) : (B.test i).geometry.epsilon = (A.test i).geometry.epsilon :=
    (read i (fun D => D.epsilon)).trans (epsilon i)
  have keepGood (i : ι) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good :=
    (read i (fun D => (D.room sign j).good)).trans (rooms i sign j).1
  have readback : RoomComparisonReadback A B := by
    refine ⟨comparisons, fun i sign j => (read i (fun D => (D.room sign j).domain)).symm ▸ domains i sign j, ?_,
      fun i => ((read i (fun D => D.sidePower)).trans (power i)).le⟩
    intro i sign j z _
    rw [read i (fun D => (D.determination sign j).logarithm j z), det i]
  refine ⟨B, E, ?_, readback, fun i => ⟨path i, anchor i, (read i (fun D => D.commonStart)).trans (start i),
    rfl, keepEpsilon i, keepGood i⟩, ?_, taylor⟩
  · obtain ⟨p, weight, h⟩ := angular
    refine ⟨p, weight, fun i => ?_⟩
    have original := h i
    refine ⟨fun j => (congrFun (keepEpsilon i) j).trans (original.1 j), ?_, ?_, ?_, ?_⟩
    · rw [read i (fun D => D.sideWeight), side i]
      exact original.2.1
    · intro sign j u past
      rw [read i (fun D => (D.room sign j).start), starts i, ← (A.test i).geometry.common_start sign j] at past
      rw [read i (fun D => D.room sign j), (rooms i sign j).2.1, (rooms i sign j).2.2.1,
        (rooms i sign j).2.2.2, read i (fun D => D.constant), read i (fun D => D.bufferPower),
        bound i, buffer i, (tests i).1]
      exact original.2.2.1 sign j u past
    · rw [read i (fun D => D.sidePower), read i (fun D => D.bufferPower), power i, buffer i]
      exact original.2.2.2.1
    · intro sign j zero u past
      rw [read i (fun D => (D.room sign j).start), starts i, ← (A.test i).geometry.common_start sign j] at past
      rw [read i (fun D => (D.room sign j).lower), root i sign j zero, (tests i).1]
      exact original.2.2.2.2 sign j zero u past
  · intro i sign j retained z hz
    rw [read i (fun D => (D.room sign j).collar)] at hz
    have past : (A.test i).geometry.commonStart < z.re := by
      have h := hz.1.1
      rw [starts i] at h
      exact h
    have oldPast : ((old i).geometry.room sign j).start < z.re := by
      rw [(old i).geometry.common_start]
      exact (later i).trans_lt past
    have insideWidth : |signedHeight sign z - ((old i).geometry.room sign j).good z.re| <
        ((old i).geometry.room sign j).collarWidth z.re := by
      rw [← contours i sign j retained z.re past, ← (rooms i sign j).1]
      exact hz.2.trans_le (width i sign j retained z.re)
    have heights := abs_lt.mp insideWidth
    have ordered := ((old i).geometry.room sign j).ordered z.re oldPast
    have wide := ((old i).geometry.room sign j).side_positive z.re oldPast
    exact ⟨⟨oldPast, by linarith [ordered.1, heights.1],
      by linarith [ordered.2.1, ordered.2.2, heights.2]⟩, insideWidth⟩

#print axioms prepareRetainedFamilyRooms_with_readback

end Hilbert16.CleanRoom.JointGrowth
