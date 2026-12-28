import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedGoodSuccessor
import Hilbert16.CleanRoom.Calculus.AngularSelectedWindowAngles
import Hilbert16.CleanRoom.Calculus.GoodContourPhaseTransfer
import Hilbert16.CleanRoom.Calculus.PositiveWithinFamily
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReply
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.GoodPhase
/-! # Phase at the prescribed good contours

After a fixed backstep, the loaded horizontal phase estimate applies at
the good contours. Restricting the windows preserves the determinations,
the selected contours and their collars. A rate and gap threshold is
paid by a cofinal tail before the cut.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147,278–290.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.Separation
open scoped Topology
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open private logarithm_of_same_determination from Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)}

set_option maxHeartbeats 3200000 in
/-- Read the phase of a later family at its prescribed good contours, on
a tail cut by one fixed backstep. Only the held collars are read from the
old family. -/
theorem laterWindowAtSelectedContours_of_phaseRead
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketFlagEvaluation C (A.test i)}
    {B : ControlledPacketTests F b W ℕ} {seed : ∀ i, PacketFlagEvaluation C (B.test i)}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} {joins : Finset (Fin m)} {delay power : ℝ}
    (L : LaterTests joins A E B seed delay) (tracked : WindowTrackedPath V near B O box)
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B W.taylorOrder))
    (rates : CommonFar B B.threshold) (forward : B.UniformClockFreeThresholds)
    (path : ∀ i, (B.test i).path = (A.test i).path) (powers : ∀ i, (B.test i).geometry.sidePower = power)
    (collars : ∀ i sign j, j ∈ joins → ((B.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar)
    (phase : ∃ c U : ℝ, ∃ far : RateThreshold m, CommonFar B far ∧
      ∀ i sign (j : Fin m) z, z ∈ ((B.test i).geometry.room sign j).belowSide →
        (B.test i).workingAnchor < z.re → U ≤ z.re → far.Ready (B.test i).path z.re →
        |fderiv ℝ (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
          Real.exp (c * (B.test i).path.referenceLog j z.re)) :
    ∃ (N : ℕ) (D : ControlledPacketTests F b W ℕ) (flags : ∀ i, PacketFlagEvaluation C (D.test i)),
      LaterWindowAtSelectedContours V near (O.reindex fun q => q + N) box joins
        (A.reindex fun q => q + N) (fun i => E (i + N)) (delay + W.backstep) power D flags ∧
        (∀ i sign j, ((D.test i).geometry.room sign j).domain ⊆ ((B.test (i + N)).geometry.room sign j).domain) ∧
        ∀ i, (D.test i).geometry.epsilon = (B.test (i + N)).geometry.epsilon ∧
          (D.test i).geometry.sideWeight = (B.test (i + N)).geometry.sideWeight := by
  obtain ⟨c, U, far, clockFree, read⟩ := phase
  obtain ⟨N, ready⟩ := forward far clockFree.clockFree clockFree.expressions W.backstep (by linarith)
  let idx (i : ℕ) := i + N
  let B₀ := B.reindex idx
  let start (i : ℕ) := (B₀.test i).workingAnchor + W.backstep
  let H : RateThreshold m := ⟨[]⟩
  have taylor₀ : Nonempty (OrdinaryTaylorControl B₀ W.taylorOrder) := taylor.map (fun controls => taylorControlReindex controls idx)
  obtain ⟨D, flags, trackedD, angularD, taylorD, threshold, _, facts⟩ :=
    (tracked.reindex idx).exists_restarted (inAngularRooms_reindex angular idx) taylor₀ (fun i => seed (idx i))
      start (fun i => le_add_of_nonneg_right W.backstep_positive.le) H (fun _ _ used => (List.not_mem_nil used).elim)
  have startD (i : ℕ) : (D.test i).geometry.commonStart = (B₀.test i).workingAnchor := by
    rw [(facts i).2.start]
    dsimp only [start]
    ring
  have startLe (i : ℕ) : (B₀.test i).geometry.commonStart ≤ (D.test i).geometry.commonStart := by
    rw [startD i, (B₀.test i).geometry_backstep]
    linarith [W.backstep_positive]
  have samePath (i : ℕ) : SamePacketPath (B₀.test i) (D.test i) := by
    unfold SamePacketPath
    rw [(facts i).2.path, (facts i).2.ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have keep : LaterTests joins (A.reindex idx) (fun i => E (idx i)) D flags (delay + W.backstep) := by
    refine ⟨fun i => concatenatePath (L.path (idx i)) (samePath i),
      fun i => (L.starts (idx i)).trans (startLe i), fun i => ?_,
      fun i => (facts i).1.trans (L.lifts (idx i)),
      fun i j here => (congrFun (facts i).2.epsilon j).trans (L.angles (idx i) j here), fun i sign j here u late => ?_⟩
    · rw [(facts i).2.anchor]
      change (B.test (idx i)).workingAnchor + W.backstep ≤ (A.test (idx i)).workingAnchor + (delay + W.backstep)
      linarith only [L.anchors (idx i)]
    · rw [congrFun ((facts i).2.rooms sign j).2.1 u]
      exact L.contours (idx i) sign j here u ((startLe i).trans_lt late)
  have good : UniformGoodContourPhase D := by
    refine ⟨c, U, fun i sign j u past late => ?_⟩
    let room := (D.test i).geometry.room sign j
    let z := atHeight sign u (room.good u)
    have here : z ∈ room.domain := good_height_mem_band room past
    have after : (B₀.test i).workingAnchor < u := by
      rw [← startD i, ← (D.test i).geometry.common_start sign j]
      exact past
    have written : z = atHeight sign u (((B₀.test i).geometry.room sign j).good u) :=
      congrArg (atHeight sign u) (congrFun ((facts i).2.rooms sign j).2.1 u)
    have below : z ∈ ((B₀.test i).geometry.room sign j).belowSide := by
      rw [written]
      apply good_height_mem_belowSide
      rw [(B₀.test i).geometry.common_start sign j]
      exact (startLe i).trans_lt (by rwa [startD i])
    have log : (fun w => (((D.test i).geometry.determination sign j).logarithm j w).im) =ᶠ[𝓝 z]
        (fun w => (((B₀.test i).geometry.determination sign j).logarithm j w).im) := by
      filter_upwards [room.isOpen_domain.mem_nhds here] with w _
      exact congrArg Complex.im (logarithm_of_same_determination (facts i).2.path ((facts i).2.determination) sign j w)
    change |fderiv ℝ _ z 1| ≤ _
    rw [log.fderiv_eq (𝕜 := ℝ), (facts i).2.path]
    have re : z.re = u := by simp [z]
    have anchorPast : (B.test (idx i)).workingAnchor < u := after
    have estimate := read (idx i) sign j z below (re.symm ▸ anchorPast) (re.symm ▸ late.le)
      (ready (idx i) (Nat.le_add_left _ _) z.re (by rw [re]; linarith [W.backstep_positive]))
    change |fderiv ℝ (fun w => (((B.test (idx i)).geometry.determination sign j).logarithm j w).im) z 1| ≤
      Real.exp (c * (B.test (idx i)).path.referenceLog j u)
    exact re ▸ estimate
  have common : CommonFar D D.threshold := by
    intro e used
    rw [threshold] at used
    exact rates e (by simpa [H, B₀, ControlledPacketTests.reindex] using used)
  refine ⟨N, D, flags, ⟨keep, trackedD, angularD, taylorD, common, good,
    fun i => (facts i).2.path.trans (path (idx i)), fun i => (facts i).2.sidePower.trans (powers (idx i)), ?_⟩,
    fun i sign j z hz => by
      have into := (facts i).2.domains sign j
      rw [into] at hz
      exact hz.1,
    fun i => ⟨(facts i).2.epsilon, (facts i).2.sideWeight⟩⟩
  intro i sign j selected z here
  have inside := (facts i).2.collars sign j
  rw [inside] at here
  exact collars (idx i) sign j selected here.1

#print axioms laterWindowAtSelectedContours_of_phaseRead

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
