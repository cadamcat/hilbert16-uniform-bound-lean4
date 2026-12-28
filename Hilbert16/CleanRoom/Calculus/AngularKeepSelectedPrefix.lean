import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularHeldPrefixContours
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawSameContours
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
/-! # Retaining an initial segment on a later family

On a tail, the geometry errors are small all the way from the later
working start. Equality of the retained angles then gives equality of
that initial segment of the good contours.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112,142–147.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- On a cofinal tail retain the good contours at precisely the old
selected initial segment, even if the angles elsewhere change. This
statement uses the literal later tests and needs no re-cut of them. -/
theorem LaterTests.keeps_prefix_on_tail {joins : Finset (Fin m)} {delay : ℝ}
    {old : ControlledPacketTests F b R ℕ} {mark : ∀ i, PacketFlagEvaluation Out (old.test i)}
    {A : ControlledPacketTests F b W ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (L : LaterTests ∅ old mark A seed delay) (same : SameFrame C Out)
    (far : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop)
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ joins → i ∈ joins)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j) :
    ∃ N : ℕ, LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N))
      (A.reindex fun q => q + N) (fun i => seed (i + N)) delay := by
  obtain ⟨floorOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)))
  obtain ⟨floorNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)))
  obtain ⟨N, anchors⟩ := eventually_atTop.mp
    (far.eventually (eventually_ge_atTop (max floorOld floorNew + R.backstep)))
  let tail := L.reindexTail N
  refine ⟨N, ⟨tail.path, tail.starts, tail.anchors, tail.lifts, fun i => held (i + N), ?_⟩⟩
  intro i sign j selected u late
  let q := i + N
  let T := old.test q
  let U := A.test q
  change U.geometry.commonStart < u at late
  have earlier : T.geometry.commonStart < u := (L.starts q).trans_lt late
  have ready : max floorOld floorNew ≤ u := by
    have bound : max floorOld floorNew + R.backstep ≤ T.workingAnchor := anchors q (Nat.le_add_left _ _)
    linarith [T.geometry_backstep]
  have oldError : T.geometry.error.value u < 1 / 20 :=
    (old.geometry_error_bound q u (T.geometry_backstep ▸ earlier.le)).trans_lt
      (smallOld u ((le_max_left _ _).trans ready))
  have newError : U.geometry.error.value u < 1 / 20 :=
    (A.geometry_error_bound q u (U.geometry_backstep ▸ late.le)).trans_lt
      (smallNew u ((le_max_right _ _).trans ready))
  have phases : SamePhasesAt T.geometry U.geometry sign u := {
    old_start := earlier
    new_start := late
    old_error := oldError.trans (by norm_num)
    new_error := newError.trans (by norm_num)
    rate := fun l => congrFun (congrFun (L.rate q) l) u
    phase := fun l z oldDomain newDomain => by
      unfold Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods.ecPhase
      rw [L.logarithm same q sign l l newDomain oldDomain] }
  exact phases.good_eq_of_kept_prefix j (fun l hj => held q l (closedBefore l j hj selected))

#print axioms LaterTests.keeps_prefix_on_tail

end Hilbert16.CleanRoom.JointGrowth
