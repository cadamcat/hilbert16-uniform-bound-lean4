import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringPreparedTargets
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedSheetServingReserve
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared target family and its ordinary reply

The original target of the Taylor interpolation is also the complex
input of the selected served trial. The trial starts in the reading
interval and its numerical readiness is supplied by the earlier
interval of the same reference test.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,795–855,889–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {near near' box : Set (ComplexSpace n)} {order jets : ℕ}
  {n₀ : ℕ} {b₀ : Space n₀} {R : PacketRequest m n₀ k b₀} {ι κ : Type}
  {A : ControlledPacketTests F b₀ R ι}
  {W : PacketRequest m n k b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {power side inner lead step reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {J : ℕ} {M E : ℝ} {N : Set (Space n)}
  {T : TargetData C order J M E N A κ} {P : PreparedReferenceData A reserve nonnegative}

/-- Read every ready prepared target on one ordinary served family at its reserved earlier cut
over the original reference members. -/
theorem ReferenceTrials.PreparedWindowTrialData.exists_reserved_targets {depth : RayDepth C} {oldReserve sideFloor : ℝ} (old0 : 0 ≤ oldReserve)
    (fitBack : W.Refines ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)))
    (trials : ReferenceTrials.PreparedWindowTrialData T P box (fun a => (T.point a).re - (step + oldReserve + 1)))
    (service : WindowServesRoomsAt C mark order power near depth jets ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep ≤ W.backstep)
    (angular : P.reference.InAngularRooms) (shape : LeftSlack.BlockShape F) (less : inner < power)
    (sidePowers : ∀ i, (P.reference.test i).geometry.sidePower ≤ inner)
    (compact : IsCompact box) (inside : box ⊆ near') (fit : box ⊆ near) (oldRoom : box ⊆ W.ordinary.larger)
    (step0 : 0 ≤ step) (stepLead : lead ≤ step) (enough : step + oldReserve + 4 ≤ reserve)
    (paths : ∀ i, (A.test i).path = (P.reference.test i).path)
    (edge : ∀ i sign p t,
      ((A.test i).geometry.room sign p).good t - ((A.test i).geometry.room sign p).collarWidth t =
      ((P.reference.test i).geometry.room sign p).good t - ((P.reference.test i).geometry.room sign p).collarWidth t) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (ν : Type) (pick : ν → κ) (Y : WindowFrameTrials C near' order (A.reindex (T.member ∘ pick)))
        (S : WindowFrameServing C mark power W Y)
        (Z : WindowFrameTrials C near' order (P.reference.reindex (T.member ∘ pick)))
        (long : WindowFrameServing C mark power
          ((W.raiseSideWeight sideFloor).withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Z),
        FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ a, Z.sign a = Y.sign a ∧ Z.band a = Y.band a ∧ Z.point a = Y.point a ∧ Z.input a = Y.input a) ∧
        Z.box = Y.box ∧
        (∀ a, (long.actual.test a).geometry.commonStart = (S.actual.test a).geometry.commonStart - oldReserve) ∧
        Y.box = box ∧
        (∀ a, Y.input a = Fin.append (T.target (pick a))
          (fun l => Complex.exp ((A.test (T.member (pick a))).path.freeLog (T.point (pick a)) l))) ∧
        (∀ a, Y.sign a = T.sign (pick a) ∧ Y.band a = T.band (pick a) ∧ Y.point a = T.point (pick a)) ∧
        (∀ a, Y.tests.reference a (T.point (pick a)).re = T.curve (pick a) (T.point (pick a)).re) ∧
        ∀ a, gate.Ready (A.test (T.member a)).path (T.point a).re → a ∈ Set.range pick := by
  let X := trials.toFrame compact inside
  have explicit (a : κ) : ExplicitPath ((P.reference.reindex T.member).test a).path
      (((P.reference.reindex T.member).test a).workingAnchor - (R.backstep + reserve)) :=
    P.explicitAtCut (T.member a)
  have ahead (a : κ) : ((P.reference.reindex T.member).test a).geometry.commonStart + (step + oldReserve + 1) + 3 < (X.point a).re := by
    change (P.reference.test (T.member a)).geometry.commonStart + (step + oldReserve + 1) + 3 < (T.point a).re
    rw [P.cut]
    have past := (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
    linarith
  obtain ⟨gate, common, ν, pick, Y, S, Z, long, floor, cut, same, longBox, starts, sameBox, input, place, reference, _, cover⟩ :=
    WindowServesRoomsAt.reading_frames_reserved (A := A.reindex T.member) (B := P.reference.reindex T.member)
      old0 fitBack service weight joins jet taylor backstep
      (angular.elim fun p h => ⟨p, h.1, fun a => h.2 (T.member a)⟩) explicit shape less
      (fun a => sidePowers (T.member a)) X fit oldRoom step0 stepLead (fun _ => rfl) ahead
      (fun a => paths (T.member a)) T.usable (fun a p => edge (T.member a) (T.sign a) p (T.point a).re)
  refine ⟨gate, common, ν, pick, Y, S, Z, long, floor, cut, same, longBox, starts, sameBox, ?_, place, ?_, cover⟩
  · intro a
    refine (input a).trans ?_
    change Fin.append (trials.strips.value (pick a) (T.point (pick a)))
      (fun l => Complex.exp ((P.reference.test (T.member (pick a))).path.freeLog (T.point (pick a)) l)) = _
    exact (trials.input (pick a)).2
  · intro a
    change Y.tests.reference a (T.point (pick a)).re = T.curve (pick a) (T.point (pick a)).re
    rw [reference a]
    funext l
    have read := trials.jets (pick a) 0 (Nat.zero_le _) l
    simp only [realJet, Function.iterate_zero, id_eq] at read
    exact Complex.ofReal_injective read

#print axioms ReferenceTrials.PreparedWindowTrialData.exists_reserved_targets

end Hilbert16.CleanRoom
