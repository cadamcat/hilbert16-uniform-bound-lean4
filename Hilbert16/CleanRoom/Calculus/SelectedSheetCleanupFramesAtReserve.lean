import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedCleanupCommonReserve
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupBatch
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupRequests
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common earlier service of selected cleanup classes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Set Metric JointGrowth
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  {order₀ : ℕ} {power : ℝ} {depth : RayDepth C}

private theorem select_sheetCleanupFrames_atOrder {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (ask : κ → ℕ → ℝ → (angles : Fin m → ℝ) → (∀ j, 0 < angles j) → PacketRequest m n k b)
    (order : ℕ) (lead : κ → ℝ) (lawStep : ℝ) (lawStep0 : 0 ≤ lawStep) (lawBound : ∀ i, lead i ≤ lawStep)
    (key : κ → PacketRequest m n k b) (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (paddingOf : (κ → PacketRequest m n k b) → ℝ) (padding0 : ∀ Q, 0 ≤ paddingOf Q)
    (select : ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
      (∀ j, 4 * angles j ≤ cap j) →
      ∃ Q : κ → PacketRequest m n k b, ∀ i,
        let W := ((D i).plan (Q i)).working
        (key i).SameBeforeCeiling W ∧ (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
          backstep ≤ W.backstep ∧ (D i).familyReserve (Q i) ≤ paddingOf Q ∧
          RepliesAfterUsing .bounded (D i) (supply i) mark (Q i)
            (ask i order backstep angles positive) (sourceCleanupCut (K i) (ask i order backstep angles positive))
            (lead i))
    (frame : ∀ (key : PacketRequest m n k b),
      ∃ (frameKey : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
        key.SameBeforeCeiling frameKey ∧ IsOpen near ∧ complexify b ∈ near ∧
          WindowServesRoomsWith C mark order₀ power near depth jets frameKey) :
      ∃ (jets : κ → ℕ) (near : κ → Set (ComplexSpace n)) (room : κ → OrdinaryRoom n b) (cap' : Fin m → ℝ)
        (frameLead : κ → ℝ) (step span reserve : ℝ),
        (∀ i, IsOpen (near i) ∧ complexify b ∈ near i) ∧ (∀ j, 0 < cap' j) ∧
        0 ≤ step ∧ step < span ∧ span + step + 3 ≤ reserve ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
          (∀ j, 4 * angles j ≤ cap' j) →
          ∃ (Q : κ → PacketRequest m n k b) (side : κ → ℝ) (sideFloor : ℝ), ∀ i,
              let request := ask i order (backstep + reserve) angles positive
              let W := ((D i).plan (Q i)).working
              (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
                backstep + reserve + paddingOf Q ≤ (W.familyAdmission (paddingOf Q) (padding0 Q)).backstep ∧
                W.ordinary = room i ∧ (D i).familyReserve (Q i) ≤ paddingOf Q ∧
                side i ≤ sideFloor ∧ WindowServesRoomsAt C mark order₀ power (near i) depth (jets i)
                  (W.familyAdmission (paddingOf Q) (padding0 Q)) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  classical
  choose frameKey near jets sameKey opened germ serves using fun i => frame (key i)
  choose frameLead frameLead0 serve using serves
  let normal (j : Fin m) := (∑ i, 1 / (frameKey i).maximumJoinEpsilon j) + 1
  have invNonneg (j : Fin m) (i : κ) (_ : i ∈ Finset.univ) : 0 ≤ 1 / (frameKey i).maximumJoinEpsilon j :=
    (one_div_pos.mpr ((frameKey i).maximumJoinEpsilon_positive j)).le
  have normal0 (j : Fin m) : 0 < normal j :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (invNonneg j)) one_pos
  let frameCap (j : Fin m) := 1 / normal j
  have frameCap0 (j : Fin m) : 0 < frameCap j := one_div_pos.mpr (normal0 j)
  have frameFits (i : κ) (j : Fin m) : frameCap j ≤ (frameKey i).maximumJoinEpsilon j := by
    have le : 1 / (frameKey i).maximumJoinEpsilon j ≤ normal j :=
      (Finset.single_le_sum (invNonneg j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    simpa only [frameCap, one_div_one_div] using
      one_div_le_one_div_of_le (one_div_pos.mpr ((frameKey i).maximumJoinEpsilon_positive j)) le
  let cap' (j : Fin m) := min (cap j) (frameCap j)
  let frameStep := ∑ i, frameLead i
  have frameStep0 : 0 ≤ frameStep := Finset.sum_nonneg fun i _ => frameLead0 i
  let step := lawStep + frameStep
  let span := step + 1
  let reserve := span + step + 3
  have largest (i : κ) : frameLead i ≤ frameStep :=
    Finset.single_le_sum (f := frameLead) (fun j _ => frameLead0 j) (Finset.mem_univ i)
  refine ⟨jets, near, fun i => (key i).ordinary, cap', frameLead, step, span, reserve,
    fun i => ⟨opened i, germ i⟩, fun j => lt_min (cap0 j) (frameCap0 j),
    add_nonneg lawStep0 frameStep0,
    lt_add_one _, le_rfl, fun i => ⟨(lawBound i).trans (le_add_of_nonneg_right frameStep0),
      (largest i).trans (le_add_of_nonneg_left lawStep0)⟩, ?_⟩
  intro backstep angles positive anglesLe
  obtain ⟨Q, paid⟩ := select (backstep + reserve) positive (fun j => (anglesLe j).trans (min_le_left _ _))
  have angleFrame (i : κ) (j : Fin m) : ((D i).plan (Q i)).working.maximumJoinEpsilon j ≤
      (frameKey i).maximumJoinEpsilon j := by
    rw [(paid i).2.1 j]
    exact ((anglesLe j).trans (min_le_right _ _)).trans (frameFits i j)
  obtain ⟨side, sideFloor, served⟩ :=
    exists_cleanupFrames_at_padding D Q frameKey near jets frameLead serve
      (fun i => (sameKey i).symm.trans (paid i).1) angleFrame (paddingOf Q) (padding0 Q)
  refine ⟨Q, side, sideFloor, fun i => ?_⟩
  obtain ⟨same, anglesEq, back, ownReserve, reply⟩ := paid i
  obtain ⟨sideLe, atSide⟩ := served i
  refine ⟨anglesEq, ?_, same.ordinary, ownReserve, sideLe, atSide, reply⟩
  change backstep + reserve + paddingOf Q ≤ ((D i).plan (Q i)).working.backstep + paddingOf Q
  exact add_le_add back le_rfl

/-- Choose the cleanup frame domains and ordinary boxes at the working
order. The numerically selected plans use those same ordinary boxes,
and the earlier admission serves the frame domains.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem select_sheetCleanupFrames_atCommonReserve_withDomains {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (ask : κ → ℕ → ℝ → (angles : Fin m → ℝ) → (∀ j, 0 < angles j) → PacketRequest m n k b)
    (native : ∃ (needed : ℕ) (lead : κ → ℝ) (step : ℝ), 0 ≤ step ∧
      (∀ i, 0 ≤ lead i ∧ lead i ≤ step) ∧
      ∀ order : ℕ, needed ≤ order →
        ∃ (key : κ → PacketRequest m n k b) (cap : Fin m → ℝ) (radius : ℝ),
          (∀ i, IsOpen (key i).ordinary.larger ∧ ball (complexify b) radius ⊆ (key i).ordinary.larger) ∧
          0 < radius ∧ (∀ j, 0 < cap j) ∧
          ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
            (∀ j, 4 * angles j ≤ cap j) →
            ∃ Q : κ → PacketRequest m n k b, ∀ i,
              let W := ((D i).plan (Q i)).working
              (key i).SameBeforeCeiling W ∧ (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
                backstep ≤ W.backstep ∧ RepliesAfterUsing .bounded (D i) (supply i) mark (Q i)
                  (ask i order backstep angles positive) (sourceCleanupCut (K i) (ask i order backstep angles positive))
                  (lead i))
    (frame : ∀ (key : PacketRequest m n k b),
      ∃ (frameKey : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
        key.SameBeforeCeiling frameKey ∧ IsOpen near ∧ complexify b ∈ near ∧
          WindowServesRoomsWith C mark order₀ power near depth jets frameKey) :
    ∃ needed : ℕ, ∀ order : ℕ, needed ≤ order →
      ∃ (jets : κ → ℕ) (near : κ → Set (ComplexSpace n)) (room : κ → OrdinaryRoom n b) (cap : Fin m → ℝ)
        (lead frameLead : κ → ℝ) (step span reserve : ℝ),
        (∀ i, IsOpen (near i) ∧ complexify b ∈ near i) ∧ (∀ j, 0 < cap j) ∧
        0 ≤ step ∧ step < span ∧ span + step + 3 ≤ reserve ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
          (∀ j, 4 * angles j ≤ cap j) →
          ∃ (Q : κ → PacketRequest m n k b) (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : κ → ℝ) (sideFloor : ℝ), ∀ i,
              let request := ask i order (backstep + reserve) angles positive
              let W := ((D i).plan (Q i)).working
              (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
                backstep + reserve + padding ≤ (W.familyAdmission padding padding0).backstep ∧
                W.ordinary = room i ∧ (D i).familyReserve (Q i) ≤ padding ∧
                side i ≤ sideFloor ∧ WindowServesRoomsAt C mark order₀ power (near i) depth (jets i)
                  (W.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  classical
  obtain ⟨need, lead, lawStep, lawStep0, lawBound, nativeOrder⟩ := native
  refine ⟨need, fun order enough => ?_⟩
  obtain ⟨key, cap, _, _, _, cap0, select⟩ := nativeOrder order enough
  let paddingOf (Q : κ → PacketRequest m n k b) := ∑ i, (D i).familyReserve (Q i)
  have padding0 (Q) : 0 ≤ paddingOf Q :=
    Finset.sum_nonneg fun i _ => (D i).familyReserve_nonnegative (Q i)
  have covers (Q) (i : κ) : (D i).familyReserve (Q i) ≤ paddingOf Q :=
    Finset.single_le_sum (fun j _ => (D j).familyReserve_nonnegative (Q j)) (Finset.mem_univ i)
  obtain ⟨jets, near, room, cap', frameLead, step, span, reserve, domains, cap'0, step0, spanLe, reserveLe, time, serve⟩ :=
    select_sheetCleanupFrames_atOrder K D supply ask order lead lawStep lawStep0
      (fun i => (lawBound i).2) key cap cap0 paddingOf padding0 (by
        intro backstep angles positive below
        obtain ⟨Q, paid⟩ := select backstep positive below
        refine ⟨Q, fun i => ?_⟩
        obtain ⟨same, held, clock, reply⟩ := paid i
        exact ⟨same, held, clock, covers Q i, reply⟩) frame
  refine ⟨jets, near, room, cap', lead, frameLead, step, span, reserve, domains, cap'0, step0, spanLe, reserveLe, time, ?_⟩
  intro backstep angles positive below
  obtain ⟨Q, side, sideFloor, paid⟩ := serve backstep positive below
  exact ⟨Q, paddingOf Q, padding0 Q, side, sideFloor, paid⟩

/-- Serve the selected cleanup frames at the padding announced by the
finite order class. The same padding covers all selected datum reserves.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem select_sheetCleanupFrames_inReservedClasses {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInReservedClasses (D i) (supply i) mark)
    (cuts : κ → List (TransitionRequest m)) (words : ℕ)
    (frame : ∀ (key : PacketRequest m n k b),
      ∃ (frameKey : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
        key.SameBeforeCeiling frameKey ∧ IsOpen near ∧ complexify b ∈ near ∧
          WindowServesRoomsWith C mark order₀ power near depth jets frameKey) :
    let ask i order backstep (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j) :=
      sheetCleanupRequest (k := k) b (cuts i) words order backstep
        (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
    ∃ needed : ℕ, ∀ order : ℕ, needed ≤ order →
      ∃ (jets : κ → ℕ) (near : κ → Set (ComplexSpace n)) (room : κ → OrdinaryRoom n b) (cap : Fin m → ℝ)
        (lead frameLead : κ → ℝ) (step span reserve padding : ℝ) (padding0 : 0 ≤ padding),
        (∀ i, IsOpen (near i) ∧ complexify b ∈ near i) ∧ (∀ j, 0 < cap j) ∧
        0 ≤ step ∧ step < span ∧ span + step + 3 ≤ reserve ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
          (∀ j, 4 * angles j ≤ cap j) →
          ∃ (Q : κ → PacketRequest m n k b) (side : κ → ℝ) (sideFloor : ℝ), ∀ i,
            let request := ask i order (backstep + reserve) angles positive
            let W := ((D i).plan (Q i)).working
            (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
              backstep + reserve + padding ≤ (W.familyAdmission padding padding0).backstep ∧
              W.ordinary = room i ∧ (D i).familyReserve (Q i) ≤ padding ∧
              side i ≤ sideFloor ∧ WindowServesRoomsAt C mark order₀ power (near i) depth (jets i)
                (W.familyAdmission padding padding0) (side i) (frameLead i) ∧
              RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                (sourceCleanupCut (K i) request) (lead i) := by
  let ask i order backstep (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j) :=
    sheetCleanupRequest (k := k) b (cuts i) words order backstep
      (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
  obtain ⟨need, lead, lawStep, lawStep0, lawBound, nativeOrder⟩ :=
    select_sheetCleanupBatch_withReserve K D supply native cuts words
  refine ⟨need, fun order enough => ?_⟩
  obtain ⟨key, _, cap, _, padding, _, _, cap0, padding0, select⟩ := nativeOrder order enough
  obtain ⟨jets, near, room, cap', frameLead, step, span, reserve, domains, cap'0, step0, spanLe, reserveLe, time, serve⟩ :=
    select_sheetCleanupFrames_atOrder K D supply ask order lead lawStep lawStep0
      (fun i => (lawBound i).2) key cap cap0 (fun _ => padding) (fun _ => padding0) (by
        intro backstep angles positive below
        obtain ⟨Q, paid⟩ := select backstep positive below
        refine ⟨Q, fun i => ?_⟩
        obtain ⟨_, same, _, _, held, clock, ownReserve, reply⟩ := paid i
        exact ⟨same, held, clock, ownReserve, reply⟩) frame
  exact ⟨jets, near, room, cap', lead, frameLead, step, span, reserve, padding, padding0,
    domains, cap'0, step0, spanLe, reserveLe, time, serve⟩

/-- The selected cleanup frames and working boxes contain a common ball
at each working order.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem select_sheetCleanupFrames_atCommonReserve {κ : Type} [Fintype κ]
    (K : κ → PacketCore Tag F n b) (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (ask : κ → ℕ → ℝ → (angles : Fin m → ℝ) → (∀ j, 0 < angles j) → PacketRequest m n k b)
    (native : ∃ (needed : ℕ) (lead : κ → ℝ) (step : ℝ), 0 ≤ step ∧
      (∀ i, 0 ≤ lead i ∧ lead i ≤ step) ∧
      ∀ order : ℕ, needed ≤ order →
        ∃ (key : κ → PacketRequest m n k b) (cap : Fin m → ℝ) (radius : ℝ),
          (∀ i, IsOpen (key i).ordinary.larger ∧ ball (complexify b) radius ⊆ (key i).ordinary.larger) ∧
          0 < radius ∧ (∀ j, 0 < cap j) ∧
          ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
            (∀ j, 4 * angles j ≤ cap j) →
            ∃ Q : κ → PacketRequest m n k b, ∀ i,
              let W := ((D i).plan (Q i)).working
              (key i).SameBeforeCeiling W ∧ (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
                backstep ≤ W.backstep ∧ RepliesAfterUsing .bounded (D i) (supply i) mark (Q i)
                  (ask i order backstep angles positive) (sourceCleanupCut (K i) (ask i order backstep angles positive))
                  (lead i))
    (frame : ∀ (key : PacketRequest m n k b),
      ∃ (frameKey : PacketRequest m n k b) (near : Set (ComplexSpace n)) (jets : ℕ),
        key.SameBeforeCeiling frameKey ∧ IsOpen near ∧ complexify b ∈ near ∧
          WindowServesRoomsWith C mark order₀ power near depth jets frameKey) :
    ∃ needed : ℕ, ∀ order : ℕ, needed ≤ order →
      ∃ (jets : κ → ℕ) (near : κ → Set (ComplexSpace n)) (radius : ℝ) (cap : Fin m → ℝ)
        (lead frameLead : κ → ℝ) (step span reserve : ℝ),
        (∀ i, ball (complexify b) radius ⊆ near i) ∧ 0 < radius ∧ (∀ j, 0 < cap j) ∧
        0 ≤ step ∧ step < span ∧ span + step + 3 ≤ reserve ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ backstep : ℝ, ∀ {angles : Fin m → ℝ} (positive : ∀ j, 0 < angles j),
          (∀ j, 4 * angles j ≤ cap j) →
          ∃ (Q : κ → PacketRequest m n k b) (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : κ → ℝ) (sideFloor : ℝ), ∀ i,
              let request := ask i order (backstep + reserve) angles positive
              let W := ((D i).plan (Q i)).working
              (∀ j, W.maximumJoinEpsilon j = 4 * angles j) ∧
                backstep + reserve + padding ≤ (W.familyAdmission padding padding0).backstep ∧
                ball (complexify b) radius ⊆ W.ordinary.larger ∧ (D i).familyReserve (Q i) ≤ padding ∧
                side i ≤ sideFloor ∧ WindowServesRoomsAt C mark order₀ power (near i) depth (jets i)
                  (W.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) mark (Q i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  obtain ⟨needed, schedule⟩ := select_sheetCleanupFrames_atCommonReserve_withDomains K D supply ask native frame
  refine ⟨needed, fun order enough => ?_⟩
  obtain ⟨jets, near, room, cap, lead, frameLead, step, span, reserve, domains, cap0,
    step0, spanLe, reserveLe, time, select⟩ := schedule order enough
  let ambient := ⋂ i, near i ∩ (room i).larger
  have opened : IsOpen ambient := isOpen_iInter_of_finite fun i => (domains i).1.inter (room i).larger_open
  have germ : complexify b ∈ ambient := mem_iInter.mpr fun i =>
    ⟨(domains i).2, (room i).closure_inside (subset_closure (room i).contains_germ)⟩
  obtain ⟨radius, radius0, fits⟩ := Metric.isOpen_iff.mp opened _ germ
  have inside {x} (hx : x ∈ ball (complexify b) radius) (i : κ) : x ∈ near i ∩ (room i).larger :=
    mem_iInter.mp (fits hx) i
  refine ⟨jets, near, radius, cap, lead, frameLead, step, span, reserve,
    fun i _ hx => (inside hx i).1, radius0, cap0, step0, spanLe, reserveLe, time, ?_⟩
  intro backstep angles positive anglesLe
  obtain ⟨Q, padding, padding0, side, sideFloor, paid⟩ := select backstep positive anglesLe
  refine ⟨Q, padding, padding0, side, sideFloor, fun i => ?_⟩
  obtain ⟨joins, back, same, ownReserve, sideLe, serve, reply⟩ := paid i
  refine ⟨joins, back, ?_, ownReserve, sideLe, serve, reply⟩
  rw [same]
  exact fun _ hx => (inside hx i).2

#print axioms select_sheetCleanupFrames_atCommonReserve_withDomains
#print axioms select_sheetCleanupFrames_inReservedClasses
#print axioms select_sheetCleanupFrames_atCommonReserve

end Hilbert16.CleanRoom
