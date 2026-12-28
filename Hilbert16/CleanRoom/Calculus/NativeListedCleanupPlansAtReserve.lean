import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupBatch
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupFramesAtReserve
import Hilbert16.CleanRoom.Calculus.SelectedSheetCleanupRequests
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The finite plan for the cleaned listed operands

The selected scalar, when needed, and every equation contribute
one canonical cleanup. Their ordinary rooms are fixed before the working backstep. Once the
plans are selected, their datum reserves determine the additional
physical allowance for the primary and cleanup trials.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:34–77,223–241,494–537,839–855,1005–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {old : Fin v → FrameAtom Ko} {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)
  (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (d : ℕ)
  {order : ℕ} {power : ℝ} {depth : RayDepth V.chart}

/-- At each working order, keep the full frame domains and working boxes
of the selected cleanup plans. Their datum reserves determine the
common earlier admission. -/
theorem exists_nativeCleanupPlans_atCommonReserve_withDomains
    (K : CleanupMember q clean → PacketCore Tag F (n + q) (Fin.append b u))
    (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInClasses (D i) (supply i) V.mark)
    (frame : NativeWindowFrameClasses V.toWideChart V.mark order power depth) :
    ∃ needed : ℕ, ∀ wanted : ℕ, needed ≤ wanted →
      ∃ (jets : CleanupMember q clean → ℕ) (near : CleanupMember q clean → Set (ComplexSpace (n + q)))
        (room : CleanupMember q clean → OrdinaryRoom (n + q) (Fin.append b u)) (cap : Fin m → ℝ) (lead frameLead : CleanupMember q clean → ℝ) (step span cutoff : ℝ),
        (∀ i, IsOpen (near i) ∧ Blueprint.complexify (Fin.append b u) ∈ near i) ∧ (∀ j, 0 < cap j) ∧ 0 ≤ step ∧ step < span ∧ span + step + 3 ≤ cutoff ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ (W : PacketRequest m (n + q) k (Fin.append b u)) (reserve : ℝ), cutoff ≤ reserve →
          (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
          ∃ (plan : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
            (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : CleanupMember q clean → ℝ) (sideFloor : ℝ),
            ∀ i,
              let request := sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted
                (W.backstep + (reserve - cutoff) + cutoff)
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (W.maximumJoinEpsilon_positive j))
              let O := ((D i).plan (plan i)).working
              (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
                W.backstep + (reserve - cutoff) + cutoff + padding ≤ (O.familyAdmission padding padding0).backstep ∧
                (D i).familyReserve (plan i) ≤ padding ∧
                O.ordinary = room i ∧
                side i ≤ sideFloor ∧
                WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i)
                  (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  let ask (i : CleanupMember q clean) (wanted : ℕ) (backstep : ℝ)
      (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j) :=
    sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted backstep
      (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (positive j))
  obtain ⟨needed, lead, lawStep, step0, time, orderAt⟩ :=
    select_sheetCleanupBatch K D supply native (fun i => i.cuts need e equations) d
  obtain ⟨needed', schedule⟩ := select_sheetCleanupFrames_atCommonReserve_withDomains K D supply ask
    ⟨needed, lead, lawStep, step0, time, fun wanted enough => by
      obtain ⟨key, _, cap, radius, room, radius0, cap0, select⟩ := orderAt wanted enough
      refine ⟨key, cap, radius, room, radius0, cap0, fun backstep angles positive anglesLe => ?_⟩
      obtain ⟨plan, paid⟩ := select backstep positive anglesLe
      exact ⟨plan, fun i => by
        obtain ⟨_, same, _, _, joins, back, reply⟩ := paid i
        exact ⟨same, joins, back, reply⟩⟩⟩ frame
  refine ⟨needed', fun wanted enough => ?_⟩
  obtain ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, domains,
    positive, step0, spanLe, cutoffLe, time, select⟩ := schedule wanted enough
  refine ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, domains,
    positive, step0, spanLe, cutoffLe, time, ?_⟩
  intro W reserve _ below
  obtain ⟨plan, padding, padding0, side, sideFloor, paid⟩ :=
    select (W.backstep + (reserve - cutoff)) W.maximumJoinEpsilon_positive below
  refine ⟨plan, padding, padding0, side, sideFloor, fun i => ?_⟩
  obtain ⟨joins, back, same, ownReserve, sideLe, serve, reply⟩ := paid i
  exact ⟨joins, back, ownReserve, same, sideLe, serve, reply⟩

/-- At the finite working order, announce the frame domains, ordinary
boxes and padding of the cleanup plans. The selected requests serve
the prescribed earlier admission at that padding.
Source: `03-separation.tex:91–112,142–147`;
`04-calculus.tex:42–77,223–241,494–537,839–869`. -/
theorem exists_nativeCleanupPlans_inReservedClasses
    (K : CleanupMember q clean → PacketCore Tag F (n + q) (Fin.append b u))
    (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInReservedClasses (D i) (supply i) V.mark)
    (frame : NativeWindowFrameClasses V.toWideChart V.mark order power depth) :
    ∃ needed : ℕ, ∀ wanted : ℕ, needed ≤ wanted →
      ∃ (jets : CleanupMember q clean → ℕ) (near : CleanupMember q clean → Set (ComplexSpace (n + q)))
        (room : CleanupMember q clean → OrdinaryRoom (n + q) (Fin.append b u)) (cap : Fin m → ℝ)
        (lead frameLead : CleanupMember q clean → ℝ) (step span cutoff padding : ℝ) (padding0 : 0 ≤ padding),
        (∀ i, IsOpen (near i) ∧ Blueprint.complexify (Fin.append b u) ∈ near i) ∧
        (∀ j, 0 < cap j) ∧ 0 ≤ step ∧ step < span ∧ span + step + 3 ≤ cutoff ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ (W : PacketRequest m (n + q) k (Fin.append b u)) (reserve : ℝ), cutoff ≤ reserve →
          (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
          ∃ (plan : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
            (side : CleanupMember q clean → ℝ) (sideFloor : ℝ), ∀ i,
              let request := sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted
                (W.backstep + (reserve - cutoff) + cutoff)
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (W.maximumJoinEpsilon_positive j))
              let O := ((D i).plan (plan i)).working
              (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
                W.backstep + (reserve - cutoff) + cutoff + padding ≤ (O.familyAdmission padding padding0).backstep ∧
                (D i).familyReserve (plan i) ≤ padding ∧ O.ordinary = room i ∧ side i ≤ sideFloor ∧
                WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i)
                  (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  obtain ⟨needed, schedule⟩ :=
    select_sheetCleanupFrames_inReservedClasses K D supply native (fun i => i.cuts need e equations) d frame
  refine ⟨needed, fun wanted enough => ?_⟩
  obtain ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, padding, padding0,
    domains, positive, step0, spanLe, cutoffLe, time, select⟩ := schedule wanted enough
  refine ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, padding, padding0,
    domains, positive, step0, spanLe, cutoffLe, time, fun W reserve _ below => ?_⟩
  obtain ⟨plan, side, sideFloor, paid⟩ :=
    select (W.backstep + (reserve - cutoff)) W.maximumJoinEpsilon_positive below
  refine ⟨plan, side, sideFloor, fun i => ?_⟩
  obtain ⟨joins, back, same, ownReserve, sideLe, serve, reply⟩ := paid i
  exact ⟨joins, back, ownReserve, same, sideLe, serve, reply⟩

/-- A cleanup schedule carries a cap on its padding when its input
classes announce reserve bounds. -/
theorem exists_nativeCleanupPlans_withPaddingBound
    (K : CleanupMember q clean → PacketCore Tag F (n + q) (Fin.append b u))
    (D : ∀ i, PacketData (K i))
    (supply : ∀ i, RoomComplexPathSupply (K i) (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInClasses (D i) (supply i) V.mark)
    (bounded : Prop)
    (reserved : bounded → ∀ i, SelectedBoundedPreparedRepliesInReservedClasses (D i) (supply i) V.mark)
    (frame : NativeWindowFrameClasses V.toWideChart V.mark order power depth) :
    ∃ needed : ℕ, ∀ wanted : ℕ, needed ≤ wanted →
      ∃ (jets : CleanupMember q clean → ℕ) (near : CleanupMember q clean → Set (ComplexSpace (n + q)))
        (room : CleanupMember q clean → OrdinaryRoom (n + q) (Fin.append b u)) (cap : Fin m → ℝ) (lead frameLead : CleanupMember q clean → ℝ) (step span cutoff paddingBound : ℝ),
        (∀ i, IsOpen (near i) ∧ Blueprint.complexify (Fin.append b u) ∈ near i) ∧ (∀ j, 0 < cap j) ∧ 0 ≤ step ∧ step < span ∧ span + step + 3 ≤ cutoff ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ (W : PacketRequest m (n + q) k (Fin.append b u)) (reserve : ℝ), cutoff ≤ reserve →
          (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
          ∃ (plan : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
            (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : CleanupMember q clean → ℝ) (sideFloor : ℝ),
            (bounded → padding ≤ paddingBound) ∧ ∀ i,
              let request := sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted
                (W.backstep + (reserve - cutoff) + cutoff)
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (W.maximumJoinEpsilon_positive j))
              let O := ((D i).plan (plan i)).working
              (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
                W.backstep + (reserve - cutoff) + cutoff + padding ≤ (O.familyAdmission padding padding0).backstep ∧
                (D i).familyReserve (plan i) ≤ padding ∧
                O.ordinary = room i ∧
                side i ≤ sideFloor ∧
                WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i)
                  (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) request
                  (sourceCleanupCut (K i) request) (lead i) := by
  classical
  by_cases hasBound : bounded
  · obtain ⟨needed, schedule⟩ :=
      exists_nativeCleanupPlans_inReservedClasses e equations need d K D supply (reserved hasBound) frame
    refine ⟨needed, fun wanted enough => ?_⟩
    obtain ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, padding, padding0,
      domains, positive, step0, spanLe, cutoffLe, time, select⟩ := schedule wanted enough
    refine ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, padding,
      domains, positive, step0, spanLe, cutoffLe, time, fun W reserve cutLe below => ?_⟩
    obtain ⟨plan, side, sideFloor, paid⟩ := select W reserve cutLe below
    exact ⟨plan, padding, padding0, side, sideFloor, fun _ => le_rfl, paid⟩
  · obtain ⟨needed, schedule⟩ :=
      exists_nativeCleanupPlans_atCommonReserve_withDomains e equations need d K D supply native frame
    refine ⟨needed, fun wanted enough => ?_⟩
    obtain ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff,
      domains, positive, step0, spanLe, cutoffLe, time, select⟩ := schedule wanted enough
    refine ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, 0,
      domains, positive, step0, spanLe, cutoffLe, time, fun W reserve cutLe below => ?_⟩
    obtain ⟨plan, padding, padding0, side, sideFloor, paid⟩ := select W reserve cutLe below
    exact ⟨plan, padding, padding0, side, sideFloor, fun h => (hasBound h).elim, paid⟩

/-- At each working order, keep the full frame domains and working boxes
of the selected listed cleanup plans. Their datum reserves determine the
common earlier admission. -/
theorem exists_nativeListedCleanupPlans_atCommonReserve_withDomains
    (D : ∀ i : CleanupMember q clean, PacketData (old (i.oldIndex e equations)).core)
    (supply : ∀ i, RoomComplexPathSupply (old (i.oldIndex e equations)).core (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInClasses (D i) (supply i) V.mark)
    (frame : NativeWindowFrameClasses V.toWideChart V.mark order power depth) :
    ∃ needed : ℕ, ∀ wanted : ℕ, needed ≤ wanted →
      ∃ (jets : CleanupMember q clean → ℕ) (near : CleanupMember q clean → Set (ComplexSpace (n + q)))
        (room : CleanupMember q clean → OrdinaryRoom (n + q) (Fin.append b u)) (cap : Fin m → ℝ) (lead frameLead : CleanupMember q clean → ℝ) (step span cutoff : ℝ),
        (∀ i, IsOpen (near i) ∧ Blueprint.complexify (Fin.append b u) ∈ near i) ∧ (∀ j, 0 < cap j) ∧ 0 ≤ step ∧ step < span ∧ span + step + 3 ≤ cutoff ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ (W : PacketRequest m (n + q) k (Fin.append b u)) (reserve : ℝ), cutoff ≤ reserve →
          (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
          ∃ (plan : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
            (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : CleanupMember q clean → ℝ) (sideFloor : ℝ),
            ∀ i,
              let request := sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted
                (W.backstep + (reserve - cutoff) + cutoff)
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (W.maximumJoinEpsilon_positive j))
              let O := ((D i).plan (plan i)).working
              (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
                W.backstep + (reserve - cutoff) + cutoff + padding ≤ (O.familyAdmission padding padding0).backstep ∧
                (D i).familyReserve (plan i) ≤ padding ∧
                O.ordinary = room i ∧
                side i ≤ sideFloor ∧
                WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i)
                  (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) request
                  (sourceCleanupCut (old (i.oldIndex e equations)).core request) (lead i) :=
  exists_nativeCleanupPlans_atCommonReserve_withDomains e equations need d (fun i => (old (i.oldIndex e equations)).core) D supply native frame

/-- Read the native cleanup plans at their original demands and serve
their common earlier admission with enough room for every selected datum. -/
theorem exists_nativeListedCleanupPlans_atCommonReserve
    (D : ∀ i : CleanupMember q clean, PacketData (old (i.oldIndex e equations)).core)
    (supply : ∀ i, RoomComplexPathSupply (old (i.oldIndex e equations)).core (D i))
    (native : ∀ i, SelectedBoundedPreparedRepliesInClasses (D i) (supply i) V.mark)
    (frame : NativeWindowFrameClasses V.toWideChart V.mark order power depth) :
    ∃ needed : ℕ, ∀ wanted : ℕ, needed ≤ wanted →
      ∃ (jets : CleanupMember q clean → ℕ) (near : CleanupMember q clean → Set (ComplexSpace (n + q)))
        (radius : ℝ) (cap : Fin m → ℝ) (lead frameLead : CleanupMember q clean → ℝ) (step span cutoff : ℝ),
        (∀ i, ball (Blueprint.complexify (Fin.append b u)) radius ⊆ near i) ∧
        0 < radius ∧ (∀ j, 0 < cap j) ∧ 0 ≤ step ∧ step < span ∧ span + step + 3 ≤ cutoff ∧
        (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
        ∀ (W : PacketRequest m (n + q) k (Fin.append b u)) (reserve : ℝ), cutoff ≤ reserve →
          (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
          ∃ (plan : CleanupMember q clean → PacketRequest m (n + q) k (Fin.append b u))
            (padding : ℝ) (padding0 : 0 ≤ padding)
            (side : CleanupMember q clean → ℝ) (sideFloor : ℝ),
            ∀ i,
              let request := sheetCleanupRequest (k := k) (Fin.append b u) (i.cuts need e equations) d wanted
                (W.backstep + (reserve - cutoff) + cutoff)
                (fun j => mul_pos (by norm_num : (0 : ℝ) < 4) (W.maximumJoinEpsilon_positive j))
              let O := ((D i).plan (plan i)).working
              (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
                W.backstep + (reserve - cutoff) + cutoff + padding ≤ (O.familyAdmission padding padding0).backstep ∧
                (D i).familyReserve (plan i) ≤ padding ∧
                ball (Blueprint.complexify (Fin.append b u)) radius ⊆ O.ordinary.larger ∧
                side i ≤ sideFloor ∧
                WindowServesRoomsAt V.chart V.mark order power (near i) depth (jets i)
                  (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
                RepliesAfterUsing .bounded (D i) (supply i) V.mark (plan i) request
                  (sourceCleanupCut (old (i.oldIndex e equations)).core request) (lead i) := by
  obtain ⟨needed, schedule⟩ :=
    exists_nativeListedCleanupPlans_atCommonReserve_withDomains e equations need d D supply native frame
  refine ⟨needed, fun wanted enough => ?_⟩
  obtain ⟨jets, near, room, cap, lead, frameLead, step, span, cutoff, domains, positive,
    step0, spanLe, cutoffLe, time, select⟩ := schedule wanted enough
  let ambient := ⋂ i, near i ∩ (room i).larger
  have opened : IsOpen ambient :=
    isOpen_iInter_of_finite fun i => (domains i).1.inter (room i).larger_open
  have germ : Blueprint.complexify (Fin.append b u) ∈ ambient := mem_iInter.mpr fun i =>
    ⟨(domains i).2, (room i).closure_inside (subset_closure (room i).contains_germ)⟩
  obtain ⟨radius, radius0, fits⟩ := Metric.isOpen_iff.mp opened _ germ
  have inside {x} (hx : x ∈ ball (Blueprint.complexify (Fin.append b u)) radius)
      (i : CleanupMember q clean) : x ∈ near i ∩ (room i).larger := mem_iInter.mp (fits hx) i
  refine ⟨jets, near, radius, cap, lead, frameLead, step, span, cutoff, fun i _ hx => (inside hx i).1,
    radius0, positive, step0, spanLe, cutoffLe, time, ?_⟩
  intro W reserve ready below
  obtain ⟨plan, padding, padding0, side, sideFloor, paid⟩ := select W reserve ready below
  refine ⟨plan, padding, padding0, side, sideFloor, fun i => ?_⟩
  obtain ⟨joins, back, ownReserve, same, sideLe, serve, reply⟩ := paid i
  refine ⟨joins, back, ownReserve, ?_, sideLe, serve, reply⟩
  rw [same]
  exact fun _ hx => (inside hx i).2

#print axioms exists_nativeCleanupPlans_atCommonReserve_withDomains
#print axioms exists_nativeCleanupPlans_inReservedClasses
#print axioms exists_nativeCleanupPlans_withPaddingBound
#print axioms exists_nativeListedCleanupPlans_atCommonReserve_withDomains
#print axioms exists_nativeListedCleanupPlans_atCommonReserve

end Hilbert16.CleanRoom.Series
