import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.PreparedWindowLater
import Hilbert16.CleanRoom.Calculus.SelectedRoomWeightTail
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Nested successor rooms of bounded ordinary strips

The selected ray samples give later rooms inside the earlier ones.
The retained contours keep their angles and the fresh ones can be
capped independently. The side weight is chosen before the family and is retained through the nested rooms.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}

set_option maxHeartbeats 4000000 in
/-- The selected samples give nested angular rooms on a cofinal tail,
on the same bounded ordinary strip and with a fixed maximum advance. -/
theorem WindowTrackedPath.exists_inside_on_tail_atWeight {V : ServedChart C} {near : Set (ComplexSpace n)} {history weight : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (serve : WindowRaySamplesWithSide V near W history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {eps : Fin m → ℝ} (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j) {K : ℝ} (low : 2 ≤ K)
    (high : K ≤ V.power) (powers : ∀ i, K ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)}
    (margin : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ W.minimumSideWeight)
    (held : ∀ j ∈ joins, W.maximumJoinEpsilon j = eps j)
    (halved : ∀ j, j ∉ joins → 2 * W.maximumJoinEpsilon j ≤ eps j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test (index i)).geometry.room sign j).domain) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon ∧
        (B.test i).geometry.sideWeight = weight := by
  have same : SameFrame C C := ⟨rfl, rfl, rfl, rfl⟩
  -- the far threshold of the service holds from the cut on, on a tail
  obtain ⟨farRay, common, serveAt⟩ := serve
  obtain ⟨N₀, ready₀⟩ := forward farRay common.clockFree common.expressions R.backstep (by linarith)
  let A₀ := A.reindex fun q => q + N₀
  let O₀ := O.reindex fun q => q + N₀
  have T₀ : WindowTrackedPath V near A₀ O₀ box := T.reindex _
  have forward₀ : A₀.UniformClockFreeThresholds := uniformClockFree_tail forward fun q => Nat.le_add_right q N₀
  have far₀ : Tendsto (fun i => (A₀.test i).workingAnchor) atTop atTop := far.comp (tendsto_add_atTop_nat N₀)
  have readyTail (i : ℕ) (u : ℝ) (late : (A₀.test i).geometry.commonStart ≤ u) : farRay.Ready (A₀.test i).path u :=
    ready₀ (i + N₀) (Nat.le_add_left _ _) u ((A₀.test i).geometry_backstep.symm.le.trans late)
  -- the lower ends a history after the waiting time past the common start
  let gap := max wait 0 + history + 1
  have wait0 : 0 ≤ max wait 0 := le_max_right wait 0
  have gapPositive : 0 ≤ gap := by dsimp only [gap]; linarith
  let lower (i : ℕ) := (A₀.test i).geometry.commonStart + gap
  obtain ⟨B₁, E₁, T₁, ⟨⟨side, _⟩, paid, rooms₁⟩, _, rates₁, facts₁⟩ :=
    serveAt (κ := ℕ) (fun q => q + N₀) lower (fun i => lower i + 1)
    (fun i => by
      have cut := (A₀.test i).geometry_backstep
      show (A₀.test i).workingAnchor - R.backstep < lower i - history
      dsimp only [lower, gap]
      linarith)
    (fun i => lt_add_one _)
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
  have path₁ (i : ℕ) : (B₁.test i).path = (A₀.test i).path := (facts₁ i).1
  have start₁ (i : ℕ) : (A₀.test i).geometry.commonStart + gap ≤ (B₁.test i).geometry.commonStart := (facts₁ i).2.1
  have before₁ (i : ℕ) : (B₁.test i).geometry.commonStart < (A₀.test i).geometry.commonStart + gap + 1 :=
    (facts₁ i).2.2.1
  have eps₁ (i : ℕ) : (B₁.test i).geometry.epsilon = W.maximumJoinEpsilon := (facts₁ i).2.2.2.1
  have power₁ (i : ℕ) : (B₁.test i).geometry.sidePower = V.power := (facts₁ i).2.2.2.2.1
  have lift₁ (i : ℕ) : (E₁ i).lift = V.mark (B₁.test i).path.freeLog := (facts₁ i).2.2.2.2.2.1
  have atWeight (i : ℕ) : (B₁.test i).geometry.sideWeight ≤ weight := (facts₁ i).2.2.2.2.2.2
  have sideLe : side ≤ weight := (rooms₁ 0).2.1.symm.le.trans (atWeight 0)
  have forward₁ := uniformForward_onPath forward₀ rates₁ path₁
    (fun i => (le_add_of_nonneg_right gapPositive).trans (start₁ i))
  have far₁ : Tendsto (fun i => (B₁.test i).workingAnchor) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-R.backstep) far₀)
    show (A₀.test i).workingAnchor + -R.backstep ≤ (B₁.test i).workingAnchor
    have h := start₁ i
    rw [(A₀.test i).geometry_backstep, (B₁.test i).geometry_backstep] at h
    linarith [W.backstep_positive]
  -- the lowered sides one unit after the common start, on a further tail
  let c := max (2 * A.commonBound) (max (2 * B₁.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨N₂, power, B₂, E₂, enough, angular₂, parameters, read₂, widths, facts₂, _, _⟩ :=
    loweredSideRooms_on_tail B₁ forward₁ far₁ E₁ W.maximumJoinEpsilon_positive (fun i j => congrFun (eps₁ i) j)
      (w := weight) (c := c) (K := K) (κ := 0) atWeight ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) low le_rfl
      (fun i => by rw [add_zero, power₁ i]; exact high) A.bufferBound
  let A₂ := A₀.reindex fun q => q + N₂
  let O₂ := O₀.reindex fun q => q + N₂
  have T₂ : WindowTrackedPath V near A₂ O₂ box := T₀.reindex _
  have forward₂ : A₂.UniformClockFreeThresholds := uniformClockFree_tail forward₀ fun q => Nat.le_add_right q N₂
  have far₂ : Tendsto (fun i => (A₂.test i).workingAnchor) atTop atTop := far₀.comp (tendsto_add_atTop_nat N₂)
  have angles₂ (i : ℕ) (j : Fin m) : (A₂.test i).geometry.epsilon j = eps j := angles (i + N₂ + N₀) j
  have path₂ (i : ℕ) : (B₂.test i).path = (A₂.test i).path := (facts₂ i).1.trans (path₁ (i + N₂))
  have start₂ (i : ℕ) : (A₂.test i).geometry.commonStart + gap ≤ (B₂.test i).geometry.commonStart := by
    have h : (A₂.test i).geometry.commonStart + gap ≤ (B₁.test (i + N₂)).geometry.commonStart := start₁ (i + N₂)
    rw [(facts₂ i).2.2.2.1]
    linarith
  have eps₂ (i : ℕ) : (B₂.test i).geometry.epsilon = W.maximumJoinEpsilon :=
    (facts₂ i).2.2.2.2.2.1.trans (eps₁ (i + N₂))
  let E₀ : ∀ i, PacketFlagEvaluation C (A₂.test i) := fun i => E (i + N₂ + N₀)
  have L₀ : LaterTests ∅ A₂ E₀ B₂ E₂ (max wait 0 + history + W.backstep + 3) := by
    refine ⟨fun i => ?_, fun i => (le_add_of_nonneg_right gapPositive).trans (start₂ i), fun i => ?_, fun i => ?_,
      fun _ j none => absurd none (Finset.notMem_empty j), fun _ _ j none => absurd none (Finset.notMem_empty j)⟩
    · have ordinary : (A₂.test i).ordinary.value = (B₂.test i).ordinary.value := by
        rw [T₂.ordinary i, (facts₂ i).2.1, T₁.ordinary (i + N₂)]
        exact (O₂.test_value _ _).trans (O₀.test_value _ _).symm
      unfold SamePacketPath
      rw [path₂ i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ordinary⟩
    · have before : (B₁.test (i + N₂)).geometry.commonStart < (A₂.test i).geometry.commonStart + gap + 1 :=
        before₁ (i + N₂)
      rw [(B₁.test (i + N₂)).geometry_backstep, (A₂.test i).geometry_backstep] at before
      rw [(facts₂ i).2.2.1]
      dsimp only [gap] at before
      linarith [R.backstep_positive]
    · rw [(facts₂ i).2.2.2.2.1, lift₁ (i + N₂), path₁ (i + N₂)]
      exact (lifts (i + N₂ + N₀)).symm
  have sideMargin (i : ℕ) : (A₂.test i).geometry.sideWeight + 1 ≤ (B₂.test i).geometry.sideWeight := by
    rw [(parameters i).1]
    exact (margin (i + N₂ + N₀)).trans (paid.trans sideLe)
  have power₂ (i : ℕ) : (B₂.test i).geometry.sidePower ≤ (A₂.test i).geometry.sidePower :=
    (parameters i).2.trans_le (powers (i + N₂ + N₀))
  have constant (i : ℕ) : 2 * (A₂.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound (i + N₂ + N₀)) (by norm_num)).trans (le_max_left _ _)
  have before (i : ℕ) {u : ℝ} (late : (B₂.test i).geometry.commonStart < u) : (A₂.test i).geometry.commonStart < u :=
    ((le_add_of_nonneg_right gapPositive).trans (start₂ i)).trans_lt late
  have width : ∀ i sign j u, (B₂.test i).geometry.commonStart < u →
      2 * ((B₂.test i).geometry.room sign j).sideWidth u ≤ ((A₂.test i).geometry.room sign j).sideWidth u := by
    intro i sign j u late
    rw [(widths i sign j u late).1, path₂ i]
    exact twice_width_le_sideWidth _ sign j (before i late) (constant i)
      ((A.buffer_bound (i + N₂ + N₀)).trans enough)
  have collar : ∀ i sign j, j ∈ joins → ∀ u, (B₂.test i).geometry.commonStart < u →
      ((B₂.test i).geometry.room sign j).collarWidth u ≤ ((A₂.test i).geometry.room sign j).collarWidth u := by
    intro i sign j here u late
    rw [(widths i sign j u late).2, eps₂ i, held j here, path₂ i, ← angles₂ i j]
    exact width_le_collarWidth _ sign j (before i late)
      (by linarith [constant i, (A₂.test i).geometry.constant_positive])
  -- the kept contours, on a further tail
  obtain ⟨N₃, B₃, E₃, L₃, angular₃, read₃, facts₃⟩ := L₀.exists_contours_on_tail (joins := joins) same angular₂
    forward₂ far₂ sideMargin power₂ width
    (fun i j => by
      rw [eps₂ i, angles₂ i j]
      by_cases here : j ∈ joins
      · exact (held j here).le
      · linarith [halved j here, W.maximumJoinEpsilon_positive j])
    (fun i j here => by rw [eps₂ i, angles₂ i j]; exact held j here)
  let A₃ := A₂.reindex fun q => q + N₃
  have forward₃ : A₃.UniformClockFreeThresholds := uniformClockFree_tail forward₂ fun q => Nat.le_add_right q N₃
  have far₃ : Tendsto (fun i => (A₃.test i).workingAnchor) atTop atTop := far₂.comp (tendsto_add_atTop_nat N₃)
  have angles₃ (i : ℕ) (j : Fin m) : (A₃.test i).geometry.epsilon j = eps j := angles₂ (i + N₃) j
  have later₃ (i : ℕ) {u : ℝ} (late : (B₃.test i).geometry.commonStart < u) :
      (B₂.test (i + N₃)).geometry.commonStart < u := by
    rw [(facts₃ i).2.2.start] at late
    linarith
  -- the later bands inside the earlier ones, on a last tail
  obtain ⟨N₄, B, seed, L, angular, readB, inside, facts, _, kept⟩ := L₃.exists_cut_inside_on_tail_withWeight same angular₃ forward₃
    far₃ (fun i => (sideMargin (i + N₃)).trans_eq (facts₃ i).2.2.sideWeight.symm)
    (fun i => (facts₃ i).2.2.sidePower.trans_le (power₂ (i + N₃)))
    (fun i sign j u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.2 u]
      exact width (i + N₃) sign j u (later₃ i late))
    (fun i sign j here u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N₃) sign j here u (later₃ i late))
    (fun i j here => by
      rw [(facts₃ i).2.2.epsilon, eps₂ (i + N₃), angles₃ i j]
      exact halved j here)
  let index : ℕ → ℕ := fun q => q + N₄ + N₃ + N₂ + N₀
  have pathB (i : ℕ) : (B.test i).path = (A.test (index i)).path :=
    (kept i).2.1.trans ((facts₃ (i + N₄)).2.2.path.trans (path₂ (i + N₄ + N₃)))
  have startB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).geometry.commonStart + gap ≤ (B.test i).geometry.commonStart := by
    refine (start₂ (i + N₄ + N₃)).trans ?_
    have first : (B₂.test (i + N₄ + N₃)).geometry.commonStart ≤ (B₃.test (i + N₄)).geometry.commonStart := by
      rw [(facts₃ (i + N₄)).2.2.start]
      linarith
    refine first.trans ?_
    rw [(B₃.test (i + N₄)).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub_right (facts i).2.1 _
  have laterB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep := by
    rw [← (A₂.test (i + N₄ + N₃)).geometry_backstep, ← (B.test i).geometry_backstep]
    exact (le_add_of_nonneg_right gapPositive).trans (startB i)
  have ordinaryB (i : ℕ) : (B.test i).ordinary = (O.reindex index).test W.jetOrder i :=
    (kept i).2.2.1.trans ((facts₃ (i + N₄)).2.2.ordinary.trans
      ((facts₂ (i + N₄ + N₃)).2.1.trans (T₁.ordinary (i + N₄ + N₃ + N₂))))
  have names : B.threshold = B₁.threshold := readB.threshold.trans (read₃.threshold.trans read₂.threshold)
  have commonB : CommonFar B B.threshold := by
    unfold CommonFar at rates₁ ⊢
    rw [names]
    exact rates₁
  have waitLe : wait ≤ gap := by dsimp only [gap]; linarith [le_max_left wait 0]
  refine ⟨N₄ + N₃ + N₂ + N₀, index, B, seed, fun q => by show q + N₄ + N₃ + N₂ + N₀ = _; omega,
    L.of_delay_le (by linarith), (T.reindex index).of_later pathB ordinaryB laterB, angular,
    commonB, fun i sign j => inside i sign j, fun i => ⟨pathB i, ?_, ?_, ?_, ?_⟩⟩
  · exact (add_le_add le_rfl waitLe).trans (startB i)
  · exact (kept i).1.trans ((facts₃ (i + N₄)).2.2.sidePower.trans (parameters (i + N₄ + N₃)).2)
  · exact (facts i).2.2.2.1.trans ((facts₃ (i + N₄)).2.2.epsilon.trans (eps₂ (i + N₄ + N₃)))
  · exact (kept i).2.2.2.trans ((facts₃ (i + N₄)).2.2.sideWeight.trans (parameters (i + N₄ + N₃)).1)

#print axioms WindowTrackedPath.exists_inside_on_tail_atWeight

end Hilbert16.CleanRoom.JointGrowth
