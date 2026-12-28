import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularKeepSelectedPrefix
import Hilbert16.CleanRoom.Calculus.PositiveWithinFamily
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.WindowInsideTailAtWeight
import Hilbert16.CleanRoom.Calculus.WindowRaySamplesWithSide
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Serving bounded strips at prescribed contours

The ray samples use the selected angles. On the cofinal subfamily the
literal strips, free paths and marks are unchanged, and the retained
initial segment has the same good contours and smaller collars.
Source: 02-flags.tex:581–634,659–697; 03-separation.tex:91–112,142–147;
04-calculus.tex:34–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- The selected ray samples can use a fixed vector below the request's
upper bounds. The carrier, orders and rooms are those of the request. -/
def WindowRaySamplesAtAngles (V : ServedChart C) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b)
    (angle : Fin m → ℝ) (gap side : ℝ) {ι : Type} (A : ControlledPacketTests F b R ι)
    (O : StripTests n b ι) (box : Set (ComplexSpace n)) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
    (∀ a, (A.test (index a)).workingAnchor - R.backstep < lower a - gap) → (∀ a, lower a < time a) →
    (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
    ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
        CommonFar B B.threshold ∧ ∀ a, (B.test a).path = (A.test (index a)).path ∧
          lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
          (B.test a).geometry.epsilon = angle ∧ (B.test a).geometry.sidePower = V.power ∧
          (E a).lift = V.mark (B.test a).path.freeLog ∧ (B.test a).geometry.sideWeight ≤ side

private theorem ordinaryTest_eq_of_fields {N : ℕ} {A B : OrdinaryTest n b N}
    (domain : A.domain = B.domain) (value : A.value = B.value) (start : A.start = B.start)
    (width : A.halfWidth = B.halfWidth) (reference : A.real_reference = B.real_reference) : A = B := by
  cases A
  cases B
  cases domain
  cases value
  cases start
  cases width
  cases reference
  rfl

/-- Read rays served at narrower angles on the original admission.
Their paths and fixed endpoints are unchanged. -/
theorem WindowRaySamplesAtAngles.of_weaken {Q : PacketRequest m n k b}
    {V : ServedChart C} {near : Set (ComplexSpace n)} {gap side : ℝ} {ι : Type}
    {A : ControlledPacketTests F b R ι} {O : StripTests n b ι} {box : Set (ComplexSpace n)}
    (fit : W.Refines Q) (taylor : W.taylorOrder = Q.taylorOrder) (back : W.backstep = Q.backstep)
    (serve : WindowRaySamplesWithSide V near Q gap side A O box) :
    WindowRaySamplesAtAngles V near W Q.maximumJoinEpsilon gap side A O box := by
  obtain ⟨far, common, rays⟩ := serve
  refine ⟨far, common, fun {κ} index lower time early before readyEarly ready => ?_⟩
  obtain ⟨B, E, tracked, angular, controls, rates, facts⟩ := rays index lower time early before readyEarly ready
  let U := B.weaken fit taylor
  have ordinary (i : κ) : (U.test i).ordinary = (O.reindex index).test W.jetOrder i := by
    change (B.test i).ordinary.weaken fit.2.2.2.2.2.2.2.2.1 = _
    rw [tracked.ordinary i]
    let strip := O.reindex index
    refine ordinaryTest_eq_of_fields ?_ ?_ ?_ ?_ ?_
    · exact (strip.test_domain Q.jetOrder i).trans (strip.test_domain W.jetOrder i).symm
    · exact (strip.test_value Q.jetOrder i).trans (strip.test_value W.jetOrder i).symm
    · exact (strip.test_start Q.jetOrder i).trans (strip.test_start W.jetOrder i).symm
    · exact (strip.test_width Q.jetOrder i).trans (strip.test_width W.jetOrder i).symm
    · exact (strip.test_reference Q.jetOrder i).trans (strip.test_reference W.jetOrder i).symm
  have start (i : κ) : (U.test i).geometry.commonStart = (B.test i).geometry.commonStart := by
    rw [(U.test i).geometry_backstep, (B.test i).geometry_backstep, back]
    rfl
  let seed (i : κ) : PacketFlagEvaluation C (U.test i) := weakenFlag (E i) fit
  refine ⟨U, seed, tracked.of_later (fun _ => rfl) ordinary (fun i => by rw [← (B.test i).geometry_backstep,
      ← (U.test i).geometry_backstep, start i]),
    ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular,
    ordinaryTaylorControl_of_weaken fit (fun _ => rfl) controls, rates, fun i => ?_⟩
  rw [start i]
  exact facts i

set_option maxHeartbeats 4000000 in
/-- Read the prescribed working angles, keeping the old initial segment
of selected joins. The bound on the time shift is common to the family. -/
theorem WindowTrackedPath.exists_paid_retained_tail_at_vector {V : ServedChart C} {near : Set (ComplexSpace n)} {history weight : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (angle : Fin m → ℝ) (angle0 : ∀ j, 0 < angle j)
    (serve : WindowRaySamplesAtAngles V near W angle history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {K : ℝ} (low : 2 ≤ K) (high : K ≤ V.power) {joins : Finset (Fin m)}
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ joins → i ∈ joins)
    (held : ∀ i j, j ∈ joins → angle j = (A.test i).geometry.epsilon j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
      (∀ i sign j, j ∈ joins → ∀ u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).collarWidth u ≤ ((A.test (index i)).geometry.room sign j).collarWidth u) ∧
      (∀ i sign j u, (B.test i).geometry.commonStart < u →
        2 * ((B.test i).geometry.room sign j).sideWidth u ≤ ((A.test (index i)).geometry.room sign j).sideWidth u) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = angle ∧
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
  obtain ⟨B₁, E₁, T₁, ⟨⟨side, _⟩, paid, rooms₁⟩, taylor₁, rates₁, facts₁⟩ :=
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
  have eps₁ (i : ℕ) : (B₁.test i).geometry.epsilon = angle := (facts₁ i).2.2.2.1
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
  obtain ⟨N₂, power, B₂, E₂, enough, angular₂, parameters, read₂, widths, facts₂, _, taylor₂⟩ :=
    loweredSideRooms_on_tail B₁ forward₁ far₁ E₁ angle0 (fun i j => congrFun (eps₁ i) j)
      (w := weight) (c := c) (K := K) (κ := 0) atWeight ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) low le_rfl
      (fun i => by rw [add_zero, power₁ i]; exact high) A.bufferBound
  let A₂ := A₀.reindex fun q => q + N₂
  let O₂ := O₀.reindex fun q => q + N₂
  have T₂ : WindowTrackedPath V near A₂ O₂ box := T₀.reindex _
  have far₂ : Tendsto (fun i => (A₂.test i).workingAnchor) atTop atTop := far₀.comp (tendsto_add_atTop_nat N₂)
  have path₂ (i : ℕ) : (B₂.test i).path = (A₂.test i).path := (facts₂ i).1.trans (path₁ (i + N₂))
  have start₂ (i : ℕ) : (A₂.test i).geometry.commonStart + gap ≤ (B₂.test i).geometry.commonStart := by
    have h : (A₂.test i).geometry.commonStart + gap ≤ (B₁.test (i + N₂)).geometry.commonStart := start₁ (i + N₂)
    rw [(facts₂ i).2.2.2.1]
    linarith
  have eps₂ (i : ℕ) : (B₂.test i).geometry.epsilon = angle :=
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
  obtain ⟨N₃, kept⟩ := L₀.keeps_prefix_on_tail same far₂ closedBefore
    (fun i j here => (congrFun (eps₂ i) j).trans (held (i + N₂ + N₀) j here))
  let index (q : ℕ) := q + N₃ + N₂ + N₀
  let B := B₂.reindex (fun q => q + N₃)
  let seed : ∀ i, PacketFlagEvaluation C (B.test i) := fun i => E₂ (i + N₃)
  have earlier (i : ℕ) {u : ℝ} (late : (B.test i).geometry.commonStart < u) :
      (A.test (index i)).geometry.commonStart < u := (kept.starts i).trans_lt late
  have constant (i : ℕ) : 2 * (A.test (index i)).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound (index i)) (by norm_num)).trans (le_max_left _ _)
  have cut (i : ℕ) : (A.test (index i)).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep := by
    rw [← (A.test (index i)).geometry_backstep, ← (B.test i).geometry_backstep]
    exact kept.starts i
  have path (i : ℕ) : (B.test i).path = (A.test (index i)).path := path₂ (i + N₃)
  have ordinary (i : ℕ) : (B.test i).ordinary = (O.reindex index).test W.jetOrder i :=
    ((facts₂ (i + N₃)).2.1).trans (T₁.ordinary (i + N₃ + N₂))
  have commonB : CommonFar B B.threshold := by
    unfold CommonFar at rates₁ ⊢
    change ∀ e ∈ B₂.threshold.comparisons, RateGapExpression e.1
    rw [read₂.threshold]
    exact rates₁
  obtain ⟨Taylor₁⟩ := taylor₁
  have taylorB : Nonempty (OrdinaryTaylorControl B W.taylorOrder) :=
    (taylor₂ _ (taylorControlReindex Taylor₁ _)).map (fun controls => taylorControlReindex controls _)
  refine ⟨N₃ + N₂ + N₀, index, B, seed, fun q => by dsimp [index]; omega, kept,
    (T.reindex index).of_later path ordinary cut, inAngularRooms_reindex angular₂ _, commonB, taylorB, ?_, ?_, ?_⟩
  · intro i sign j here u late
    change ((B₂.test (i + N₃)).geometry.room sign j).collarWidth u ≤ _
    rw [(widths (i + N₃) sign j u late).2, eps₂ (i + N₃), held (index i) j here, path₂ (i + N₃)]
    exact width_le_collarWidth _ sign j (earlier i late)
      (by linarith [constant i, (A.test (index i)).geometry.constant_positive])
  · intro i sign j u late
    change 2 * ((B₂.test (i + N₃)).geometry.room sign j).sideWidth u ≤ _
    rw [(widths (i + N₃) sign j u late).1, path₂ (i + N₃)]
    exact twice_width_le_sideWidth _ sign j (earlier i late) (constant i) ((A.buffer_bound (index i)).trans enough)
  · intro i
    refine ⟨path i, ?_, (parameters (i + N₃)).2, eps₂ (i + N₃), (parameters (i + N₃)).1⟩
    have waitLe : wait ≤ gap := by dsimp only [gap]; linarith [le_max_left wait 0]
    exact (add_le_add le_rfl waitLe).trans (start₂ (i + N₃))

set_option maxHeartbeats 4000000 in
/-- Use the angles requested by the selected answer itself. -/
theorem WindowTrackedPath.exists_paid_retained_tail_at_angles {V : ServedChart C} {near : Set (ComplexSpace n)} {history weight : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (serve : WindowRaySamplesWithSide V near W history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {K : ℝ} (low : 2 ≤ K) (high : K ≤ V.power) {joins : Finset (Fin m)}
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ joins → i ∈ joins)
    (held : ∀ i j, j ∈ joins → W.maximumJoinEpsilon j = (A.test i).geometry.epsilon j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
      (∀ i sign j, j ∈ joins → ∀ u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).collarWidth u ≤ ((A.test (index i)).geometry.room sign j).collarWidth u) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon ∧
        (B.test i).geometry.sideWeight = weight := by
  obtain ⟨N, index, B, seed, indices, tests, tracked, angular, rates, taylor, collars, _, shape⟩ :=
    T.exists_paid_retained_tail_at_vector history0 W.maximumJoinEpsilon W.maximumJoinEpsilon_positive serve
      forward far E lifts low high closedBefore held wait
  exact ⟨N, index, B, seed, indices, tests, tracked, angular, rates, taylor, collars, shape⟩

/-- Read the prescribed working angles, keeping the old initial segment
of selected joins. The bound on the time shift is common to the family. -/
theorem WindowTrackedPath.exists_retained_tail_at_angles {V : ServedChart C} {near : Set (ComplexSpace n)} {history weight : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (serve : WindowRaySamplesWithSide V near W history weight A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {K : ℝ} (low : 2 ≤ K) (high : K ≤ V.power) {joins : Finset (Fin m)}
    (closedBefore : ∀ i j : Fin m, i ≤ j → j ∈ joins → i ∈ joins)
    (held : ∀ i j, j ∈ joins → W.maximumJoinEpsilon j = (A.test i).geometry.epsilon j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      WindowTrackedPath V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      (∀ i sign j, j ∈ joins → ∀ u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).collarWidth u ≤ ((A.test (index i)).geometry.room sign j).collarWidth u) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon ∧
        (B.test i).geometry.sideWeight = weight := by
  obtain ⟨N, index, B, seed, indices, tests, tracked, angular, far, _, collars, shape⟩ :=
    T.exists_paid_retained_tail_at_angles history0 serve forward far E lifts low high closedBefore held wait
  exact ⟨N, index, B, seed, indices, tests, tracked, angular, far, collars, shape⟩

#print axioms WindowTrackedPath.exists_paid_retained_tail_at_vector
#print axioms WindowRaySamplesAtAngles.of_weaken
#print axioms WindowTrackedPath.exists_paid_retained_tail_at_angles
#print axioms WindowTrackedPath.exists_retained_tail_at_angles

end Hilbert16.CleanRoom.JointGrowth
