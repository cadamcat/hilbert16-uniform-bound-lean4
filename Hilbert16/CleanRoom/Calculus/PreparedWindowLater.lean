import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.PreparedWindowRays
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SuccessorDelaysTail
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedLater
import Hilbert16.CleanRoom.Calculus.TrackedLaterClass
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowTrackedLater
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawNativeTaylorOrder
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWidePhase
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Nested successor rooms of bounded ordinary strips

The selected ray samples give later rooms inside the earlier ones.
The retained contours keep their angles and the fresh ones can be
capped independently. The horizontal phase estimate holds from a
single lead specified by the request.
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
theorem WindowTrackedPath.exists_inside_on_tail {V : ServedChart C} {near : Set (ComplexSpace n)} {history : ℝ}
    (history0 : 0 ≤ history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : WindowTrackedPath V near A O box)
    (serve : WindowRaySamples V near W history A O box)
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
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon := by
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
  have lift₁ (i : ℕ) : (E₁ i).lift = V.mark (B₁.test i).path.freeLog := (facts₁ i).2.2.2.2.2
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
      (w := side) (c := c) (K := K) (κ := 0) (fun i => (rooms₁ i).2.1.le) ((le_max_left _ _).trans (le_max_right _ _))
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
    exact (margin (i + N₂ + N₀)).trans paid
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
  obtain ⟨N₄, B, seed, L, angular, readB, inside, facts, kept⟩ := L₃.exists_cut_inside_on_tail same angular₃ forward₃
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
    (kept i).2.2.trans ((facts₃ (i + N₄)).2.2.ordinary.trans
      ((facts₂ (i + N₄ + N₃)).2.1.trans (T₁.ordinary (i + N₄ + N₃ + N₂))))
  have names : B.threshold = B₁.threshold := readB.threshold.trans (read₃.threshold.trans read₂.threshold)
  have commonB : CommonFar B B.threshold := by
    unfold CommonFar at rates₁ ⊢
    rw [names]
    exact rates₁
  have waitLe : wait ≤ gap := by dsimp only [gap]; linarith [le_max_left wait 0]
  refine ⟨N₄ + N₃ + N₂ + N₀, index, B, seed, fun q => by show q + N₄ + N₃ + N₂ + N₀ = _; omega,
    L.of_delay_le (by linarith), (T.reindex index).of_later pathB ordinaryB laterB, angular,
    commonB, fun i sign j => inside i sign j, fun i => ⟨pathB i, ?_, ?_, ?_⟩⟩
  · exact (add_le_add le_rfl waitLe).trans (startB i)
  · exact (kept i).1.trans ((facts₃ (i + N₄)).2.2.sidePower.trans (parameters (i + N₄ + N₃)).2)
  · exact (facts i).2.2.2.1.trans ((facts₃ (i + N₄)).2.2.epsilon.trans (eps₂ (i + N₄ + N₃)))

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ℕ}
  {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}

set_option maxHeartbeats 6000000 in
/-- At the selected request, advance the bounded strips on a tail,
keeping the retained joins and a bound for the horizontal phase. -/
theorem WindowTrackedPath.later_on_tail_of_class_with_phase (T : WindowTrackedPath V near A O box)
    {O₁ : OrdinaryRoom n b} {history : ℝ} (history0 : 0 ≤ history)
    (serves : ∀ Q : PacketRequest m n k b,
      ({ W with jetOrder := max W.jetOrder W.taylorOrder, ordinary := O₁ } :
        PacketRequest m n k b).SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → Q.backstep = W.backstep → WindowRaySamples V near Q history A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (angular : A.InAngularRooms) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p)
    (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)} (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (extra : Fin m → ℝ) (extraPositive : ∀ j, 0 < extra j)
    (reading : PacketRequest m n k b)
    (phaseAt : ∀ {Q : PacketRequest m n k b} (D : ControlledPacketTests F b Q ℕ),
      D.InAngularRooms → V.carrier.Carries D → (∀ i, PacketFlagEvaluation C (D.test i)) →
      ControlFit W Q → W.taylorOrder ≤ Q.jetOrder → PacketFamilyOrdinaryRange D W.ordinary →
      ∃ (c U : ℝ) (far : RateThreshold m), CommonFar D far ∧ ∀ i sign (j : Fin m) z,
        z ∈ ((D.test i).geometry.room sign j).belowSide →
        (D.test i).workingAnchor - reading.backstep < z.re → U ≤ z.re →
        far.Ready (D.test i).path z.re →
        |fderiv ℝ (fun w => (((D.test i).geometry.determination sign j).logarithm j w).im) z 1| ≤
          Real.exp (c * (D.test i).path.referenceLog j z.re))
    {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ)
        (seed : ∀ i, PacketFlagEvaluation C (B.test i)), (∀ q, index q = q + N) ∧
        LaterWindowTracked V near (O.reindex index) box joins (A.reindex index) (fun i => E (index i))
          (max 0 (max enter wait) + history + 2 * W.backstep + 4)
          ((2 + (2 + p) / 2) / 2) B seed ∧
        (∀ i, (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart) ∧
        ∀ i, (∀ j, (B.test i).geometry.epsilon j = if j ∈ joins then (A.test (index i)).geometry.epsilon j
            else min (min (W.maximumJoinEpsilon j) ((A.test (index i)).geometry.epsilon j / 2)) (extra j)) ∧
          max W.minimumSideWeight ((A.test (index i)).geometry.sideWeight + 1) ≤ (B.test i).geometry.sideWeight := by
  obtain ⟨⟨side, eps⟩, _, rooms⟩ := angular
  have angles (i : ℕ) (j : Fin m) : (A.test i).geometry.epsilon j = eps j := (rooms i).1 j
  have epsPositive (j : Fin m) : 0 < eps j := angles 0 j ▸ (A.test 0).geometry.epsilon_positive j
  let cap (j : Fin m) : ℝ :=
    if j ∈ joins then eps j else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have capPositive (j : Fin m) : 0 < cap j := by
    dsimp only [cap]
    split
    · exact epsPositive j
    · exact lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (epsPositive j))) (extraPositive j)
  let Q : PacketRequest m n k b := { W with
    minimumSideWeight := max W.minimumSideWeight (side + 1)
    minimumSideWeight_positive := lt_max_of_lt_left W.minimumSideWeight_positive
    maximumJoinEpsilon := cap
    maximumJoinEpsilon_positive := capPositive
    jetOrder := max W.jetOrder W.taylorOrder
    ordinary := O₁ }
  have qb : Q.backstep = W.backstep := rfl
  have fitQ : ControlFit W Q := by
    refine ⟨le_max_left _ _, fun j => ?_, le_max_left _ _, le_rfl, le_rfl⟩
    change cap j ≤ _
    dsimp only [cap]
    split
    · next here => exact angles 0 j ▸ held 0 j here
    · exact (min_le_left _ _).trans (min_le_left _ _)
  let K := (2 + p) / 2
  have K2 : 2 < K := by dsimp only [K]; linarith
  have Kp : K < p := by dsimp only [K]; linarith
  have serve : WindowRaySamples V near Q history A O box :=
    serves Q ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fitQ.angle qb
  -- the served rooms inside the earlier ones, on a tail
  obtain ⟨N₃, index₃, B₃, E₃, hindex₃, L₃, T₃, angular₃, rates₃, inside₃, facts₃⟩ :=
    T.exists_inside_on_tail history0 serve forward far E lifts angles K2.le (Kp.le.trans high)
      (fun i => Kp.le.trans (powers i)) (joins := joins)
      (fun i => (add_le_add_left (rooms i).2.1.le 1).trans (le_max_right _ _))
      (fun j here => if_pos here)
      (fun j here => by
        change 2 * cap j ≤ eps j
        rw [show cap j = min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) from if_neg here]
        have h := (min_le_left (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)).trans
          (min_le_right (W.maximumJoinEpsilon j) (eps j / 2))
        linarith)
      (max 0 (max enter wait))
  have late₃ (q : ℕ) : q ≤ index₃ q := by rw [hindex₃ q]; omega
  have start₃ (i : ℕ) :
      (A.test (index₃ i)).geometry.commonStart + max 0 (max enter wait) ≤ (B₃.test i).geometry.commonStart :=
    (facts₃ i).2.1
  have ordinary₃ (i : ℕ) : (B₃.test i).ordinary.value = (O.reindex index₃).value i := by
    rw [T₃.ordinary i, (O.reindex index₃).test_value]
  have range₃ : PacketFamilyOrdinaryRange B₃ W.ordinary := by
    intro i sign j z here
    rw [ordinary₃ i]
    refine values (index₃ i) sign j z (inside₃ i sign j here) ?_
    have past : (B₃.test i).geometry.commonStart < z.re :=
      ((B₃.test i).geometry.common_start sign j).symm.trans_lt here.1
    have s := start₃ i
    linarith [le_max_left enter wait, le_max_right 0 (max enter wait)]
  have forward₃ := uniformForward_onPath (uniformClockFree_tail forward late₃) rates₃ (fun i => (facts₃ i).1)
    L₃.starts
  have tendsto₃ : Tendsto index₃ atTop atTop := tendsto_atTop_mono (fun q => (late₃ q : id q ≤ index₃ q)) tendsto_id
  have farA₃ : Tendsto (fun i => ((A.reindex index₃).test i).workingAnchor) atTop atTop := far.comp tendsto₃
  have far₃ : Tendsto (fun i => (B₃.test i).workingAnchor) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-R.backstep) farA₃)
    show ((A.reindex index₃).test i).workingAnchor + -R.backstep ≤ (B₃.test i).workingAnchor
    have h := L₃.starts i
    rw [((A.reindex index₃).test i).geometry_backstep, (B₃.test i).geometry_backstep] at h
    linarith [Q.backstep_positive]
  -- one answered request bounds the phases below the sides
  have carried₃ : V.carrier.Carries B₃ := V.carrier_carries.mpr
    ⟨T₃.rulesTo, fun i => (facts₃ i).2.2.1.trans_le (Kp.le.trans high), T₃.references,
      ordinaryTaylorAt_of_derivativeTaylor B₃ (le_max_right W.jetOrder W.taylorOrder) le_rfl⟩
  obtain ⟨phaseBound, U, farPhase, commonFar, phase⟩ := phaseAt B₃ angular₃ carried₃ E₃ fitQ (le_max_right _ _) range₃
  -- on a tail the far threshold of the phase holds from the cut on
  obtain ⟨Nr, readyPhase⟩ := forward₃ farPhase commonFar.clockFree commonFar.expressions Q.backstep (by linarith)
  let B₃' := B₃.reindex fun q => q + Nr
  have forward₃' : B₃'.UniformClockFreeThresholds := uniformClockFree_tail forward₃ fun q => Nat.le_add_right q Nr
  have far₃' : Tendsto (fun i => (B₃'.test i).workingAnchor) atTop atTop := far₃.comp (tendsto_add_atTop_nat Nr)
  let E₃' : ∀ i, PacketFlagEvaluation C (B₃'.test i) := fun i => E₃ (i + Nr)
  -- the sides move below the earlier sides, one unit after the common start
  let power := (2 + K) / 2
  have power2 : 2 < power := by dsimp only [power]; linarith
  have powerK : power < K := by dsimp only [power, K]; linarith
  obtain ⟨⟨side₃, _⟩, _, rooms₃⟩ := id angular₃
  let c := max (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨N₄, _, B₄, E₄, _, angular₄, parameters, read₄, widths, facts₄, below, _⟩ :=
    loweredSideRooms_on_tail B₃' forward₃' far₃' E₃' capPositive (fun i j => congrFun (facts₃ (i + Nr)).2.2.2 j)
      (w := side₃) (c := c) (K := power) (κ := K - power)
      (fun i => (rooms₃ (i + Nr)).2.1.le) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) power2.le (sub_nonneg.mpr powerK.le)
      (fun i => by rw [add_sub_cancel]; exact (facts₃ (i + Nr)).2.2.1.ge) 0
  have below₄ := below (sub_pos.mpr powerK)
  have start₄ (i : ℕ) : (B₃.test (i + N₄ + Nr)).geometry.commonStart ≤ (B₄.test i).geometry.commonStart := by
    have e : (B₄.test i).geometry.commonStart = (B₃.test (i + N₄ + Nr)).geometry.commonStart + 1 :=
      (facts₄ i).2.2.2.1
    rw [e]
    linarith
  let A₄ := ((A.reindex index₃).reindex fun q => q + Nr).reindex fun q => q + N₄
  let E₄' : ∀ i, PacketFlagEvaluation C (A₄.test i) := fun i => E (index₃ (i + N₄ + Nr))
  have L₃' : LaterTests joins A₄ E₄' (B₃'.reindex fun q => q + N₄) (fun i => E₃ (i + N₄ + Nr))
      (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3) :=
    (L₃.reindexTail Nr).reindexTail N₄
  have path₄ (i : ℕ) : (B₄.test i).path = (A₄.test i).path := (facts₄ i).1.trans (facts₃ (i + N₄ + Nr)).1
  have L₄ : LaterTests joins A₄ E₄' B₄ E₄ (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3 + 1) := by
    refine ⟨fun i => concatenatePath (L₃'.path i) ?_, fun i => (L₃'.starts i).trans (start₄ i), fun i => ?_,
      fun i => ?_, fun i j here => ?_, fun i sign j here u late => ?_⟩
    · unfold SamePacketPath
      rw [(facts₄ i).1, (facts₄ i).2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have h : (B₃'.test (i + N₄)).workingAnchor ≤ (A₄.test i).workingAnchor +
          (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3) := L₃'.anchors i
      rw [(facts₄ i).2.2.1]
      linarith
    · exact (facts₄ i).2.2.2.2.1.trans (L₃'.lifts i)
    · exact (congrFun (facts₄ i).2.2.2.2.2.1 j).trans (L₃'.angles i j here)
    · exact ((facts₄ i).2.2.2.2.2.2 sign j u late).trans (L₃'.contours i sign j here u ((start₄ i).trans_lt late))
  -- one backstep of the request after which the phase bound holds
  obtain ⟨B₅, E₅, L₅, angular₅, read₅, facts₅⟩ := L₄.cut angular₄ W.backstep W.backstep_positive.le
  have start₅ (i : ℕ) :
      (B₃.test (i + N₄ + Nr)).geometry.commonStart + W.backstep ≤ (B₅.test i).geometry.commonStart := by
    rw [(facts₅ i).2.2.start]
    linarith [start₄ i]
  have inside₅ (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B₅.test i).geometry.room sign j).domain ⊆ ((B₃'.test (i + N₄)).geometry.room sign j).belowSide :=
    (read₅.domains i sign j).trans (below₄ i sign j)
  have path₅₃ (i : ℕ) : (B₅.test i).path = (B₃.test (i + N₄ + Nr)).path := (facts₅ i).2.2.path.trans (facts₄ i).1
  have path₅ (i : ℕ) : (B₅.test i).path = (A.test (index₃ (i + N₄ + Nr))).path :=
    (path₅₃ i).trans (facts₃ (i + N₄ + Nr)).1
  have read₃₅ := read₄.trans read₅
  have phase₅ : UniformHorizontalPhase B₅ := by
    refine ⟨phaseBound, U, fun i sign j z here late => ?_⟩
    have past : (B₅.test i).geometry.commonStart < z.re :=
      ((B₅.test i).geometry.common_start sign j).symm.trans_lt here.1
    have after := (start₅ i).trans_lt past
    have cut : (B₃.test (i + N₄ + Nr)).geometry.commonStart =
        (B₃.test (i + N₄ + Nr)).workingAnchor - W.backstep := (B₃.test (i + N₄ + Nr)).geometry_backstep
    have paid := reading.backstep_positive
    have localLog : (fun w => (((B₅.test i).geometry.determination sign j).logarithm j w).im)
        =ᶠ[𝓝 z] (fun w => (((B₃.test (i + N₄ + Nr)).geometry.determination sign j).logarithm j w).im) := by
      filter_upwards [((B₅.test i).geometry.room sign j).isOpen_domain.mem_nhds here] with w hw
      exact congrArg Complex.im (read₃₅.logarithm i sign j w hw)
    rw [localLog.fderiv_eq (𝕜 := ℝ), path₅₃ i]
    exact phase (i + N₄ + Nr) sign j z (inside₅ i sign j here) (by linarith) late.le
      (readyPhase (i + N₄ + Nr) (Nat.le_add_left _ _) z.re (by linarith [W.backstep_positive]))
  have ordinary₅ (i : ℕ) : (B₅.test i).ordinary = (O.reindex fun i => index₃ (i + N₄ + Nr)).test Q.jetOrder i :=
    (facts₅ i).2.2.ordinary.trans ((facts₄ i).2.1.trans (T₃.ordinary (i + N₄ + Nr)))
  have ordinaryValue (i : ℕ) : (B₅.test i).ordinary.value = (B₃.test (i + N₄ + Nr)).ordinary.value :=
    congrArg OrdinaryTest.value ((facts₅ i).2.2.ordinary.trans (facts₄ i).2.1)
  have range₅ : PacketFamilyOrdinaryRange B₅ W.ordinary := by
    intro i sign j z here
    rw [ordinaryValue i]
    exact range₃ (i + N₄ + Nr) sign j z (inside₅ i sign j here).1
  -- the tests at the request
  let read := testsAtControls W B₅ range₅
  let B : ControlledPacketTests F b W ℕ := fullRoomWeakenFamily read fitQ.refines read.commonBound le_rfl
  let seed (i : ℕ) : PacketFlagEvaluation C (B.test i) := weakenFlag (flagAtControls W (range₅ i) (E₅ i)) fitQ.refines
  have domains (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((B₅.test i).geometry.room sign j).domain :=
    fun _ here => (read.test i).weaken_domain_subset fitQ.refines here
  have start (i : ℕ) : (B.test i).geometry.commonStart = (B₅.test i).geometry.commonStart :=
    (B₅.test i).geometry_backstep.symm
  have startA (i : ℕ) : (A.test (index₃ (i + N₄ + Nr))).geometry.commonStart + max 0 (max enter wait) ≤
      (B.test i).geometry.commonStart := by
    rw [start i]
    linarith [start₃ (i + N₄ + Nr), start₅ i, W.backstep_positive]
  have firstStart (i : ℕ) : (A.test (index₃ (i + N₄ + Nr))).geometry.commonStart ≤ (B.test i).geometry.commonStart :=
    (le_add_of_nonneg_right (le_max_left _ _)).trans (startA i)
  have L : LaterTests joins A₄ E₄' B seed
      (max (max 0 (max enter wait)) 0 + history + Q.backstep + 3 + 1 + W.backstep) :=
    ⟨L₅.path, firstStart, L₅.anchors, L₅.lifts, L₅.angles,
      fun i sign j here u late => L₅.contours i sign j here u ((start i).symm.trans_lt late)⟩
  have epsB (i : ℕ) (j : Fin m) : (B₅.test i).geometry.epsilon j =
      if j ∈ joins then (A.test (index₃ (i + N₄ + Nr))).geometry.epsilon j
      else min (min (W.maximumJoinEpsilon j) ((A.test (index₃ (i + N₄ + Nr))).geometry.epsilon j / 2))
        (extra j) := by
    have served : (B₅.test i).geometry.epsilon j = cap j :=
      congrFun ((facts₅ i).2.2.epsilon.trans ((facts₄ i).2.2.2.2.2.1.trans (facts₃ (i + N₄ + Nr)).2.2.2)) j
    rw [served, angles (index₃ (i + N₄ + Nr)) j]
  have weightB (i : ℕ) : max W.minimumSideWeight ((A.test (index₃ (i + N₄ + Nr))).geometry.sideWeight + 1) ≤
      (B₅.test i).geometry.sideWeight := by
    rw [(facts₅ i).2.2.sideWeight, (parameters i).1, (rooms (index₃ (i + N₄ + Nr))).2.1]
    have guard := (B₃.test 0).side_weight_guard
    rw [(rooms₃ 0).2.1] at guard
    exact guard
  have m0 : max (max 0 (max enter wait)) 0 = max 0 (max enter wait) := max_eq_left (le_max_left _ _)
  refine ⟨N₄ + Nr + N₃, fun i => index₃ (i + N₄ + Nr), B, seed, fun q => ?_,
    ⟨L.of_delay_le (by rw [m0, qb]; linarith), ?_, ?_, ?_, ?_, ?_, path₅, fun i => ?_,
      fun i => (facts₅ i).2.2.sidePower.trans (parameters i).2, fun i sign j => ?_, fun i sign j here z hz => ?_⟩,
    fun i => (add_le_add le_rfl ((le_max_right enter wait).trans (le_max_right _ _))).trans (startA i),
    fun i => ⟨fun j => epsB i j, weightB i⟩⟩
  · show index₃ (q + N₄ + Nr) = q + (N₄ + Nr + N₃)
    rw [hindex₃]
    omega
  · refine (T.reindex fun i => index₃ (i + N₄ + Nr)).of_later path₅ (fun i => ?_) (fun i => ?_)
    · change (B₅.test i).ordinary.weaken (le_max_left W.jetOrder W.taylorOrder) = _
      rw [ordinary₅ i]
      exact (O.reindex fun i => index₃ (i + N₄ + Nr)).test_weaken _ i
    · have h := firstStart i
      have c₁ := (A.test (index₃ (i + N₄ + Nr))).geometry_backstep
      have c₂ := (B.test i).geometry_backstep
      show (A.test (index₃ (i + N₄ + Nr))).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep
      linarith
  · obtain ⟨q, paid, inside⟩ := testsAtControls_angular range₅ angular₅
    exact ⟨q, fitQ.side.trans paid, fun i => (inside i).weaken fitQ.refines⟩
  · exact ordinaryTaylorOnFittedCut read fitQ.refines (le_max_right _ _)
  · change ∀ e ∈ B₅.threshold.comparisons, RateGapExpression e.1
    rw [read₃₅.threshold]
    exact rates₃
  · exact uniformHorizontalPhase_of_restriction phase₅ domains (fun _ => rfl) (fun _ _ _ _ _ => rfl)
  · have h := firstStart i
    rw [(A.test (index₃ (i + N₄ + Nr))).geometry_backstep, (B.test i).geometry_backstep] at h
    show (A.test (index₃ (i + N₄ + Nr))).workingAnchor ≤ (B.test i).workingAnchor
    linarith
  · exact (domains i sign j).trans ((inside₅ i sign j).trans (fun _ h => inside₃ (i + N₄ + Nr) sign j h.1))
  · have here₅ := domains i sign j hz.1
    have past₅ : (B₅.test i).geometry.commonStart < z.re :=
      ((B₅.test i).geometry.common_start sign j).symm.trans_lt here₅.1
    have past₄ : (B₄.test i).geometry.commonStart < z.re := by
      rw [(facts₅ i).2.2.start] at past₅
      linarith [W.backstep_positive]
    have pastA : (A₄.test i).geometry.commonStart < z.re := (L₄.starts i).trans_lt past₄
    refine ⟨inside₃ (i + N₄ + Nr) sign j (inside₅ i sign j here₅).1, ?_⟩
    have margin : |signedHeight sign z - ((B₅.test i).geometry.room sign j).good z.re| <
      ((B₅.test i).geometry.room sign j).collarWidth z.re := hz.2
    rw [L₅.contours i sign j here z.re past₅, congrFun ((facts₅ i).2.2.rooms sign j).2.2.2.2.1 z.re,
      (widths i sign j z.re past₄).2, L₄.angles i j here, path₄ i] at margin
    have bounded : (A₄.test i).geometry.constant ≤ A.commonBound := A.geometry_bound (index₃ (i + N₄ + Nr))
    exact margin.trans_le (width_le_collarWidth _ sign j pastA (by
      linarith [A.commonBound_positive,
        le_max_left (2 * A.commonBound) (max (2 * B₃.commonBound) (max 512 (96 * Real.exp 1)))]))


set_option maxHeartbeats 6000000 in
/-- At the selected request, advance the bounded strips on a tail,
keeping the retained joins and a bound for the horizontal phase. -/
theorem WindowTrackedPath.later_on_tail_of_class (T : WindowTrackedPath V near A O box)
    {O₁ : OrdinaryRoom n b} {history : ℝ} (history0 : 0 ≤ history)
    (serves : ∀ Q : PacketRequest m n k b,
      ({ W with jetOrder := max W.jetOrder W.taylorOrder, ordinary := O₁ } :
        PacketRequest m n k b).SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → Q.backstep = W.backstep → WindowRaySamples V near Q history A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (angular : A.InAngularRooms) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {p : ℝ} (large : 2 < p)
    (high : p ≤ V.power)
    (powers : ∀ i, p ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)} (shorter : R.backstep < W.backstep)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j ≤ W.maximumJoinEpsilon j)
    (extra : Fin m → ℝ) (extraPositive : ∀ j, 0 < extra j)
    {growth : PacketRequest m n k b → ℝ}
    (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    (word : [] ∈ (P.working a).derivatives) (fit : ControlFit (P.working a) W)
    (room : W.ordinary.larger ⊆ (P.working a).ordinary.larger) {enter : ℝ}
    (values : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      (A.test i).geometry.commonStart + enter ≤ z.re → O.value i z ∈ W.ordinary.larger) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ)
        (seed : ∀ i, PacketFlagEvaluation C (B.test i)), (∀ q, index q = q + N) ∧
        LaterWindowTracked V near (O.reindex index) box joins (A.reindex index) (fun i => E (index i))
          (max 0 (max enter wait) + history + 2 * W.backstep + 4)
          ((2 + (2 + p) / 2) / 2) B seed ∧
        (∀ i, (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart) ∧
        ∀ i, (∀ j, (B.test i).geometry.epsilon j = if j ∈ joins then (A.test (index i)).geometry.epsilon j
            else min (min (W.maximumJoinEpsilon j) ((A.test (index i)).geometry.epsilon j / 2)) (extra j)) ∧
          max W.minimumSideWeight ((A.test (index i)).geometry.sideWeight + 1) ≤ (B.test i).geometry.sideWeight := by
  refine T.later_on_tail_of_class_with_phase history0 serves forward far angular E lifts large high powers shorter held
    extra extraPositive (P.working a) (fun D rooms carried seed refines order range => ?_) values wait
  exact horizontalPhase_belowSide P a word D rooms carried seed (fit.trans refines)
    (fit.taylor.trans order) (fun i sign j z here => room (range i sign j z here))

#print axioms WindowTrackedPath.exists_inside_on_tail
#print axioms WindowTrackedPath.later_on_tail_of_class_with_phase
#print axioms WindowTrackedPath.later_on_tail_of_class

end Hilbert16.CleanRoom.JointGrowth
