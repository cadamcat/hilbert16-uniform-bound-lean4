import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawLaterContours
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Later bounded strip tests inside the earlier rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R W : PacketRequest m n k b}

variable {V : ServedChart C} {near : Set (ComplexSpace n)} {A : ControlledPacketTests F b R ℕ} {O : StripTests n b ℕ}
  {box : Set (ComplexSpace n)}

set_option maxHeartbeats 2000000 in
/-- Tracked tests are served at a request with a larger side weight and a longer backstep, whose join ceilings are the
old angles at the retained joins and at most half of them at the others. The later rooms lie inside the earlier ones.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem WindowTrackedPath.exists_inside (S : RoomService V near) (anchors : PacketRegimeWitness C₀) (T : WindowTrackedPath V near A O box)
    (forward : A.UniformClockFreeThresholds) (E : ∀ i, PacketFlagEvaluation C (A.test i))
    (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog) {eps : Fin m → ℝ}
    (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j) {K : ℝ} (low : 2 ≤ K) (high : K ≤ V.power)
    (powers : ∀ i, K ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)} (shorter : R.backstep < W.backstep)
    (within : box ⊆ W.ordinary.larger) (margin : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ W.minimumSideWeight)
    (held : ∀ j ∈ joins, W.maximumJoinEpsilon j = eps j) (halved : ∀ j, j ∉ joins → 2 * W.maximumJoinEpsilon j ≤ eps j)
    {jets : ℕ} {side lead : ℝ} (lead0 : 0 ≤ lead)
    (window : WindowServesStartsAt V.chart V.mark V.order V.power near jets W side lead)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) (wait : ℝ) :
    ∃ (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)) (delay : ℝ),
      LaterTests joins A E B seed delay ∧ WindowTrackedPath V near B O box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain) ∧
      ∀ i, (B.test i).path = (A.test i).path ∧ (A.test i).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon := by
  have same : SameFrame C C := ⟨rfl, rfl, rfl, rfl⟩
  have epsPositive (j : Fin m) : 0 < eps j := angles 0 j ▸ (A.test 0).geometry.epsilon_positive j
  obtain ⟨history, far, history0, common, serve⟩ := T.serve S anchors shorter within lead0 window backgrounds
  obtain ⟨c₀, _, ready⟩ := commonFar_after_delay forward common
  -- the lower ends lie a history after the delay of the threshold
  let gap := max c₀ (max wait 0) + history + 1
  have delay0 : 0 ≤ max c₀ (max wait 0) := (le_max_right wait 0).trans (le_max_right _ _)
  have delayLe : c₀ ≤ max c₀ (max wait 0) := le_max_left _ _
  have gapPositive : 0 ≤ gap := by dsimp only [gap]; linarith
  let lower (i : ℕ) := (A.test i).geometry.commonStart + gap
  obtain ⟨B₁, E₁, T₁, ⟨⟨roomSide, eps₁⟩, paid, rooms₁⟩, _, rates₁, facts₁⟩ := serve (κ := ℕ) id lower (fun i => lower i + 1)
    (fun i => by
      show (A.test i).workingAnchor - R.backstep < lower i - history
      rw [← (A.test i).geometry_backstep]
      dsimp only [lower, gap]
      linarith)
    (fun i => lt_add_one _)
    (fun i => ready i _ (by dsimp only [lower, gap]; linarith))
    (fun i => ready i _ (by dsimp only [lower, gap]; linarith))
  have start₁ (i : ℕ) : (A.test i).geometry.commonStart + gap ≤ (B₁.test i).geometry.commonStart := (facts₁ i).2.1
  have path₁ (i : ℕ) : (B₁.test i).path = (A.test i).path := (facts₁ i).1
  have forward₁ := uniformForward_onPath forward rates₁ path₁
    (fun i => (le_add_of_nonneg_right gapPositive).trans (start₁ i))
  let c := max (2 * A.commonBound) (max (2 * B₁.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨power, delay₂, B₂, E₂, enough, one, angular₂, parameters, read₂, widths, facts₂, _, _⟩ :=
    loweredSideRooms_after_common_delay B₁ forward₁ E₁ W.maximumJoinEpsilon_positive
      (fun i j => congrFun (facts₁ i).2.2.2.1 j) (w := roomSide) (c := c) (K := K) (κ := 0) (fun i => (rooms₁ i).2.1.le)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) low le_rfl
      (fun i => by rw [add_zero, (facts₁ i).2.2.2.2.1]; exact high) A.bufferBound
  have path₂ (i : ℕ) : (B₂.test i).path = (A.test i).path := (facts₂ i).1.trans (path₁ i)
  have start₂ (i : ℕ) : (A.test i).geometry.commonStart + gap ≤ (B₂.test i).geometry.commonStart := by
    rw [(facts₂ i).2.2.2.1]
    linarith [start₁ i]
  have eps₂ (i : ℕ) : (B₂.test i).geometry.epsilon = W.maximumJoinEpsilon :=
    (facts₂ i).2.2.2.2.2.1.trans (facts₁ i).2.2.2.1
  have L₀ : LaterTests ∅ A E B₂ E₂ (gap + 1 + W.backstep + delay₂) := by
    refine ⟨fun i => ?_, fun i => (le_add_of_nonneg_right gapPositive).trans (start₂ i), fun i => ?_, fun i => ?_,
      fun _ j none => absurd none (Finset.notMem_empty j), fun _ _ j none => absurd none (Finset.notMem_empty j)⟩
    · unfold SamePacketPath
      rw [path₂ i, (facts₂ i).2.1, T.ordinary i, T₁.ordinary i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, (O.test_value _ _).trans (O.test_value _ _).symm⟩
    · have before : (B₁.test i).geometry.commonStart < lower i + 1 := (facts₁ i).2.2.1
      rw [(B₁.test i).geometry_backstep] at before
      dsimp only [lower] at before
      rw [(A.test i).geometry_backstep] at before
      rw [(facts₂ i).2.2.1]
      linarith [R.backstep_positive]
    · rw [(facts₂ i).2.2.2.2.1, (facts₁ i).2.2.2.2.2, lifts i, path₁ i]
  have sideMargin (i : ℕ) : (A.test i).geometry.sideWeight + 1 ≤ (B₂.test i).geometry.sideWeight := by
    rw [(parameters i).1]
    exact (margin i).trans paid
  have power₂ (i : ℕ) : (B₂.test i).geometry.sidePower ≤ (A.test i).geometry.sidePower :=
    (parameters i).2.trans_le (powers i)
  have constant (i : ℕ) : 2 * (A.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num)).trans (le_max_left _ _)
  have before (i : ℕ) {u : ℝ} (late : (B₂.test i).geometry.commonStart < u) : (A.test i).geometry.commonStart < u :=
    ((le_add_of_nonneg_right gapPositive).trans (start₂ i)).trans_lt late
  have width : ∀ i sign j u, (B₂.test i).geometry.commonStart < u →
      2 * ((B₂.test i).geometry.room sign j).sideWidth u ≤ ((A.test i).geometry.room sign j).sideWidth u := by
    intro i sign j u late
    rw [(widths i sign j u late).1, path₂ i]
    exact twice_width_le_sideWidth _ sign j (before i late) (constant i) ((A.buffer_bound i).trans enough)
  have collar : ∀ i sign j, j ∈ joins → ∀ u, (B₂.test i).geometry.commonStart < u →
      ((B₂.test i).geometry.room sign j).collarWidth u ≤ ((A.test i).geometry.room sign j).collarWidth u := by
    intro i sign j here u late
    rw [(widths i sign j u late).2, eps₂ i, held j here, path₂ i, ← angles i j]
    exact width_le_collarWidth _ sign j (before i late) (by linarith [constant i, (A.test i).geometry.constant_positive])
  obtain ⟨B₃, E₃, d₃, positive₃, L₃, angular₃, read₃, facts₃⟩ := L₀.exists_contours (joins := joins) same angular₂ forward
    sideMargin power₂ width (fun i j => by
      rw [eps₂ i, angles i j]
      by_cases here : j ∈ joins
      · exact (held j here).le
      · linarith [halved j here, W.maximumJoinEpsilon_positive j])
    (fun i j here => by rw [eps₂ i, angles i j]; exact held j here)
  have later₃ (i : ℕ) {u : ℝ} (late : (B₃.test i).geometry.commonStart < u) : (B₂.test i).geometry.commonStart < u := by
    rw [(facts₃ i).2.2.start] at late
    linarith
  obtain ⟨B, seed, delay, L, angular, readB, inside, facts, kept⟩ := L₃.exists_cut_inside same angular₃ forward
    (fun i => (sideMargin i).trans_eq (facts₃ i).2.2.sideWeight.symm)
    (fun i => (facts₃ i).2.2.sidePower.trans_le (power₂ i))
    (fun i sign j u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.2 u]
      exact width i sign j u (later₃ i late))
    (fun i sign j here u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.1 u]
      exact collar i sign j here u (later₃ i late))
    (fun i j here => by rw [(facts₃ i).2.2.epsilon, eps₂ i, angles i j]; exact halved j here)
  have path (i : ℕ) : (B.test i).path = (A.test i).path :=
    (kept i).2.1.trans ((facts₃ i).2.2.path.trans (path₂ i))
  have start (i : ℕ) : (A.test i).geometry.commonStart + gap ≤ (B.test i).geometry.commonStart := by
    refine (start₂ i).trans ?_
    have first : (B₂.test i).geometry.commonStart ≤ (B₃.test i).geometry.commonStart := by
      rw [(facts₃ i).2.2.start]
      linarith
    refine first.trans ?_
    rw [(B₃.test i).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub_right (facts i).2.1 _
  refine ⟨B, seed, delay, L, T.of_later path (fun i => ?_) (fun i => ?_), angular, ?_, inside, fun i => ⟨path i, ?_, ?_, ?_⟩⟩
  · exact (kept i).2.2.trans ((facts₃ i).2.2.ordinary.trans ((facts₂ i).2.1.trans (T₁.ordinary i)))
  · rw [← (A.test i).geometry_backstep, ← (B.test i).geometry_backstep]
    exact (le_add_of_nonneg_right gapPositive).trans (start i)
  · have names := (read₂.trans (read₃.trans readB)).threshold
    unfold CommonFar at rates₁ ⊢
    rw [names]
    exact rates₁
  · have waitLe : wait ≤ gap := by
      dsimp only [gap]
      linarith [le_max_left wait 0, le_max_right c₀ (max wait 0)]
    linarith [start i]
  · exact (kept i).1.trans ((facts₃ i).2.2.sidePower.trans (parameters i).2)
  · exact (facts i).2.2.2.1.trans ((facts₃ i).2.2.epsilon.trans (eps₂ i))

#print axioms WindowTrackedPath.exists_inside

end Hilbert16.CleanRoom.JointGrowth
