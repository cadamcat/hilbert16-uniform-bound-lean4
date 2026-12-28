import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometrySeeds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SingleFreeControlledWitness
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Pending.FirstLower
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.FlagContours.Slice
import Hilbert16.RequestRooms.AngularRooms
/-! # Working angular rooms for the single exponential logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

private def capUpper {sign : Bool} (B : BandRoom sign) (continuousWidth : Continuous B.sideWidth) :
    BandRoom sign :=
  { B with
    upper := fun u => min (B.upper u) (B.side u + 2 * B.sideWidth u)
    continuous_upper := B.continuous_upper.min (B.continuous_side.add (continuous_const.mul continuousWidth))
    ordered := fun u hu => by
      obtain ⟨hl, hm, hh⟩ := B.ordered u hu
      exact ⟨hl, hm, lt_min hh (by linarith [B.side_positive u hu])⟩ }

private theorem capUpper_domain {sign : Bool} (B : BandRoom sign) (continuousWidth : Continuous B.sideWidth) :
    (capUpper B continuousWidth).domain ⊆ B.domain :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩

private def capSingleUpper {i : ℕ} (G : AngularGeometry (singleFreePath i))
    (width : ∀ sign j, Continuous (G.room sign j).sideWidth) : AngularGeometry (singleFreePath i) :=
  let room := fun sign j => capUpper (G.room sign j) (width sign j)
  have sub : ∀ sign j, (room sign j).domain ⊆ (G.room sign j).domain :=
    fun sign j => capUpper_domain (G.room sign j) (width sign j)
  { G with
    room := room
    domain_inside := fun sign j => (sub sign j).trans (G.domain_inside sign j)
    path_domain := fun sign j => (sub sign j).trans (G.path_domain sign j)
    angular_width := fun sign j z hz => G.angular_width sign j z (sub sign j hz)
    angular_real := fun sign j l z jl hz => G.angular_real sign j l z jl (sub sign j hz)
    angular_imaginary := fun sign j l z jl hz => G.angular_imaginary sign j l z jl (sub sign j hz)
    angular_gap := fun sign j l l' z jl ll hz => G.angular_gap sign j l l' z jl ll (sub sign j hz)
    angular_speed := fun sign j l z jl hz => G.angular_speed sign j l z jl (sub sign j hz)
    vertical_real_speed := fun sign j l z jl hz => G.vertical_real_speed sign j l z jl (sub sign j hz)
    horizontal_phase := fun sign j => by
      obtain ⟨c, U, h⟩ := G.horizontal_phase sign j
      exact ⟨c, U, fun z hz => h z (sub sign j hz)⟩
    free_path_jets := fun sign j l r z jl hr hz => G.free_path_jets sign j l r z jl hr (sub sign j hz)
    side_approximation := fun sign j z hz => G.side_approximation sign j z (sub sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z ⟨sub sign j hz.1, hz.2⟩
    retained_buffer := fun sign j l z jl hz => G.retained_buffer sign j l z jl (sub sign j hz)
    side_buffer := fun sign j z hz => G.side_buffer sign j z ⟨sub sign j hz.1, hz.2⟩
    later_ratio := fun sign j l l' z jl ll hz => G.later_ratio sign j l l' z jl ll ⟨sub sign j hz.1, hz.2⟩
    later_join_cost := fun sign j l z jl hz => G.later_join_cost sign j l z jl ⟨sub sign j hz.1, hz.2⟩
    exceptional_speed_bound := fun _ j hj => False.elim (by omega)
    inward_positive := fun sign j z hz => G.inward_positive sign j z (sub sign j hz)
    inward_buffer := fun sign j z hz => G.inward_buffer sign j z (sub sign j hz)
    entering_overlap := fun _ j hj => False.elim (by omega)
    fringe_overlap := fun _ j hj => False.elim (by omega)
    root_ray := fun j zero sign u hu => by
      obtain ⟨start, lower, upper⟩ := G.root_ray j zero sign u hu
      refine ⟨start, lower, lt_min upper ?_⟩
      simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero]
      have good := ((G.room sign j).collar_small u hu).1
      have side := ((G.room sign j).ordered u hu).2.1
      linarith [(G.room sign j).collar_positive u hu, (G.room sign j).side_positive u hu] }

/-- The source contour construction with its exact widths gives a controlled singleton in
the working request's rooms on one path, starting after any prescribed real column. The
exterior upper edge is capped while retaining the side, the actual band below it, and the
good contour. Source: `02-flags.tex:348–350,581–634`, `03-separation.tex:91–112`,
`04-calculus.tex:36–39,46–57,795–812`. -/
theorem singleFreeSourceRoomsAfter {b : Space 0} (R : PacketRequest 1 0 1 b)
    (smallJoin : ∀ j, R.maximumJoinEpsilon j ≤ 1 / 2) :
    ∃ i : ℕ, ∀ L : ℝ, ∃ (G : AngularGeometry (singleFreePath i))
      (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (weight : R.minimumSideWeight ≤ G.sideWeight)
      (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j),
      (singleFreeConstantTest R G order weight join).InAngularRoomsAt ⟨G.sideWeight, G.epsilon⟩ ∧
      (∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0) ∧
      (∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1) ∧ L < G.commonStart := by
  obtain ⟨i, H, _, _⟩ := single_band_compatibility_nonvacuity (R.jetOrder + R.taylorOrder)
  refine ⟨i, fun L => ?_⟩
  let ε := R.maximumJoinEpsilon
  obtain ⟨positive, half, leJoin⟩ := posMin_spec R.maximumJoinEpsilon_positive
  let weight := max R.minimumSideWeight (dominanceWeight singleFreeSignature)
  have hw : 2 ≤ weight := (dominanceWeight_ge _).trans (le_max_right _ _)
  obtain ⟨s, regime⟩ := eventually_atTop.mp
    (eventually_regime H (w := weight) H.constant_positive.le (by linarith) positive H.polylogPower)
  let s₀ := max (max s ((i : ℝ) + 2)) L
  let T : Setup H := {
    C := H.constant, Pw := H.polylogPower, w := weight, K := 2, ε := ε, εmin := posMin ε, S0 := s₀
    hC := le_rfl, hP := le_rfl, hw := le_rfl, hwt := hw, hK2 := le_rfl, hK4 := by norm_num
    hεmin := positive, hεh := half, hε := fun j => ⟨leJoin j, smallJoin j⟩, hS0 := (le_max_right _ _).trans (le_max_left _ _)
    regime := fun u hu => regime u (((le_max_left _ _).trans (le_max_left _ _)).trans hu.le) }
  have compatible : Hilbert16.FlagContours.BandCompatible H T.S0 := fun _ j h _ _ => by omega
  let s₁ := max (max T.S0 (singleFreePath i).start) (Real.log T.Cg) + 1
  have after : T.S0 < s₁ := by
    dsimp [s₁]
    linarith [(le_max_left T.S0 (singleFreePath i).start).trans
      (le_max_left (max T.S0 (singleFreePath i).start) (Real.log T.Cg))]
  have pathStart : (singleFreePath i).start ≤ s₁ := by
    dsimp [s₁]
    linarith [(le_max_right T.S0 (singleFreePath i).start).trans
      (le_max_left (max T.S0 (singleFreePath i).start) (Real.log T.Cg))]
  have dom : ∀ r j, 0 < singleFreeSignature.coefficient r j →
      (∀ l, l < j → singleFreeSignature.coefficient r l = 0) →
        2 + (∑ l, |singleFreeSignature.coefficient r l|) / singleFreeSignature.coefficient r j ≤ T.w := by
    intro r j positive _
    exact (dominanceWeight_dom singleFreeSignature r j positive).trans (le_max_right _ _)
  let E := requestError H H.constant H.polylogPower H.constant_positive.le
  have errors : ErrorControl T E := {
    angular := fun u _ => by
      change H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower (singleFreePath i) u
      linarith [(H.exceptional_error 8).nonnegative u, gapSum_nonneg H.constant H.polylogPower (singleFreePath i) u]
    exceptional := fun u _ => by
      change (H.exceptional_error 8).value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower (singleFreePath i) u
      linarith [H.error.nonnegative u, gapSum_nonneg H.constant H.polylogPower (singleFreePath i) u]
    ratio := fun _ _ j k jk => False.elim (by omega) }
  let G₀ := T.geometry compatible after pathStart dom E errors
  have Cg_pos : 0 < T.Cg := by linarith [T.Cg_ge4]
  have scaleRate (j : Fin 1) (u : ℝ) : (singleFreePath i).rate j u = Real.exp u := by
    simp [FreePath.rate, singleFreePath]
  have swContinuous (sign : Bool) (j : Fin 1) : Continuous (G₀.room sign j).sideWidth := by
    change Continuous (T.sw j)
    have same : T.sw j = fun u => 1 / (T.Cg * Real.exp u * (1 + Real.exp u) ^ 8) := by
      funext u
      rw [Setup.sw, scaleRate]
      rfl
    rw [same]
    apply continuous_const.div
    · fun_prop
    · intro u
      exact ne_of_gt (by positivity)
  let G := capSingleUpper G₀ swContinuous
  refine ⟨G, le_rfl, le_max_left _ _, fun _ => le_rfl,
    ⟨fun _ => rfl, rfl, ?_, by change (2 : ℝ) + 2 ≤ 8; norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro sign j u hu
    refine ⟨min_le_right _ _, ?_⟩
    change T.sw j u ≤ 2 / (T.Cg * (singleFreePath i).rate j u *
      (1 + (singleFreePath i).referenceLog j u) ^ 8)
    rw [Setup.sw]
    apply div_le_div_of_nonneg_right (by norm_num)
    rw [scaleRate]
    change 0 ≤ T.Cg * Real.exp u * (1 + Real.exp u) ^ 8
    positivity
  · intro sign j hj u hu
    change -(1 / (singleFreePath i).rate j u) ≤ frz (T.lowerF sign j) s₁ u
    change max (singleFreePath i).anchor s₁ + R.backstep + 1 - R.backstep < u at hu
    have past : s₁ < u := by linarith [le_max_right (singleFreePath i).anchor s₁]
    rw [frz_of_le past.le, Setup.lowerF, dite_eq_left hj]
    have bound := (T.good_bounds sign j (after.trans past)).2
    rw [show 2 / (singleFreePath i).rate j u = 2 * (1 / (singleFreePath i).rate j u) by ring] at bound
    have nonnegative : 0 ≤ 1 / (singleFreePath i).rate j u := by rw [scaleRate]; positivity
    linarith
  · intros
    rfl
  · intro sign j z hz
    have oldRoom := capUpper_domain (G₀.room sign j) (swContinuous sign j) hz
    have late : s₁ < z.re := hz.1
    have far : Real.log T.Cg < z.re := by
      have start : Real.log T.Cg < s₁ := by
        dsimp [s₁]
        linarith [le_max_right (max T.S0 (singleFreePath i).start) (Real.log T.Cg)]
      exact start.trans late
    have wide := G₀.angular_width sign j z oldRoom
    apply wide.trans_lt
    change T.Cg / (singleFreePath i).rate j z.re < 1
    rw [scaleRate, div_lt_one (Real.exp_pos _), ← Real.exp_log Cg_pos]
    exact Real.exp_lt_exp.mpr far
  · change L < s₁
    have floor : L ≤ T.S0 := le_max_right _ _
    dsimp [s₁]
    linarith [le_max_left T.S0 (singleFreePath i).start,
      le_max_left (max T.S0 (singleFreePath i).start) (Real.log T.Cg)]

/-- The source contour construction with its exact widths gives a controlled singleton in
the working request's rooms. The exterior upper edge is capped while retaining the side,
the actual band below it, and the good contour. Source: `02-flags.tex:581–634`,
`03-separation.tex:91–112`, `04-calculus.tex:46–57,795–812`. -/
theorem singleFreeSourceRooms {b : Space 0} (R : PacketRequest 1 0 1 b)
    (smallJoin : ∀ j, R.maximumJoinEpsilon j ≤ 1 / 2) :
    ∃ (i : ℕ) (G : AngularGeometry (singleFreePath i))
      (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder) (weight : R.minimumSideWeight ≤ G.sideWeight)
      (join : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j),
      (singleFreeConstantTest R G order weight join).InAngularRoomsAt ⟨G.sideWeight, G.epsilon⟩ ∧
      (∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0) ∧
      ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < 1 := by
  obtain ⟨i, rooms⟩ := singleFreeSourceRoomsAfter R smallJoin
  obtain ⟨G, order, weight, join, angular, background, width, _⟩ := rooms 0
  exact ⟨i, G, order, weight, join, angular, background, width⟩

#print axioms singleFreeSourceRoomsAfter
#print axioms singleFreeSourceRooms

end Hilbert16.CleanRoom.Acceptance
