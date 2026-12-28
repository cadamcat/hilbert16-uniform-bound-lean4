import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallExtractSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.InverseUnitMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.LateMotion
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.ShiftedMotion
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Band points of the small-damping presentations on a small ball

At a band with bins the inverse argument is not extracted: it is the reciprocal of the ratio node's scale, so on bin
`p` the inverse ratio `h` has modulus `≍ 2^{-p}`. On the ball of radius `c₀ δ / (W^{m+1} 2^p)` about a point whose
scales from the band on are at most `W`, the late slots, the inverse argument and the ratio unit move by small relative
amounts, so `h` moves by at most `|h|/64` and the ratio `C = 1/h` by at most `δ / (64 M)`, `M` the lattice bound.
Source: `08-mixed.tex:105–137,525–553,646–675`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Up to the last band with bins the inverse slot of the small presentations is late. -/
theorem smallNeighbour_inverse_late {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ g.retirementNode.val) :
    ¬ (smallBasePres g (fastChartData A) ν hν).Early j (fastPoleRatio g (fastExtension D)).inverseSlot := by
  intro h
  unfold FlagPresentation.Early at h
  rw [smallPreChart_pole_inverse_first g ν hν] at h
  omega

/-- On bin `p` the inverse argument has modulus in `[2^{-p}/4, 4 · 2^{-p}]`. -/
theorem smallNeighbour_inverse_bin {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (x : ComplexSpace (n + k))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p) :
    (2 : ℝ) ^ (-p) / 4 ≤ ‖(smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ∧
      ‖(smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x‖ ≤ 4 * (2 : ℝ) ^ (-p) := by
  have hmul := smallPreChart_inverse_mul_scale g ν hν x
  set u := (smallBasePres g (fastChartData A) ν hν).argument (fastPoleRatio g (fastExtension D)).inverseSlot x
  set Z := flagScales (fastExtension D) x g.ratioNode
  have hn : ‖u‖ * ‖Z‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  obtain ⟨hlo, hhi⟩ := hbin
  change (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ at hlo
  change ‖Z‖ ≤ (2 : ℝ) ^ (p + 2) at hhi
  have hTp : (0 : ℝ) < 2 ^ p := by positivity
  have e1 : (2 : ℝ) ^ (p - 2) = 2 ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have e2 : (2 : ℝ) ^ (p + 2) = 2 ^ p * 4 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have e3 : (2 : ℝ) ^ (-p) = (2 ^ p)⁻¹ := zpow_neg _ _
  rw [e1] at hlo
  rw [e2] at hhi
  rw [e3]
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) hlo
  have hu : ‖u‖ = ‖Z‖⁻¹ := by
    field_simp
    linarith
  rw [hu]
  constructor
  · have h1 := inv_anti₀ hZpos hhi
    have e : ((2 : ℝ) ^ p * 4)⁻¹ = (2 ^ p)⁻¹ / 4 := by rw [mul_inv]; ring
    rw [e] at h1
    exact h1
  · have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ p / 4) hlo
    have e : ((2 : ℝ) ^ p / 4)⁻¹ = 4 * (2 ^ p)⁻¹ := by rw [inv_div]; ring
    rw [e] at h1
    exact h1

/-- The correction factors `1 + θ_c` of a point with slots at most `s κ.slot`, `s ≤ 4`, lie within `s/8` of one. -/
theorem smallNeighbour_theta_bounds {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) {s : ℝ} (hs : 0 ≤ s) (hz : ∀ t, ‖z t‖ ≤ s * κ.slot) :
    1 - s / 8 ≤ ‖1 + smallTheta g c z‖ ∧ ‖1 + smallTheta g c z‖ ≤ 1 + s / 8 := by
  have hsl := κ.slot_pos
  have h := smallStage_theta_le g κ c z hz
  have e : s * κ.slot / (8 * κ.slot) = s / 8 := by field_simp
  rw [e] at h
  have h1 := norm_sub_norm_le (1 : ℂ) (-(smallTheta g c z))
  rw [norm_one, norm_neg, sub_neg_eq_add] at h1
  have h2 := norm_add_le (1 : ℂ) (smallTheta g c z)
  rw [norm_one] at h2
  constructor <;> linarith

/-- The inverse ratio at a point of the doubled chart ball with slots at most the slot radius and inverse argument of
bin size: `c_L 2^{-p} ≤ |h| ≤ c_H 2^{-p}` with `c_L = 7 / (36 R e^{3B})`, `c_H = 6 / (R e^{-3B})`, `R` the
leading-coefficient ratio. Source: `08-mixed.tex:120–126,525–553`. -/
theorem smallNeighbour_inverseRatio_bounds {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius))
    (hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot) (p : ℤ)
    (ha_lo : (2 : ℝ) ^ (-p) / 4 ≤ ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖)
    (ha_up : ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤ 4 * (2 : ℝ) ^ (-p)) :
    7 / (36 * ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) ≤
        ‖smallInverseRatio g (fastExtension D) y‖ ∧
      ‖smallInverseRatio g (fastExtension D) y‖ ≤
        6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)) * (2 : ℝ) ^ (-p) := by
  obtain ⟨hU1, hU2, _⟩ := smallStage_ratioUnit_ball g κ y.2 hy
  have hLr : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := div_pos (g.leading_pos 0) (g.leading_pos 1)
  obtain ⟨hθ1a, hθ1b⟩ := smallNeighbour_theta_bounds g κ 1 y.1 zero_le_one (fun t => by simpa using hslot t)
  obtain ⟨hθ0a, hθ0b⟩ := smallNeighbour_theta_bounds g κ 0 y.1 zero_le_one (fun t => by simpa using hslot t)
  rw [smallStage_inverseRatio_eq g (fastExtension D) y, norm_div, norm_mul, norm_mul]
  set a := ‖y.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖
  set b1 := ‖1 + smallTheta g 1 y.1‖
  set u := ‖g.ratioUnit (fastExtension D) y.2‖
  set b0 := ‖1 + smallTheta g 0 y.1‖
  set R := g.leadingCoeff 0 / g.leadingCoeff 1
  have hEp := Real.exp_pos (3 * κ.backgroundBound)
  have hEm := Real.exp_pos (-3 * κ.backgroundBound)
  have hT := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-p))
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hU1
  have hb0 : 0 < b0 := by linarith
  have hb1 : 0 < b1 := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ (-p) / 4 * (7 / 8) ≤ a * b1 := by
      have := mul_le_mul ha_lo (show (7 / 8 : ℝ) ≤ b1 by linarith) (by norm_num) (norm_nonneg _)
      linarith
    have h2 : u * b0 ≤ R * Real.exp (3 * κ.backgroundBound) * (9 / 8) :=
      mul_le_mul hU2 (by linarith) hb0.le (by positivity)
    have h3 : 7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) * (u * b0) ≤
        7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) *
          (R * Real.exp (3 * κ.backgroundBound) * (9 / 8)) := by gcongr
    have h4 : 7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) * (2 : ℝ) ^ (-p) *
        (R * Real.exp (3 * κ.backgroundBound) * (9 / 8)) = (2 : ℝ) ^ (-p) / 4 * (7 / 8) := by
      field_simp; ring
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : a * b1 ≤ 4 * (2 : ℝ) ^ (-p) * (9 / 8) :=
      mul_le_mul ha_up (by linarith) hb1.le (by positivity)
    have h2 : R * Real.exp (-3 * κ.backgroundBound) * (7 / 8) ≤ u * b0 :=
      mul_le_mul hU1 (by linarith) (by norm_num) hu0.le
    have h3 : 6 / (R * Real.exp (-3 * κ.backgroundBound)) * (2 : ℝ) ^ (-p) *
        (R * Real.exp (-3 * κ.backgroundBound) * (7 / 8)) ≤
        6 / (R * Real.exp (-3 * κ.backgroundBound)) * (2 : ℝ) ^ (-p) * (u * b0) := by gcongr
    have h4 : 6 / (R * Real.exp (-3 * κ.backgroundBound)) * (2 : ℝ) ^ (-p) *
        (R * Real.exp (-3 * κ.backgroundBound) * (7 / 8)) = 21 / 4 * (2 : ℝ) ^ (-p) := by
      field_simp; ring
    linarith

set_option maxHeartbeats 1600000 in
/-- On the ball of radius `c₀ δ / (W^{m+1} 2^p)` about a box point of bin `p` whose band point has slots below the slot
radius, at a band up to the last band with bins: the band points have their ordinary part in the doubled chart ball, the
late slots move by at most `κ.slot / 64`, the inverse ratio moves by at most `|h|/64` and the ratio by at most
`δ / (64 M)`, `M` the lattice bound, and the extracted power bases stay at most `K₆ W`.
Source: `08-mixed.tex:105–137,525–553,646–675`. -/
theorem smallNeighbour_point_facts {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (c₀ K₆ : ℝ), 0 < c₀ ∧ 0 ≤ K₆ ∧
      ∀ (j : ℕ) (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)),
      j ≤ g.retirementNode.val → 1 ≤ (2 : ℝ) ^ p → 1 ≤ W → 0 < δ → δ ≤ 1 →
      complexOrdinaryPart x ∈ κ.box →
      (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ < κ.slot) →
      binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
      (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted j t x‖ ≤ W) →
      ∀ y ∈ Metric.ball x (c₀ * δ / (W ^ (m + 1) * 2 ^ p)),
        complexOrdinaryPart y ∈ (fastChartData A).ordinaryDomain ∧
        complexOrdinaryPart y ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
        (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j y).1 t -
          ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t‖ ≤ κ.slot / 64) ∧
        ‖smallInverseRatio g (fastExtension D) ((smallBasePres g (fastChartData A) ν hν).pointAt j y) -
            smallInverseRatio g (fastExtension D) ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤
          ‖smallInverseRatio g (fastExtension D) ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ / 64 ∧
        ‖(fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j y) -
            (fastPoleRatio g (fastExtension D)).value ((smallBasePres g (fastChartData A) ν hν).pointAt j x)‖ ≤
          δ / (64 * (mixedRetainedLatticeBound S ν : ℝ)) ∧
        (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted j t y‖ ≤ K₆ * W) := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  obtain ⟨C₁, κ₄, hC₁, hκ₄, hlate⟩ := smallLateArgument_relative_motion g κ ν hν
  obtain ⟨C₂, κ₆, hC₂, hκ₆, hshm⟩ := smallShifted_relative_motion g κ ν hν
  obtain ⟨C₃, κ₃, hC₃, hκ₃, hinvm⟩ := smallInverseUnit_relative_motion g κ ν hν
  set Ĉ : ℝ := max C₁ (max C₂ C₃) with hĈ
  have hC₁Ĉ : C₁ ≤ Ĉ := le_max_left _ _
  have hC₂Ĉ : C₂ ≤ Ĉ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃Ĉ : C₃ ≤ Ĉ := (le_max_right _ _).trans (le_max_right _ _)
  have hĈ1 : 1 ≤ Ĉ := hC₁.trans hC₁Ĉ
  set card : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  have hrad := κ.radius_pos
  have hslot := κ.slot_pos
  set Mr : ℝ := (mixedRetainedLatticeBound S ν : ℝ) with hMr
  have hMr1 : 1 ≤ Mr := by
    have : 1 ≤ mixedRetainedLatticeBound S ν := by unfold mixedRetainedLatticeBound; omega
    rw [hMr]; exact_mod_cast this
  set R := g.leadingCoeff 0 / g.leadingCoeff 1 with hR
  have hRpos : 0 < R := div_pos (g.leading_pos 0) (g.leading_pos 1)
  set cL : ℝ := 7 / (36 * (R * Real.exp (3 * κ.backgroundBound))) with hcL
  have hcL0 : 0 < cL := by positivity
  -- the relative motion size `η = ε K'`
  set K' : ℝ := κ₃ + κ₄ * card + 1 with hK'
  have hK'1 : 1 ≤ K' := by have := mul_nonneg hκ₄ hcard0; linarith
  set e : ℝ := min 1 (min (κ.radius / 2) (min (1 / (1024 * K')) (cL / (2048 * Mr * K')))) with he
  have he0 : 0 < e := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have he1 : e ≤ 1 := min_le_left _ _
  have her : e ≤ κ.radius / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have heK : e ≤ 1 / (1024 * K') := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heC : e ≤ cL / (2048 * Mr * K') :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set c₀ : ℝ := e / Ĉ ^ (m + 1) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨c₀, 1 + κ₆ * card, hc₀0, by positivity, ?_⟩
  intro j p W δ x hj hp1 hW hδ hδ1 hbox hXslot hbin hscale hshift y hy
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hTp : (0 : ℝ) < 2 ^ p := by positivity
  set X := B.pointAt j x with hX
  set Y := B.pointAt j y with hY
  -- the motion parameter
  set ε : ℝ := e * δ / 2 ^ p with hε
  have hε0 : 0 < ε := by positivity
  have hεe : ε ≤ e := by
    rw [hε, div_le_iff₀ hTp]
    calc e * δ ≤ e * 1 := by gcongr
      _ ≤ e * 2 ^ p := by gcongr
  have hε1 : ε ≤ 1 := hεe.trans he1
  have hyx : ‖y - x‖ < ε / (Ĉ * W) ^ (m + 1) := by
    have h1 : ‖y - x‖ < c₀ * δ / (W ^ (m + 1) * 2 ^ p) := by rw [← dist_eq_norm]; exact hy
    have h2 : c₀ * δ / (W ^ (m + 1) * 2 ^ p) = ε / (Ĉ * W) ^ (m + 1) := by
      rw [hc₀, hε, mul_pow]; field_simp
    rw [← h2]; exact h1
  have hCW : ∀ C' : ℝ, 1 ≤ C' → C' ≤ Ĉ → ε / (Ĉ * W) ^ (m + 1) ≤ ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hC'Ĉ
    apply div_le_div_of_nonneg_left hε0.le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC'Ĉ hWpos.le) _
  have hyx1 : ‖y - x‖ < ε := by
    refine hyx.trans_le ?_
    apply div_le_self hε0.le
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hĈ1 hW)
  have hbox' : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (κ.radius / 2) := κ.box_inner hbox
  have hboxr : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith) hbox'
  have hord : ‖complexOrdinaryPart y - complexOrdinaryPart x‖ < κ.radius / 2 :=
    (smallStage_ordinary_norm_sub_le y x).trans_lt (hyx1.trans_le (hεe.trans her))
  have hyb : complexOrdinaryPart y ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := by
    rw [Metric.mem_ball] at hbox' ⊢
    rw [dist_eq_norm] at hbox' ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (complexOrdinaryPart y) (complexOrdinaryPart x)
      (fun i => (b i : ℂ))
    linarith
  have hdom : complexOrdinaryPart y ∈ (fastChartData A).ordinaryDomain :=
    κ.ball_inside (Metric.ball_subset_ball (by linarith) hyb)
  have hxcl : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hboxr)
  -- the late slots
  have hlateSum : (∑ t', if B.Early j t' then 0 else ‖B.argument t' x‖) ≤ card * κ.slot := by
    calc (∑ t', if B.Early j t' then 0 else ‖B.argument t' x‖) ≤ ∑ _t' : Fin B.count, κ.slot := by
          refine Finset.sum_le_sum fun t' _ => ?_
          split_ifs with hE
          · exact hslot.le
          · have h := hXslot t'
            have e' : X.1 t' = B.argument t' x := by simp [hX, FlagPresentation.pointAt, hE]
            rw [e'] at h
            exact h.le
      _ = card * κ.slot := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rfl
  have hlt := hlate j W ε hW hε0 hε1 x y hboxr hscale (hyx.trans_le (hCW C₁ hC₁ hC₁Ĉ))
  have hiu := hinvm j W ε hj hW hε0 hε1 x y hboxr hscale (hyx.trans_le (hCW C₃ hC₃ hC₃Ĉ))
  have hsh := hshm j W ε hW hε0 hε1 x y hboxr hscale (hyx.trans_le (hCW C₂ hC₂ hC₂Ĉ))
  have hεK : ε * K' ≤ 1 / 1024 := by
    calc ε * K' ≤ e * K' := by gcongr
      _ ≤ 1 / (1024 * K') * K' := by gcongr
      _ = 1 / 1024 := by field_simp
  have hYX : ∀ t, ‖Y.1 t - X.1 t‖ ≤ ε * (κ₄ * card) * κ.slot := by
    intro t
    by_cases hE : B.Early j t
    · have e1 : Y.1 t = 0 := by simp [hY, FlagPresentation.pointAt, hE]
      have e2 : X.1 t = 0 := by simp [hX, FlagPresentation.pointAt, hE]
      rw [e1, e2, sub_zero, norm_zero]
      positivity
    · have e1 : Y.1 t = B.argument t y := by simp [hY, FlagPresentation.pointAt, hE]
      have e2 : X.1 t = B.argument t x := by simp [hX, FlagPresentation.pointAt, hE]
      rw [e1, e2]
      refine (hlt t hE).trans ?_
      calc ε * κ₄ * (∑ t', if B.Early j t' then 0 else ‖B.argument t' x‖)
          ≤ ε * κ₄ * (card * κ.slot) := mul_le_mul_of_nonneg_left hlateSum (by positivity)
        _ = ε * (κ₄ * card) * κ.slot := by ring
  have hεκ4 : ε * (κ₄ * card) ≤ 1 / 64 := by
    have : ε * (κ₄ * card) ≤ ε * K' := by gcongr; linarith
    linarith
  have hκ3K : κ₃ ≤ K' := by have := mul_nonneg hκ₄ hcard0; linarith
  have hεκ3 : ε * κ₃ ≤ 1 / 64 := by
    have : ε * κ₃ ≤ ε * K' := by gcongr
    linarith
  have hYX64 : ∀ t, ‖Y.1 t - X.1 t‖ ≤ κ.slot / 64 := by
    intro t
    calc ‖Y.1 t - X.1 t‖ ≤ ε * (κ₄ * card) * κ.slot := hYX t
      _ ≤ 1 / 64 * κ.slot := mul_le_mul_of_nonneg_right hεκ4 hslot.le
      _ = κ.slot / 64 := by ring
  -- the inverse ratio
  have hnotE : ¬ B.Early j (fastPoleRatio g (fastExtension D)).inverseSlot :=
    smallNeighbour_inverse_late g ν hν j hj
  have hXinv : X.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot x := by
    simp [hX, FlagPresentation.pointAt, hnotE]
  have hYinv : Y.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot y := by
    simp [hY, FlagPresentation.pointAt, hnotE]
  obtain ⟨hinvlo, hinvhi⟩ := smallNeighbour_inverse_bin g ν hν p x hbin
  rw [← hXinv] at hinvlo hinvhi
  have hXslot' : ∀ t, ‖X.1 t‖ ≤ κ.slot := fun t => (hXslot t).le
  obtain ⟨hhlo, _⟩ := smallNeighbour_inverseRatio_bounds g κ X hxcl hXslot' p hinvlo hinvhi
  set η : ℝ := ε * K' with hη
  have hη0 : 0 ≤ η := by positivity
  have hθd : ∀ c : Fin 2, ‖(1 + smallTheta g c Y.1) - (1 + smallTheta g c X.1)‖ ≤ η := by
    intro c
    rw [add_sub_add_left_eq_sub]
    have h1 := smallStage_theta_sub_le g κ c Y.1 X.1 hYX
    have e1 : ε * (κ₄ * card) * κ.slot / (8 * κ.slot) = ε * (κ₄ * card) / 8 := by field_simp
    rw [e1] at h1
    have : ε * (κ₄ * card) / 8 ≤ η := by
      rw [hη]
      have : ε * (κ₄ * card) ≤ ε * K' := by gcongr; linarith
      linarith [hε0.le]
    linarith
  have hθX : ∀ c : Fin 2, 1 / 2 ≤ ‖1 + smallTheta g c X.1‖ := by
    intro c
    have := (smallNeighbour_theta_bounds g κ c X.1 zero_le_one (fun t => by simpa using hXslot' t)).1
    linarith
  obtain ⟨_, _, hU4096x⟩ := smallStage_ratioUnit_ball g κ X.2 hxcl
  have hUx0 : g.ratioUnit (fastExtension D) X.2 ≠ 0 := by
    intro h0
    have := κ.cutoff_pos
    rw [h0, norm_zero] at hU4096x
    linarith
  have hainv : ‖Y.1 (fastPoleRatio g (fastExtension D)).inverseSlot -
      X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
        η * ‖X.1 (fastPoleRatio g (fastExtension D)).inverseSlot‖ := by
    rw [hYinv, hXinv]
    refine hiu.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hη]; gcongr
  have hunit : ‖g.ratioUnit (fastExtension D) Y.2 - g.ratioUnit (fastExtension D) X.2‖ ≤
      η * ‖g.ratioUnit (fastExtension D) X.2‖ := by
    refine hiu.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hη]; gcongr
  have hpert := smallStage_quotient_perturb hη0 (by rw [hη]; linarith) hainv hunit (hθd 1) (hθd 0) (hθX 1)
    (hθX 0) hUx0
  rw [← smallStage_inverseRatio_eq g (fastExtension D) Y, ← smallStage_inverseRatio_eq g (fastExtension D) X]
    at hpert
  set hX₀ := smallInverseRatio g (fastExtension D) X with hhX
  set hY₀ := smallInverseRatio g (fastExtension D) Y with hhY
  have hT := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-p))
  have hXpos : 0 < ‖hX₀‖ := lt_of_lt_of_le (by positivity) hhlo
  have hrel : ‖hY₀ - hX₀‖ ≤ ‖hX₀‖ / 64 := by
    refine hpert.trans ?_
    have h16 : 16 * η ≤ 1 / 64 := by rw [hη]; linarith
    nlinarith [norm_nonneg hX₀]
  have hYlo : ‖hX₀‖ / 2 ≤ ‖hY₀‖ := by
    have := norm_sub_norm_le hX₀ hY₀
    rw [norm_sub_rev] at this
    linarith
  have hYpos : 0 < ‖hY₀‖ := by linarith
  refine ⟨hdom, Metric.ball_subset_ball (by linarith) hyb, hYX64, hrel, ?_, ?_⟩
  · rw [smallStage_value_eq_inv g (fastExtension D) Y, smallStage_value_eq_inv g (fastExtension D) X]
    have hX0 : hX₀ ≠ 0 := norm_pos_iff.mp hXpos
    have hY0 : hY₀ ≠ 0 := norm_pos_iff.mp hYpos
    have e1 : hY₀⁻¹ - hX₀⁻¹ = (hX₀ - hY₀) / (hY₀ * hX₀) := by field_simp
    rw [e1, norm_div, norm_mul, norm_sub_rev]
    have h2p : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := zpow_neg _ _
    calc ‖hY₀ - hX₀‖ / (‖hY₀‖ * ‖hX₀‖) ≤ 16 * η * ‖hX₀‖ / (‖hX₀‖ / 2 * ‖hX₀‖) :=
          div_le_div₀ (by positivity) hpert (by positivity) (mul_le_mul_of_nonneg_right hYlo (norm_nonneg _))
      _ = 32 * η / ‖hX₀‖ := by field_simp; ring
      _ ≤ 32 * η / (cL * (2 : ℝ) ^ (-p)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhlo
      _ = 32 * e * K' * δ / cL := by rw [hη, hε, h2p]; field_simp
      _ ≤ δ / (64 * Mr) := by
          rw [div_le_div_iff₀ hcL0 (by positivity)]
          have h1 : e * (2048 * Mr * K') ≤ cL := by
            have := mul_le_mul_of_nonneg_right heC (by positivity : (0 : ℝ) ≤ 2048 * Mr * K')
            rwa [div_mul_cancel₀ _ (by positivity)] at this
          nlinarith
  · intro t
    have h1 := hsh t
    have hshiftSum : (∑ t', ‖B.shifted j t' x‖) ≤ card * W := by
      calc (∑ t', ‖B.shifted j t' x‖) ≤ ∑ _t' : Fin B.count, W :=
            Finset.sum_le_sum fun t' _ => hshift t'
        _ = card * W := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
            rfl
    have h2 := norm_le_norm_add_norm_sub' (B.shifted j t y) (B.shifted j t x)
    have h3 : ε * κ₆ * (∑ t', ‖B.shifted j t' x‖) ≤ κ₆ * card * W := by
      calc ε * κ₆ * (∑ t', ‖B.shifted j t' x‖) ≤ ε * κ₆ * (card * W) :=
            mul_le_mul_of_nonneg_left hshiftSum (by positivity)
        _ ≤ 1 * κ₆ * (card * W) := by gcongr
        _ = κ₆ * card * W := by ring
    have h4 := hshift t
    nlinarith

end Hilbert16.MixedLayers
