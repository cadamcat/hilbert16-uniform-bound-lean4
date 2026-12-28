import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Slow partial sums do not depend on the anchor -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- The partial sum reads the anchor only through its logarithm at the clock and lateral
coordinates. On the smaller polygon, both anchors' logarithms exponentiate to the identity, so
their difference takes values in `2 π i ℤ`. It is continuous and vanishes at the midpoint of the
radial interval by `radial_logarithm`. Since the polygon is star-shaped and hence preconnected, the
logarithms agree throughout it. Unfolding `additiveBFormalArguments` and `lateralSlowProfiles`
then identifies the finite partial sums. -/
private theorem additivePolygon_open_star_mono (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : 0 < q) (hR : 4 * q < R) :
    IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    (if upper then Complex.I else -Complex.I) * q ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∧
    (∀ w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (if upper then Complex.I else -Complex.I) * q +
          (θ : ℂ) * (w - (if upper then Complex.I else -Complex.I) * q) ∈
          additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) ∧
    ∀ R' : ℝ, R ≤ R' →
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  classical
  let apex : Bool → ℂ := fun upper => if upper then Complex.I else -Complex.I
  let F := G.factor * R
  let c := apex upper * q
  let σ : ℂ → ℝ := fun w => if upper then w.im else -w.im
  have hfactorpos : 0 < G.factor := by linarith [G.factor_large]
  have hslopepos : 0 < G.slope := by linarith [G.slope_large]
  have hRpos : 0 < R := by linarith
  have hFpos : 0 < F := mul_pos hfactorpos hRpos
  have hFlarge : 32 * q < F := by
    have h1 : 32 * q < 8 * R := by nlinarith
    have h2 : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hRpos
    exact h1.trans h2
  have hdiamondApex : q < G.slope * F := by
    have h1 : q < 2 * F := by nlinarith [hFlarge]
    have h2 : 2 * F < G.slope * F :=
      mul_lt_mul_of_pos_right G.slope_large hFpos
    exact h1.trans h2
  have hobstacle : G.obstacle < 1 := by
    nlinarith [G.obstacle_small, G.tilt_small]
  have hobsApex : G.obstacle * q < q := by
    simpa using mul_lt_mul_of_pos_right hobstacle hq
  have hcre : c.re = 0 := by
    cases upper <;> simp [c, apex]
  have hcσ : σ c = q := by
    cases upper <;> simp [σ, c, apex]
  have hcim : |c.im| = q := by
    cases upper <;> simp [c, apex, abs_of_pos hq]
  have hopen₁ : IsOpen {w : ℂ | -G.factor * R < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hopen₂ : IsOpen {w : ℂ | w.re < G.factor * R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have hopen₃ : IsOpen {w : ℂ | |w.im| < G.slope * (G.factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub
        (continuous_abs.comp Complex.continuous_re)))
  have hobsLeft : Continuous fun w : ℂ => G.obstacle * q - G.tilt * |w.re| :=
    continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re))
  have hopen₄ : IsOpen {w : ℂ | G.obstacle * q - G.tilt * |w.re| < σ w} := by
    cases upper with
    | false => exact isOpen_lt hobsLeft (continuous_neg.comp Complex.continuous_im)
    | true => exact isOpen_lt hobsLeft Complex.continuous_im
  have hopen : IsOpen (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
    change IsOpen {w : ℂ | -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < σ w}
    simpa only [Set.setOf_and] using hopen₁.inter (hopen₂.inter (hopen₃.inter hopen₄))
  have hapex : c ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    change -G.factor * R < c.re ∧ c.re < G.factor * R ∧
      |c.im| < G.slope * (G.factor * R - |c.re|) ∧
      G.obstacle * q - G.tilt * |c.re| < σ c
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcre]
      nlinarith [hFpos]
    · rw [hcre]
      exact hFpos
    · rw [hcre, abs_zero, hcim]
      simpa [F] using hdiamondApex
    · rw [hcre, abs_zero, hcσ]
      simpa using hobsApex
  have hstar : ∀ w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      ∀ θ ∈ Icc (0 : ℝ) 1,
        c + (θ : ℂ) * (w - c) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    intro w hw θ hθ
    by_cases hθ0 : θ = 0
    · subst θ
      simpa using hapex
    by_cases hθ1 : θ = 1
    · subst θ
      change c + (1 : ℂ) * (w - c) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
      have hz : c + (1 : ℂ) * (w - c) = w := by ring
      rw [hz]
      exact hw
    have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
    have hθlt : θ < 1 := lt_of_le_of_ne hθ.2 hθ1
    have hleftpos : 0 < 1 - θ := by linarith
    change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < σ w at hw
    rcases hw with ⟨hwre₁, hwre₂, hwdia, hwobs⟩
    let z := c + (θ : ℂ) * (w - c)
    have hzre : z.re = θ * w.re := by
      simp [z, Complex.add_re, Complex.mul_re, Complex.sub_re, hcre]
    have hzσ : σ z = (1 - θ) * q + θ * σ w := by
      cases upper <;>
        simp [σ, z, c, apex, Complex.add_im, Complex.mul_im, Complex.sub_im] <;> ring
    have hzabs_re : |z.re| = θ * |w.re| := by
      rw [hzre, abs_mul, abs_of_nonneg hθ.1]
    have hwabs_re : |w.re| < F := by
      apply abs_lt.mpr
      constructor
      · simpa [F] using hwre₁
      · simpa [F] using hwre₂
    have hzabs_re_lt : |z.re| < F := by
      rw [hzabs_re]
      nlinarith [hwabs_re, hθ.1, hθ.2]
    have hzre₁ : -F < z.re := (abs_lt.mp hzabs_re_lt).1
    have hzre₂ : z.re < F := (abs_lt.mp hzabs_re_lt).2
    have hσabs : |σ w| = |w.im| := by cases upper <;> simp [σ]
    have hσzabs : |z.im| = |σ z| := by cases upper <;> simp [σ]
    have htriangle : |σ z| ≤ (1 - θ) * q + θ * |σ w| := by
      rw [hzσ]
      calc
        |(1 - θ) * q + θ * σ w| ≤ |(1 - θ) * q| + |θ * σ w| := abs_add_le _ _
        _ = (1 - θ) * q + θ * |σ w| := by
          rw [abs_mul, abs_of_nonneg hleftpos.le, abs_of_nonneg hq.le,
            abs_mul, abs_of_nonneg hθ.1]
    have hwdia' : |σ w| < G.slope * (F - |w.re|) := by
      simpa [hσabs, F] using hwdia
    have hdiaA := mul_lt_mul_of_pos_left hdiamondApex hleftpos
    have hdiaB := mul_lt_mul_of_pos_left hwdia' hθpos
    have hdiaSum : (1 - θ) * q + θ * |σ w| <
        (1 - θ) * (G.slope * F) + θ * (G.slope * (F - |w.re|)) :=
      add_lt_add hdiaA hdiaB
    have hdiaCombo : (1 - θ) * (G.slope * F) +
        θ * (G.slope * (F - |w.re|)) = G.slope * (F - θ * |w.re|) := by ring
    have hzdia : |z.im| < G.slope * (F - |z.re|) := by
      calc
        |z.im| = |σ z| := hσzabs
        _ ≤ (1 - θ) * q + θ * |σ w| := htriangle
        _ < (1 - θ) * (G.slope * F) + θ * (G.slope * (F - |w.re|)) := hdiaSum
        _ = G.slope * (F - θ * |w.re|) := hdiaCombo
        _ = G.slope * (F - |z.re|) := by rw [hzabs_re]
    have hobsA := mul_lt_mul_of_pos_left hobsApex hleftpos
    have hobsB := mul_lt_mul_of_pos_left hwobs hθpos
    have hobsSum : (1 - θ) * (G.obstacle * q) +
        θ * (G.obstacle * q - G.tilt * |w.re|) <
        (1 - θ) * q + θ * σ w := add_lt_add hobsA hobsB
    have hobsCombo : (1 - θ) * (G.obstacle * q) +
        θ * (G.obstacle * q - G.tilt * |w.re|) =
        G.obstacle * q - G.tilt * (θ * |w.re|) := by ring
    have hzobs : G.obstacle * q - G.tilt * |z.re| < σ z := by
      calc
        G.obstacle * q - G.tilt * |z.re| =
            G.obstacle * q - G.tilt * (θ * |w.re|) := by rw [hzabs_re]
        _ = (1 - θ) * (G.obstacle * q) +
            θ * (G.obstacle * q - G.tilt * |w.re|) := hobsCombo.symm
        _ < (1 - θ) * q + θ * σ w := hobsSum
        _ = σ z := hzσ.symm
    change z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
    change -G.factor * R < z.re ∧ z.re < G.factor * R ∧
      |z.im| < G.slope * (G.factor * R - |z.re|) ∧
      G.obstacle * q - G.tilt * |z.re| < (if upper then z.im else -z.im)
    exact ⟨by simpa [F] using hzre₁, by simpa [F] using hzre₂, hzdia,
      by simpa [σ] using hzobs⟩
  have hmono : ∀ R' : ℝ, R ≤ R' →
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
    intro R' hRR' w hw
    change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < σ w at hw
    rcases hw with ⟨hwre₁, hwre₂, hwdia, hwobs⟩
    have hFle : G.factor * R ≤ G.factor * R' := mul_le_mul_of_nonneg_left hRR' hfactorpos.le
    have hslope : 0 ≤ G.slope := hslopepos.le
    have hdiamond : G.slope * (G.factor * R - |w.re|) ≤
        G.slope * (G.factor * R' - |w.re|) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hFle _) hslope
    change -G.factor * R' < w.re ∧ w.re < G.factor * R' ∧
      |w.im| < G.slope * (G.factor * R' - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < σ w
    exact ⟨by nlinarith, lt_of_lt_of_le hwre₂ hFle, lt_of_lt_of_le hwdia hdiamond, hwobs⟩
  refine ⟨hopen, ?_, ?_, hmono⟩
  · simpa [c, apex] using hapex
  · simpa [c, apex] using hstar

private lemma exp_eq_one_norm_small {z : ℂ} (hz : Complex.exp z = 1)
    (hsmall : ‖z‖ < 2 * Real.pi) : z = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
  by_cases hn0 : n = 0
  · subst n
    simpa using hn
  have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hnabspos : 0 < |n| := abs_pos.mpr hn0
    have hnabs' : (1 : ℤ) ≤ |n| := by omega
    exact_mod_cast hnabs'
  have hnorm : ‖z‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn, Complex.norm_mul, Complex.norm_intCast]
    have hperiod : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      calc
        ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ =
            ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ := by
              rw [Complex.norm_mul, Complex.norm_mul]
        _ = 2 * Real.pi := by simp [Real.norm_eq_abs, Real.pi_pos]
    rw [hperiod]
  have hlarge : 2 * Real.pi ≤ ‖z‖ := by
    rw [hnorm]
    nlinarith [Real.pi_pos]
  linarith

theorem additiveB_lateral_logarithm_agree (G : AdditiveLateralGeometry) (upper : Bool) {q R R' : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R') :
    EqOn (G.logarithm upper q R) (G.logarithm upper q R')
      (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
  classical
  let apex : Bool → ℂ := fun upper => if upper then Complex.I else -Complex.I
  let P := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
  let m : ℝ := (q + R) / 2
  let z₀ : ℂ := (m : ℂ)
  let f := G.logarithm upper q R
  let g := G.logarithm upper q R'
  have hqpos : 0 < q := by
    exact lt_trans (by norm_num) (G.threshold_large.trans hq)
  have hR' : 4 * q < R' := lt_of_lt_of_le hR hRR
  have hpoly := additivePolygon_open_star_mono G upper hqpos hR
  have hstar : StarConvex ℝ (apex upper * q) P := by
    intro w hw a b ha hb hab
    have hθ : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hseg := hpoly.2.2.1 w hw b hθ
    have hab' : a = 1 - b := by linarith
    have heq : a • (apex upper * q) + b • w =
        apex upper * q + (b : ℂ) * (w - apex upper * q) := by
      have habC : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast hab'
      change (a : ℂ) * (apex upper * q) + (b : ℂ) * w = _
      rw [habC]
      ring
    rw [heq]
    exact hseg
  have hpre : IsPreconnected P :=
    (hstar.isPathConnected hpoly.2.1).isConnected.isPreconnected
  have hmono : P ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper :=
    hpoly.2.2.2 R' hRR
  have hq_lt_m : q < m := by
    dsimp [m]
    linarith
  have hm_lt_R : m < R := by
    dsimp [m]
    linarith
  have hm_le_R : m ≤ R := hm_lt_R.le
  have hmid : q ≤ m := hq_lt_m.le
  have hm_mem : m ∈ Icc q R := ⟨hmid, hm_le_R⟩
  have hm_mem' : m ∈ Icc q R' := ⟨hmid, hm_le_R.trans hRR⟩
  have hz₀ : z₀ ∈ P := by
    dsimp [z₀, P]
    exact (G.radial_room upper q R m hq hR hm_mem).1
  have hfg₀ : f z₀ = g z₀ := by
    change G.logarithm upper q R (m : ℂ) = G.logarithm upper q R' (m : ℂ)
    exact (G.radial_logarithm upper q R m hq hR hm_mem).trans
      (G.radial_logarithm upper q R' m hq hR' hm_mem').symm
  have hAnaF : AnalyticOnNhd ℂ f P := by
    apply (G.analytic upper q R hq hR).mono
    intro w hw
    exact Or.inl (Or.inl hw)
  have hAnaG : AnalyticOnNhd ℂ g P := by
    apply (G.analytic upper q R' hq hR').mono
    intro w hw
    exact Or.inl (Or.inl (hmono hw))
  let d : ℂ → ℂ := fun w => f w - g w
  have hdcont : ∀ w ∈ P, ContinuousAt d w := by
    intro w hw
    have hfw : AnalyticAt ℂ f w := hAnaF w hw
    have hgw : AnalyticAt ℂ g w := hAnaG w hw
    exact hfw.continuousAt.sub hgw.continuousAt
  have hexpEq : ∀ w ∈ P, Complex.exp (f w) = Complex.exp (g w) := by
    intro w hw
    have hfw := G.exponential upper q R w hq hR (Or.inl (Or.inl hw))
    have hgw := G.exponential upper q R' w hq hR' (Or.inl (Or.inl (hmono hw)))
    exact hfw.trans hgw.symm
  have hperiod : ∀ w ∈ P, Complex.exp (d w) = 1 := by
    intro w hw
    have h := (Complex.exp_eq_exp_iff_exp_sub_eq_one).mp (hexpEq w hw)
    simpa [d] using h
  have hradData : ∀ x ∈ P, ∃ r > 0, ∀ y, dist y x < r →
      dist (d y) (d x) < Real.pi := by
    intro x hx
    exact Metric.continuousAt_iff.mp (hdcont x hx) Real.pi Real.pi_pos
  let rad : ℂ → ℝ := fun x => if hx : x ∈ P then Classical.choose (hradData x hx) else 1
  have hrad : ∀ x ∈ P, 0 < rad x ∧ ∀ y, dist y x < rad x →
      dist (d y) (d x) < Real.pi := by
    intro x hx
    dsimp [rad]
    rw [dif_pos hx]
    exact Classical.choose_spec (hradData x hx)
  let U : Set ℂ := ⋃ x ∈ {x | x ∈ P ∧ d x = 0}, Metric.ball x (rad x)
  let V : Set ℂ := ⋃ x ∈ {x | x ∈ P ∧ d x ≠ 0}, Metric.ball x (rad x)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hVopen : IsOpen V := by
    dsimp [V]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUzero : ∀ x ∈ P, x ∈ U → d x = 0 := by
    intro x hx hxU
    rcases Set.mem_iUnion.mp hxU with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp ha with ⟨⟨haP, ha0⟩, hball⟩
    have hclose := (hrad a haP).2 x hball
    have hsmall : ‖d x‖ < Real.pi := by
      rw [Complex.dist_eq, ha0] at hclose
      simpa using hclose
    have hsmall' : ‖d x‖ < 2 * Real.pi := by nlinarith [hsmall, Real.pi_pos]
    exact exp_eq_one_norm_small (hperiod x hx) hsmall'
  have hVnonzero : ∀ x ∈ P, x ∈ V → d x ≠ 0 := by
    intro x hx hxV hdx
    rcases Set.mem_iUnion.mp hxV with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp ha with ⟨⟨haP, ha_ne⟩, hball⟩
    have hclose := (hrad a haP).2 x hball
    have hsmall : ‖d a‖ < Real.pi := by
      rw [Complex.dist_eq, hdx] at hclose
      simpa [norm_neg] using hclose
    have hsmall' : ‖d a‖ < 2 * Real.pi := by nlinarith [hsmall, Real.pi_pos]
    exact ha_ne (exp_eq_one_norm_small (hperiod a haP) hsmall')
  have hcover : P ⊆ U ∪ V := by
    intro x hx
    by_cases hz : d x = 0
    · left
      dsimp [U]
      exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2
        ⟨⟨hx, hz⟩, Metric.mem_ball_self (hrad x hx).1⟩⟩
    · right
      dsimp [V]
      exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2
        ⟨⟨hx, hz⟩, Metric.mem_ball_self (hrad x hx).1⟩⟩
  have hU_nonempty : (P ∩ U).Nonempty := ⟨z₀, hz₀, by
    dsimp [U]
    exact Set.mem_iUnion.2 ⟨z₀, Set.mem_iUnion.2
      ⟨⟨hz₀, sub_eq_zero.mpr hfg₀⟩, Metric.mem_ball_self (hrad z₀ hz₀).1⟩⟩⟩
  have hPsubU : P ⊆ U := by
    intro x hx
    by_cases hxu : x ∈ U
    · exact hxu
    · have hxv : x ∈ V := (hcover hx).resolve_left hxu
      have hV_nonempty : (P ∩ V).Nonempty := ⟨x, hx, hxv⟩
      obtain ⟨w, hw⟩ := hpre U V hUopen hVopen hcover hU_nonempty hV_nonempty
      exact False.elim (hVnonzero w hw.1 hw.2.2 (hUzero w hw.1 hw.2.1))
  intro w hw
  change f w = g w
  exact sub_eq_zero.mp (hUzero w hw (hPsubU hw))

/-- The slow partial sums of any formal array at a point whose clock and lateral variable lie in
the polygon of the anchor `R` are the same for every larger anchor.
Source: `06-additive.tex:193–245,562–604`. -/
theorem additiveBSlowPartial_anchor {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (c : AdditiveBFormalArray S) (e : AdditiveBSlowEntry S) (J : ℕ) {upper : Bool} {q R R' : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R') {x : AdditiveBPoint S}
    (h1 : x.1.1 ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q R upper)
    (h2 : x.1.2.1 ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt q R upper) :
    additiveBSlowPartial T c e J upper q R' x = additiveBSlowPartial T c e J upper q R x := by
  have hlog₂ : T.geometry.logarithm upper q R x.1.2.1 =
      T.geometry.logarithm upper q R' x.1.2.1 :=
    additiveB_lateral_logarithm_agree T.geometry upper hq hR hRR h2
  have hlog₁ : T.geometry.logarithm upper q R x.1.1 =
      T.geometry.logarithm upper q R' x.1.1 :=
    additiveB_lateral_logarithm_agree T.geometry upper hq hR hRR h1
  have hprof : lateralSlowProfiles T.geometry S.slow upper q R x.1 =
      lateralSlowProfiles T.geometry S.slow upper q R' x.1 := by
    funext i
    simp only [lateralSlowProfiles]
    rw [hlog₂, hlog₁]
  have hargs : additiveBFormalArguments T.geometry S upper q R' x =
      additiveBFormalArguments T.geometry S upper q R x := by
    unfold additiveBFormalArguments
    rw [hprof]
  unfold additiveBSlowPartial
  apply Finset.sum_congr rfl
  intro j hj
  rw [hlog₂.symm, hargs]

end Hilbert16.AdditiveB
