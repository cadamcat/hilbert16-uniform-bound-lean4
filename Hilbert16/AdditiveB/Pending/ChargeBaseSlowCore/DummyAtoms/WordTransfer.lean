import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.PassageSectorWide
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveA.Pending.StarPrimitive
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.CauchyEval
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.InitialAtoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.PureLeftState
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Transfer-word decomposition and anchor-normalized fundamental matrices

On the principal part of the lateral polygon, the weight-lowering transfer system of the
budget-`n` dummy-charge flow decomposes into a finite sum over balanced drift words of length
at most `n`. By Chen's identity on the star-shaped principal polygon, each single-word transport
entry from `q` to the outer endpoint `W` factors for every normalization proportion `ε` into
anchor-normalized outer word entries at `W` and anchor-normalized inner word entries at `q`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink chargeArguments chargePower chargePrefactor inverseAction lateralApex
  sideIm)
open scoped BigOperators Matrix Topology

/-! ### 1. Parametric complex `iteratedDeriv` analyticity -/

theorem analyticOnNhd_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set (E × ℂ)} (hΩ : IsOpen Ω) {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ (fun x : E × ℂ => deriv (fun v => f (x.1, v)) x.2) Ω := by
  have hclm : AnalyticOnNhd ℂ (fun x : E × ℂ => (fderiv ℂ f x) (0, 1)) Ω := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).comp_analyticOnNhd hf.fderiv)
  intro x₀ hx₀
  refine (hclm x₀ hx₀).congr (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx₀) fun x hx => ?_)
  have hd1 : HasFDerivAt f (fderiv ℂ f x) (x.1, x.2) := (hf x hx).differentiableAt.hasFDerivAt
  have hd2 : HasDerivAt (fun v : ℂ => (x.1, v)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (hd1.comp_hasDerivAt x.2 hd2).deriv.symm

theorem analyticOnNhd_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set (E × ℂ)} (hΩ : IsOpen Ω) (l : ℕ) {f : E × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ (fun x : E × ℂ => iteratedDeriv l (fun v => f (x.1, v)) x.2) Ω := by
  induction l with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ l ih =>
      have heq : (fun x : E × ℂ => iteratedDeriv (l + 1) (fun v => f (x.1, v)) x.2) =
          fun x : E × ℂ => deriv (fun v => iteratedDeriv l (fun w => f (x.1, w)) v) x.2 := by
        ext x
        rw [iteratedDeriv_succ]
      rw [heq]
      exact analyticOnNhd_deriv_snd hΩ ih

/-! ### 2. Principal lateral polygon, star-connectedness, and passage-path inclusion -/

/-- The principal part of the lateral polygon off the far side of the negative real axis. -/
def passagePrincipalPolygon (G : AdditiveLateralGeometry) (upper : Bool) (q₀ R₀ : ℝ) : Set ℂ :=
  {p : ℂ | p ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper ∧
    (0 < p.re ∨ 0 < sideIm upper p)}

theorem passagePrincipalPolygon_facts (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : 0 < q₀) (hR₀ : 4 * q₀ < R₀) :
    IsOpen (passagePrincipalPolygon G upper q₀ R₀) ∧
    lateralApex upper * (q₀ : ℂ) ∈ passagePrincipalPolygon G upper q₀ R₀ ∧
    (∀ p ∈ passagePrincipalPolygon G upper q₀ R₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      lateralApex upper * (q₀ : ℂ) + (τ : ℂ) * (p - lateralApex upper * (q₀ : ℂ)) ∈
        passagePrincipalPolygon G upper q₀ R₀) ∧
    IsPreconnected (passagePrincipalPolygon G upper q₀ R₀) ∧
    passagePrincipalPolygon G upper q₀ R₀ ⊆ Complex.slitPlane := by
  obtain ⟨hPopen, hcP, hPstar, -, -⟩ := Hilbert16.AdditiveA.polygon_facts G upper hq₀ hR₀
  let c : ℂ := lateralApex upper * (q₀ : ℂ)
  have hcRe : c.re = 0 := by cases upper <;> simp [c, lateralApex]
  have hcSide : sideIm upper c = q₀ := by cases upper <;> simp [c, lateralApex, sideIm]
  have hcMem : c ∈ passagePrincipalPolygon G upper q₀ R₀ := ⟨hcP, Or.inr (hcSide ▸ hq₀)⟩
  have hSideCont : Continuous (sideIm upper) := by
    cases upper
    · change Continuous (fun z : ℂ => -z.im); exact Complex.continuous_im.neg
    · change Continuous (fun z : ℂ => z.im); exact Complex.continuous_im
  have hOpen : IsOpen (passagePrincipalPolygon G upper q₀ R₀) := by
    have hRe : IsOpen {p : ℂ | 0 < p.re} := isOpen_lt continuous_const Complex.continuous_re
    have hIm : IsOpen {p : ℂ | 0 < sideIm upper p} := isOpen_lt continuous_const hSideCont
    exact hPopen.inter (hRe.union hIm)
  have hStar : ∀ p ∈ passagePrincipalPolygon G upper q₀ R₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      c + (τ : ℂ) * (p - c) ∈ passagePrincipalPolygon G upper q₀ R₀ := by
    intro p hp τ hτ
    have hPseg := hPstar p hp.1 τ hτ
    let z : ℂ := c + (τ : ℂ) * (p - c)
    have hzRe : z.re = τ * p.re := by
      simp [z, Complex.add_re, Complex.mul_re, Complex.sub_re, hcRe]
    have hzSide : sideIm upper z = (1 - τ) * q₀ + τ * sideIm upper p := by
      cases upper <;>
        (simp [sideIm, z, c, lateralApex, Complex.add_im, Complex.mul_im, Complex.sub_im]; try ring)
    refine ⟨hPseg, ?_⟩
    rcases hp.2 with hre | him
    · by_cases hτ0 : τ = 0
      · right; rw [hzSide, hτ0]; simpa using hq₀
      · left; rw [hzRe]; exact mul_pos (lt_of_le_of_ne hτ.1 (Ne.symm hτ0)) hre
    · right
      rw [hzSide]
      by_cases hτ1 : τ = 1
      · rw [hτ1]; simpa using him
      · have h1 : 0 < (1 - τ) * q₀ := mul_pos (sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ1)) hq₀
        have h2 : 0 ≤ τ * sideIm upper p := mul_nonneg hτ.1 him.le
        linarith
  have hStarConvex : StarConvex ℝ c (passagePrincipalPolygon G upper q₀ R₀) := by
    intro p hp a b ha hb hab
    have hseg := hStar p hp b ⟨hb, by linarith⟩
    have habC : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (show a = 1 - b by linarith)
    have heq : a • c + b • p = c + (b : ℂ) * (p - c) := by
      change (a : ℂ) * c + (b : ℂ) * p = _
      rw [habC]; ring
    rwa [heq]
  have hPre : IsPreconnected (passagePrincipalPolygon G upper q₀ R₀) :=
    (hStarConvex.isPathConnected hcMem).isConnected.isPreconnected
  have hSlit : passagePrincipalPolygon G upper q₀ R₀ ⊆ Complex.slitPlane := by
    intro p hp
    rw [Complex.mem_slitPlane_iff]
    rcases hp.2 with hre | him
    · exact Or.inl hre
    · right
      intro h0
      cases upper <;> simp [sideIm, h0] at him
  exact ⟨hOpen, hcMem, hStar, hPre, hSlit⟩

theorem passagePrincipalPolygon_logarithm_eq_log (G : AdditiveLateralGeometry) (upper : Bool)
    {q₀ R₀ : ℝ} (hq_th : G.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    {p : ℂ} (hp : p ∈ passagePrincipalPolygon G upper q₀ R₀) :
    G.logarithm upper q₀ R₀ p = Complex.log p :=
  Hilbert16.AdditiveA.lateral_logarithm_eq_log G upper hq_th hR₀ hp.1
    (by cases upper <;> simpa [sideIm] using hp.2)

theorem anchor_mem_passagePrincipalPolygon (G : AdditiveLateralGeometry) (upper : Bool)
    {q₀ R : ℝ} (hq₀ : 0 < q₀) (hqR : q₀ < 4 * R) :
    (R : ℂ) ∈ passagePrincipalPolygon G upper q₀ (16 * R) := by
  have hR_pos : 0 < R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  have hnorm : ‖(R : ℂ)‖ ≤ 2 * (16 * R) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    linarith
  have hobs : G.obstacle * q₀ - G.tilt * |(R : ℂ).re| <
      (if upper then (R : ℂ).im else -(R : ℂ).im) := by
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_of_pos hR_pos, ite_self, neg_zero]
    have h1 : G.obstacle * q₀ < (G.tilt / 4) * q₀ :=
      mul_lt_mul_of_pos_right G.obstacle_small hq₀
    have h2 : (G.tilt / 4) * q₀ < (G.tilt / 4) * (4 * R) :=
      mul_lt_mul_of_pos_left hqR (by linarith [G.tilt_positive])
    linarith
  exact ⟨Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
    h16R_pos hnorm hobs, Or.inl (by simpa using hR_pos)⟩

private lemma smoothStep_mem_Icc_pub :
    smoothStep 0 = 0 ∧ smoothStep 1 = 1 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, smoothStep x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold smoothStep; ring, by unfold smoothStep; ring, fun x ⟨hx0, hx1⟩ => ⟨?_, ?_⟩⟩
  · unfold smoothStep
    calc 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      _ = 3 * x ^ 2 - 2 * x ^ 3 := by ring
  · unfold smoothStep
    have h : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith

private lemma cone_segment_bounds_pub {κ R_low R_high : ℝ} {upper : Bool} {x y : ℂ} {t : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_sm : κ ≤ 1 / 512) (hR_low : 0 ≤ R_low)
    (hx_re : 0 < x.re) (hy_re : 0 < y.re)
    (hx_cone : -(κ * x.re) < sideIm upper x)
    (hy_cone : -(κ * y.re) < sideIm upper y)
    (hx_lo : 63 / 64 * R_low ≤ ‖x‖) (hy_lo : 63 / 64 * R_low ≤ ‖y‖)
    (hx_hi : ‖x‖ ≤ R_high) (hy_hi : ‖y‖ ≤ R_high)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := x + (t : ℂ) * (y - x)
    0 < z.re ∧ -(κ * z.re) < sideIm upper z ∧
      3 / 5 * R_low ≤ ‖z‖ ∧ ‖z‖ ≤ R_high ∧
      -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
  let a := 1 - t
  let b := t
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.2]
  have hb : 0 ≤ b := ht.1
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hz_eq : x + (t : ℂ) * (y - x) = (a : ℂ) * x + (b : ℂ) * y := by
    dsimp [a, b]; push_cast; ring
  let sx := sideIm upper x
  let sy := sideIm upper y
  have hdot_eq : (x * starRingEnd ℂ y).re = x.re * y.re + sx * sy := by
    cases upper <;> simp [sx, sy, sideIm, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hsx_lo : -(κ * ‖x‖) < sx :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm x) hκ0)) hx_cone
  have hsy_lo : -(κ * ‖y‖) < sy :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm y) hκ0)) hy_cone
  have hsx_hi : sx ≤ ‖x‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm x)
    cases upper <;> dsimp [sx, sideIm] <;> linarith
  have hsy_hi : sy ≤ ‖y‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm y)
    cases upper <;> dsimp [sy, sideIm] <;> linarith
  have hdot : -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
    rw [hdot_eq]
    have hre_pos : 0 < x.re * y.re := mul_pos hx_re hy_re
    by_cases hxn : sx < 0
    · by_cases hyn : sy < 0
      · have : 0 ≤ sx * sy := mul_nonneg_of_nonpos_of_nonpos hxn.le hyn.le
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have h1 : -(κ * ‖x‖) * sy ≤ sx * sy := mul_le_mul_of_nonneg_right hsx_lo.le hy0
        have h2 : -(κ * ‖x‖) * ‖y‖ ≤ -(κ * ‖x‖) * sy :=
          mul_le_mul_of_nonpos_left hsy_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg x)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖x‖) * ‖y‖ by ring]
    · have hx0 : 0 ≤ sx := le_of_not_gt hxn
      by_cases hyn : sy < 0
      · have h1 : -(κ * ‖y‖) * sx ≤ sy * sx := mul_le_mul_of_nonneg_right hsy_lo.le hx0
        have h2 : -(κ * ‖y‖) * ‖x‖ ≤ -(κ * ‖y‖) * sx :=
          mul_le_mul_of_nonpos_left hsx_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg y)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖y‖) * ‖x‖ by ring,
          show sy * sx = sx * sy by ring]
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have : 0 ≤ sx * sy := mul_nonneg hx0 hy0
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
  have hz_re : ((a : ℂ) * x + (b : ℂ) * y).re = a * x.re + b * y.re := by
    simp [Complex.add_re, Complex.mul_re]
  have hz_side : sideIm upper ((a : ℂ) * x + (b : ℂ) * y) = a * sx + b * sy := by
    cases upper <;> (simp [sx, sy, sideIm, Complex.add_im, Complex.mul_im]; try ring)
  have hre_pos : 0 < a * x.re + b * y.re := by
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_re.le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_re)
  have hcone_z : -(κ * (a * x.re + b * y.re)) < a * sx + b * sy := by
    have hx_p : 0 < sx + κ * x.re := by dsimp [sx]; linarith
    have hy_p : 0 < sy + κ * y.re := by dsimp [sy]; linarith
    have hsum : 0 < a * (sx + κ * x.re) + b * (sy + κ * y.re) := by
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_p.le)
          (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_p)
    linarith [show a * (sx + κ * x.re) + b * (sy + κ * y.re) =
      (a * sx + b * sy) + κ * (a * x.re + b * y.re) by ring]
  have hnorm_hi : ‖(a : ℂ) * x + (b : ℂ) * y‖ ≤ R_high := by
    calc ‖(a : ℂ) * x + (b : ℂ) * y‖
        ≤ ‖(a : ℂ) * x‖ + ‖(b : ℂ) * y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R_high + b * R_high := add_le_add (mul_le_mul_of_nonneg_left hx_hi ha)
          (mul_le_mul_of_nonneg_left hy_hi hb)
      _ = R_high := by linear_combination hab * R_high
  have hnorm_lo : 3 / 5 * R_low ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ := by
    have hcombo : ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (x * starRingEnd ℂ y).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      have hcr : (((a : ℂ) * x) * starRingEnd ℂ ((b : ℂ) * y)).re =
          (a * b) * (x * starRingEnd ℂ y).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hcr]; ring
    have hcross : 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖)) ≤ 2 * (a * b) * (x * starRingEnd ℂ y).re :=
      mul_le_mul_of_nonneg_left hdot.le (by positivity)
    have hsq1 : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
        ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      rw [hcombo]
      have h0 : 0 ≤ κ * (a * ‖x‖ - b * ‖y‖) ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
      linarith [show (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖))) -
        (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) = κ * (a * ‖x‖ - b * ‖y‖) ^ 2 by ring]
    have hxsq : (63 / 64 * R_low) ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg x)).mpr hx_lo
    have hysq : (63 / 64 * R_low) ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg y)).mpr hy_lo
    have hab_sq : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
      have h0 : 0 ≤ 2 * (t - 1 / 2) ^ 2 := by positivity
      linarith [show a ^ 2 + b ^ 2 - 1 / 2 = 2 * (t - 1 / 2) ^ 2 by dsimp [a, b]; ring]
    have hsum_sq : ((63 / 64 * R_low) ^ 2) / 2 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hxsq (sq_nonneg a))
        (mul_le_mul_of_nonneg_left hysq (sq_nonneg b))
      have h2 := mul_le_mul_of_nonneg_right hab_sq (sq_nonneg (63 / 64 * R_low))
      linarith [show a ^ 2 * (63 / 64 * R_low) ^ 2 + b ^ 2 * (63 / 64 * R_low) ^ 2 =
        (a ^ 2 + b ^ 2) * (63 / 64 * R_low) ^ 2 by ring,
        show (1 / 2) * (63 / 64 * R_low) ^ 2 = ((63 / 64 * R_low) ^ 2) / 2 by ring]
    have hsq_final : (3 / 5 * R_low) ^ 2 ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      have hfac : (3 / 5 * R_low) ^ 2 ≤ (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) := by
        have h1 : (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) ≤
            (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) (by norm_num))
        have h2 : (3 / 5 * R_low) ^ 2 ≤ (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) := by
          have hnn : 0 ≤ ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg R_low)
          linarith [show (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) - (3 / 5 * R_low) ^ 2 =
            ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 by ring]
        exact h2.trans h1
      exact hfac.trans ((mul_le_mul_of_nonneg_left hsum_sq (by linarith)).trans hsq1)
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_final
  refine ⟨?_, ?_, ?_, ?_, hdot⟩
  · rw [hz_eq, hz_re]; exact hre_pos
  · rw [hz_eq, hz_re, hz_side]; exact hcone_z
  · rw [hz_eq]; exact hnorm_lo
  · rw [hz_eq]; exact hnorm_hi

theorem passagePath_mem_passagePrincipalPolygon
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hcut : passageCut S Pc < ‖Q‖)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {R : ℝ} (hQR : ‖Q‖ ≤ 4 * 2 * R) :
    let M_path := passageMargin (additiveBRoomData S)
    additiveBPassagePath M_path q y.1 Q 0 = q ∧
    additiveBPassagePath M_path q y.1 Q 1 = inverseAction (q, y.1, Q) ∧
    ‖inverseAction (q, y.1, Q) - Q‖ ≤ ‖Q‖ / 64 ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      additiveBPassagePath M_path q y.1 Q τ ∈
        passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) ∧
      ‖q‖ / 2 ≤ ‖additiveBPassagePath M_path q y.1 Q τ‖ ∧
      ‖additiveBPassagePath M_path q y.1 Q τ‖ ≤ 2 * ‖Q‖) := by
  intro M_path
  obtain ⟨hs0, hs1, hstep_Icc⟩ := smoothStep_mem_Icc_pub
  obtain ⟨hδ_sm, hδ_tilt, _, _, _, _, _, _, _, _⟩ := boundedPoint_radii_bounds P hc' hcc hy
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hM_pos : 0 < M_path := by
    dsimp [M_path]; unfold passageMargin
    have h1 : 0 ≤ ∑ j, |((additiveBRoomData S).leftPower j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((additiveBRoomData S).rightPower j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hs₀ : 2 * M_path + 1 ≤ s₀ := le_max_right _ _
  have hα_pos : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hα_sm : 2 * α₀ ≤ 1 / 512 := by
    have : α₀ ≤ 1 / 1024 := min_le_right _ _; linarith
  have hα_tilt : 2 * α₀ ≤ T.geometry.tilt / 64 := by
    have : α₀ ≤ Pc.angle / 2 := min_le_left _ _
    linarith [Pc.angle_small]
  rcases hqQ with ⟨hq_re_θ, h3qQ, hslope_log, hq_side, hQ_side⟩
  change θ₀ < q.re at hq_re_θ
  change 3 * ‖q‖ < ‖Q‖ at h3qQ
  change s₀ * Real.log ‖Q‖ < (Q - q).re at hslope_log
  change -(α₀ * q.re) < sideIm upper q at hq_side
  change -(α₀ * Q.re) < sideIm upper Q at hQ_side
  have hq_re_pos : 0 < q.re := by linarith
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_norm_pos
  have hQ_gt1 : 128 * (M_path + 1) ^ 2 + 64 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hcut
  have hQ_gt2 : Real.exp (16 * (M_path + 1) / α₀) < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hcut
  have hQ_pos : 0 < ‖Q‖ := by linarith [sq_nonneg (M_path + 1)]
  have hR_pos : 0 < R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  have ht_4_516 : T.geometry.tilt / 4 < 5 / 16 * T.geometry.tilt := by
    linarith [T.geometry.tilt_positive]
  let L_log := Real.log ‖Q‖
  have hL_large : 16 * (M_path + 1) / α₀ < L_log := by
    have h := Real.log_lt_log (Real.exp_pos _) hQ_gt2
    rwa [Real.log_exp] at h
  have hL_gt4 : 4 < L_log := by
    have : 4 < 16 * (M_path + 1) / α₀ := by rw [lt_div_iff₀ hα_pos]; linarith
    linarith
  have hQ_re_gt : (2 * M_path + 1) * L_log < Q.re := by
    have h1 : (2 * M_path + 1) * L_log ≤ s₀ * L_log :=
      mul_le_mul_of_nonneg_right hs₀ (by linarith)
    linarith [Complex.sub_re Q q]
  have hML_pos : 0 < M_path * L_log := mul_pos hM_pos (by linarith)
  have h2ML : 2 * (M_path * L_log) + L_log = (2 * M_path + 1) * L_log := by ring
  have hQ_re_pos : 0 < Q.re := by linarith
  let S_step : ℂ := (M_path : ℂ) * Complex.log Q
  have hS_re : S_step.re = M_path * L_log := by
    simp [S_step, L_log, Complex.mul_re, Complex.log_re]
  have hS_im_abs : |S_step.im| ≤ M_path * Real.pi := by
    have him : S_step.im = M_path * (Complex.log Q).im := by simp [S_step, Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hM_pos, Complex.log_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi Q) hM_pos.le
  have hlog_sub : L_log ≤ 8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1)) := by
    let C_step := 8 * (M_path + 1)
    have hC_pos : 0 < C_step := by dsimp [C_step]; positivity
    have hdiv_pos : 0 < ‖Q‖ / C_step := div_pos hQ_pos hC_pos
    have h1 : Real.log C_step ≤ C_step - 1 := Real.log_le_sub_one_of_pos hC_pos
    have h2 : Real.log (‖Q‖ / C_step) ≤ ‖Q‖ / C_step - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hsplit : L_log = Real.log C_step + Real.log (‖Q‖ / C_step) := by
      dsimp [L_log]
      rw [← Real.log_mul hC_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ hC_pos.ne']
    linarith
  have hS_norm : ‖S_step‖ ≤ ‖Q‖ / 4 := by
    have hnorm_sum : ‖S_step‖ ≤ |S_step.re| + |S_step.im| := by
      have hsq : ‖S_step‖ ^ 2 ≤ (|S_step.re| + |S_step.im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnn : 0 ≤ 2 * |S_step.re| * |S_step.im| := by positivity
        linarith [sq_abs S_step.re, sq_abs S_step.im,
          show (|S_step.re| + |S_step.im|) ^ 2 =
            |S_step.re| ^ 2 + |S_step.im| ^ 2 + 2 * |S_step.re| * |S_step.im| by ring,
          show S_step.re ^ 2 = S_step.re * S_step.re by ring,
          show S_step.im ^ 2 = S_step.im * S_step.im by ring]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hS_re, abs_of_pos hML_pos] at hnorm_sum
    have hMpi4 : M_path * Real.pi ≤ 4 * M_path :=
      (mul_le_mul_of_nonneg_left Real.pi_le_four hM_pos.le).trans_eq (mul_comm _ _)
    have hmul : (M_path + 1) * L_log ≤ 8 * (M_path + 1) ^ 2 + ‖Q‖ / 8 := by
      have h := mul_le_mul_of_nonneg_left hlog_sub (by positivity : 0 ≤ M_path + 1)
      have hdiv : (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) = ‖Q‖ / 8 := by
        have hne : M_path + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith [show (M_path + 1) * (8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1))) =
        8 * (M_path + 1) ^ 2 + (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) by ring]
    have hsq_M : 4 * (M_path + 1) ≤ 4 * (M_path + 1) ^ 2 + 4 := by
      have : 0 ≤ 4 * M_path ^ 2 + 4 * M_path + 4 := by positivity
      linarith [show 4 * (M_path + 1) ^ 2 + 4 - 4 * (M_path + 1) =
        4 * M_path ^ 2 + 4 * M_path + 4 by ring]
    linarith
  have hMpi_lt : M_path * Real.pi < (α₀ / 4) * (M_path * L_log) := by
    have hαL : 16 * (M_path + 1) < L_log * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have h1 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left Real.pi_lt_four hM_pos
    have h2 : M_path * 4 < (α₀ / 4) * (M_path * L_log) := by
      have h := mul_lt_mul_of_pos_left (by linarith : 16 < α₀ * L_log) hM_pos
      linarith [show M_path * (α₀ * L_log) = 4 * ((α₀ / 4) * (M_path * L_log)) by ring]
    exact h1.trans h2
  let U_pt := q + S_step
  let V_pt := Q - S_step
  have hS_re_pos : 0 < S_step.re := by rw [hS_re]; exact hML_pos
  have hS_cone : -(2 * α₀ * S_step.re) < sideIm upper S_step := by
    have habs : |sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [sideIm] using hS_im_abs
    have hαML : 0 < α₀ * (M_path * L_log) := mul_pos hα_pos hML_pos
    rw [hS_re]
    linarith [(abs_le.mp habs).1, hMpi_lt,
      show α₀ / 4 * (M_path * L_log) = (1 / 4) * (α₀ * (M_path * L_log)) by ring,
      show 2 * α₀ * (M_path * L_log) = 2 * (α₀ * (M_path * L_log)) by ring]
  have hq_cone2 : -(2 * α₀ * q.re) < sideIm upper q :=
    (by linarith [mul_pos hα_pos hq_re_pos] : -(2 * α₀ * q.re) < -(α₀ * q.re)).trans hq_side
  have hQ_cone2 : -(2 * α₀ * Q.re) < sideIm upper Q :=
    (by linarith [mul_pos hα_pos hQ_re_pos] : -(2 * α₀ * Q.re) < -(α₀ * Q.re)).trans hQ_side
  have hU_re : 0 < U_pt.re := by simp [U_pt, Complex.add_re]; linarith
  have hU_cone : -(2 * α₀ * U_pt.re) < sideIm upper U_pt := by
    have hU_im : sideIm upper U_pt = sideIm upper q + sideIm upper S_step := by
      cases upper <;> (simp [U_pt, sideIm, Complex.add_im]; try ring)
    rw [hU_im]; simp only [U_pt, Complex.add_re]; linarith
  have hU_lo : 63 / 64 * ‖q‖ ≤ ‖U_pt‖ := by
    have hdot_qS := (cone_segment_bounds_pub (by positivity) hα_sm (le_refl (0 : ℝ)) hq_re_pos
      hS_re_pos hq_cone2 hS_cone (by simp) (by simp)
      (le_max_left ‖q‖ ‖S_step‖) (le_max_right ‖q‖ ‖S_step‖) ⟨le_rfl, zero_le_one⟩).2.2.2.2
    have hU_sq : ‖U_pt‖ ^ 2 = ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (q * starRingEnd ℂ S_step).re := by
      dsimp [U_pt]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    have hsq_lo : (63 / 64 * ‖q‖) ^ 2 ≤ ‖U_pt‖ ^ 2 := by
      rw [hU_sq]
      have hcross : 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) ≤ 2 * (q * starRingEnd ℂ S_step).re :=
        mul_le_mul_of_nonneg_left hdot_qS.le (by norm_num)
      have h1 : 0 ≤ 2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : 0 ≤ (1 - 2 * α₀) * ‖S_step‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [show ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) -
          (63 / 64 * ‖q‖) ^ 2 =
        2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 + (1 - 2 * α₀) * ‖S_step‖ ^ 2 +
          ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg U_pt)).mp hsq_lo
  have hU_hi : ‖U_pt‖ ≤ 5 / 4 * ‖Q‖ :=
    (norm_add_le q S_step).trans (by linarith)
  have hV_re : 0 < V_pt.re := by simp only [V_pt, Complex.sub_re, hS_re]; linarith
  have hV_cone : -(2 * α₀ * V_pt.re) < sideIm upper V_pt := by
    have hV_im : sideIm upper V_pt = sideIm upper Q - sideIm upper S_step := by
      cases upper <;> (simp [V_pt, sideIm, Complex.sub_im]; try ring)
    have habs : |sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [sideIm] using hS_im_abs
    rw [hV_im]; simp only [V_pt, Complex.sub_re, hS_re]
    have hαL : 16 * (M_path + 1) < L_log * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have hpi4 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left Real.pi_lt_four hM_pos
    have hS_lt_αL : sideIm upper S_step < α₀ * L_log := by
      linarith [(abs_le.mp habs).2, hpi4, hαL, hM_pos]
    have hmul_gap : α₀ * (Q.re + L_log) < α₀ * (2 * (Q.re - M_path * L_log)) :=
      mul_lt_mul_of_pos_left (by linarith [hQ_re_gt, h2ML]) hα_pos
    linarith [hS_lt_αL, hmul_gap, hQ_side,
      show α₀ * (Q.re + L_log) = α₀ * Q.re + α₀ * L_log by ring,
      show α₀ * (2 * (Q.re - M_path * L_log)) = 2 * α₀ * (Q.re - M_path * L_log) by ring]
  have hV_lo : 63 / 64 * ‖q‖ ≤ ‖V_pt‖ := by
    have htri := norm_sub_norm_le Q S_step; linarith
  have hV_hi : ‖V_pt‖ ≤ 5 / 4 * ‖Q‖ :=
    (norm_sub_le Q S_step).trans (by linarith)
  have hact : ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < (additiveBActionPath M_path q Q τ).re ∧
      -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
        sideIm upper (additiveBActionPath M_path q Q τ) ∧
      3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
      ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ ∧
      (q, y.1, additiveBActionPath M_path q Q τ) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
    intro τ hτ
    have hseg : 0 < (additiveBActionPath M_path q Q τ).re ∧
        -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
          sideIm upper (additiveBActionPath M_path q Q τ) ∧
        3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
        ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ := by
      unfold additiveBActionPath
      split_ifs with h1 h2
      · have hc := cone_segment_bounds_pub (by positivity) hα_sm (norm_nonneg q) hq_re_pos hU_re
          hq_cone2 hU_cone (by linarith) hU_lo (by linarith) hU_hi
          (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩)
        have heq : q + (smoothStep (3 * τ) : ℂ) * (U_pt - q) =
            q + (smoothStep (3 * τ) : ℂ) * S_step := by dsimp [U_pt]; ring
        rw [heq] at hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
      · have hc := cone_segment_bounds_pub (by positivity) hα_sm (norm_nonneg q) hU_re hV_re
          hU_cone hV_cone hU_lo hV_lo hU_hi hV_hi
          (hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩)
        have heq : U_pt + (smoothStep (3 * τ - 1) : ℂ) * (V_pt - U_pt) =
            (q + S_step) + (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * S_step) := by
          dsimp [U_pt, V_pt]; ring
        rw [heq] at hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
      · have hc := cone_segment_bounds_pub (by positivity) hα_sm (norm_nonneg q) hV_re hQ_re_pos
          hV_cone hQ_cone2 hV_lo (by linarith) hV_hi (by linarith)
          (hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩)
        have heq : V_pt + (smoothStep (3 * τ - 2) : ℂ) * (Q - V_pt) =
            (Q - S_step) + (smoothStep (3 * τ - 2) : ℂ) * S_step := by dsimp [V_pt]; ring
        rw [heq] at hc
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    rcases hseg with ⟨hA_re, hA_cone, hA_lo, hA_hi⟩
    have hdot_Aq := (cone_segment_bounds_pub (by positivity) hα_sm (le_refl (0 : ℝ))
      hA_re hq_re_pos hA_cone hq_cone2 (by simp) (by simp)
      (le_max_left _ _) (le_max_right _ _) ⟨le_rfl, zero_le_one⟩).2.2.2.2
    refine ⟨hA_re, hA_cone, hA_lo, hA_hi, by linarith, by linarith, ?_⟩
    show -(‖additiveBActionPath M_path q Q τ‖ * ‖q‖ / 2) <
      (additiveBActionPath M_path q Q τ * starRingEnd ℂ q).re
    have hAq_pos : 0 < ‖additiveBActionPath M_path q Q τ‖ * ‖q‖ :=
      mul_pos (by linarith) hq_norm_pos
    have hcmp : 2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) <
        (1 / 2) * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) :=
      mul_lt_mul_of_pos_right (by linarith) hAq_pos
    linarith [show -(2 * α₀ * ‖additiveBActionPath M_path q Q τ‖ * ‖q‖) =
      -(2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖)) by ring]
  have hw0 : additiveBPassagePath M_path q y.1 Q 0 = q := by
    have hA0 : additiveBActionPath M_path q Q 0 = q := by
      unfold additiveBActionPath; simp [hs0]
    have hr0 := (hact 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2
    rw [hA0] at hr0
    unfold additiveBPassagePath; rw [hA0]
    refine ((Hilbert16.AdditiveA.inverseAction_spec.2 (q, y.1, q) hr0).2.2 q
      (by simp; positivity) ?_).symm
    simp [div_self hq_ne]
  have hA1 : additiveBActionPath M_path q Q 1 = Q := by
    unfold additiveBActionPath
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
    have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    rw [show (3 : ℝ) * 1 - 2 = 1 by ring, hs1]
    push_cast; ring
  have hw1 : additiveBPassagePath M_path q y.1 Q 1 = inverseAction (q, y.1, Q) := by
    unfold additiveBPassagePath; rw [hA1]
  have hp_near : ‖inverseAction (q, y.1, Q) - Q‖ ≤ ‖Q‖ / 64 := by
    have hr1 := (hact 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2
    rw [hA1] at hr1
    have hn16 : ‖inverseAction (q, y.1, Q) - Q‖ ≤ 16 * ‖y.1‖ * ‖Q‖ :=
      (Hilbert16.AdditiveA.inverseAction_spec.2 (q, y.1, Q) hr1).2.1
    calc ‖inverseAction (q, y.1, Q) - Q‖
        ≤ 16 * ‖y.1‖ * ‖Q‖ := hn16
      _ ≤ 16 * (1 / 1024) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hδ_sm.le (by norm_num)) (norm_nonneg Q)
      _ = ‖Q‖ / 64 := by ring
  refine ⟨hw0, hw1, hp_near, fun τ hτ => ?_⟩
  have hact_τ := hact τ hτ
  set A_pt := additiveBActionPath M_path q Q τ
  rcases hact_τ with ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom⟩
  have hinv_spec := Hilbert16.AdditiveA.inverseAction_spec.2 (q, y.1, A_pt) hroom
  set p := additiveBPassagePath M_path q y.1 Q τ
  have heq : p + y.1 * q * Complex.log (p / q) = A_pt := hinv_spec.1
  have hnear16 : ‖p - A_pt‖ ≤ 16 * ‖y.1‖ * ‖A_pt‖ := hinv_spec.2.1
  have hnear : ‖p - A_pt‖ ≤ ‖A_pt‖ / 64 :=
    hnear16.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_sm.le (by norm_num)) (norm_nonneg A_pt)).trans_eq (by ring))
  have hδ_im : |y.1.im| < T.geometry.tilt / 1000 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm y.1) hδ_tilt
  obtain ⟨hsec_obs, hsec_side⟩ :=
    Hilbert16.AdditiveA.passage_sector T.geometry.tilt_positive T.geometry.tilt_small
      (by positivity : 0 < 2 * α₀) hα_tilt le_rfl upper hq_re_pos hq_cone2 hA_re hA_cone hA_lo
      hδ_sm hδ_im hδ_tilt.le heq hnear
  have hobs : T.geometry.obstacle * ‖q‖ - T.geometry.tilt * |p.re| <
      (if upper then p.im else -p.im) := by
    change T.geometry.obstacle * ‖q‖ - T.geometry.tilt * |p.re| < sideIm upper p
    have hobs_lt : T.geometry.obstacle * ‖q‖ < (T.geometry.tilt / 4) * ‖q‖ :=
      mul_lt_mul_of_pos_right T.geometry.obstacle_small hq_norm_pos
    have ht_lt : (T.geometry.tilt / 4) * ‖q‖ < 5 / 16 * T.geometry.tilt * ‖q‖ :=
      mul_lt_mul_of_pos_right ht_4_516 hq_norm_pos
    exact sub_lt_iff_lt_add.mpr ((hobs_lt.trans ht_lt).trans hsec_obs)
  have hp_lo : ‖q‖ / 2 ≤ ‖p‖ := by
    have h1 : ‖A_pt‖ - ‖p - A_pt‖ ≤ ‖p‖ := by
      have h := norm_sub_norm_le A_pt (A_pt - p)
      simpa [sub_sub_cancel, norm_sub_rev] using h
    calc ‖q‖ / 2
        = (1 / 2) * ‖q‖ := by ring
      _ ≤ (189 / 320) * ‖q‖ := mul_le_mul_of_nonneg_right (by norm_num) hq_norm_pos.le
      _ = (63 / 64) * (3 / 5 * ‖q‖) := by ring
      _ ≤ (63 / 64) * ‖A_pt‖ := mul_le_mul_of_nonneg_left hA_lo (by norm_num)
      _ = ‖A_pt‖ - ‖A_pt‖ / 64 := by ring
      _ ≤ ‖A_pt‖ - ‖p - A_pt‖ := sub_le_sub_left hnear _
      _ ≤ ‖p‖ := h1
  have hp_325 : ‖p‖ ≤ (325 / 256) * ‖Q‖ := by
    calc ‖p‖ = ‖(p - A_pt) + A_pt‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - A_pt‖ + ‖A_pt‖ := norm_add_le _ _
      _ ≤ ‖A_pt‖ / 64 + ‖A_pt‖ := add_le_add hnear le_rfl
      _ = (65 / 64) * ‖A_pt‖ := by ring
      _ ≤ (65 / 64) * (5 / 4 * ‖Q‖) := mul_le_mul_of_nonneg_left hA_hi (by norm_num)
      _ = (325 / 256) * ‖Q‖ := by ring
  have hp_hi : ‖p‖ ≤ 2 * ‖Q‖ :=
    hp_325.trans (mul_le_mul_of_nonneg_right (by norm_num) hQ_pos.le)
  have hp_lt_16R : ‖p‖ < 16 * R := by
    calc ‖p‖ ≤ (325 / 256) * ‖Q‖ := hp_325
      _ ≤ (325 / 256) * (4 * 2 * R) := mul_le_mul_of_nonneg_left hQR (by norm_num)
      _ = (325 / 32) * R := by ring
      _ < 16 * R := mul_lt_mul_of_pos_right (by norm_num) hR_pos
  have hp_le_32R : ‖p‖ ≤ 2 * (16 * R) :=
    hp_lt_16R.le.trans (le_mul_of_one_le_left h16R_pos.le (by norm_num))
  have hpoly : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle T.geometry.factor_large
      T.geometry.slope_large h16R_pos hp_le_32R hobs
  exact ⟨⟨hpoly, hsec_side.imp id And.left⟩, hp_lo, hp_hi⟩

theorem passagePointB_mem_parameterDomain
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool)
    {q Q p u : ℂ} {R : ℝ} {y : AdditiveBBoundedPoint S}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hp : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
    passagePointB S q Q p y u ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R) := by
  obtain ⟨_, _, _, hprof64, hpar64, _, _⟩ := commonRadii_bounds P
  obtain ⟨hδ_sm, _, hy_χ_prof, _, _, _, _, _, _, hy_η⟩ := boundedPoint_radii_bounds P hc' hcc hy
  have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
  have hθG : T.geometry.threshold < additiveBChargeTheta0 Pc :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 := by
    have : additiveBChargeAngle0 Pc ≤ Pc.angle / 2 := min_le_left _ _
    linarith [Pc.angle_small, additiveBChargeAngle0_pos Pc]
  have hα_sm : additiveBChargeAngle0 Pc ≤ 1 / 512 := by
    have : additiveBChargeAngle0 Pc ≤ 1 / 1024 := min_le_right _ _
    linarith [additiveBChargeAngle0_pos Pc]
  rcases hqQ with ⟨hq_re_θ, h3qQ, _, hq_side, _⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_norm_3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ3 hq_re_θ) (Complex.re_le_norm q)
  have hq_th : T.geometry.threshold < ‖q‖ := lt_trans hθG (lt_of_lt_of_le hq_re_θ (Complex.re_le_norm q))
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hq_inner : q ∈ T.geometry.innerRoom upper ‖q‖ (16 * R) := by
    let u_im : ℝ := if upper then q.im else -q.im
    have hu_side : -(additiveBChargeAngle0 Pc * q.re) < u_im := hq_side
    have hnorm_le_sum : ‖q‖ ≤ q.re + |u_im| := by
      have hsq : ‖q‖ ^ 2 ≤ (q.re + |u_im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have him_sq : q.im * q.im = |u_im| ^ 2 := by cases upper <;> simp [u_im, sq]
        have hpos_prod : 0 ≤ 2 * q.re * |u_im| := by positivity
        linarith
      exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq
    have hobs : T.geometry.obstacle * ‖q‖ - T.geometry.tilt * |q.re| <
        (if upper then q.im else -q.im) := by
      rw [abs_of_pos hq_re_pos]
      change T.geometry.obstacle * ‖q‖ - T.geometry.tilt * q.re < u_im
      have hobs_lt : T.geometry.obstacle * ‖q‖ < (T.geometry.tilt / 4) * ‖q‖ :=
        mul_lt_mul_of_pos_right T.geometry.obstacle_small (by positivity)
      have ht_pos : 0 < T.geometry.tilt := T.geometry.tilt_positive
      have ht_sm : T.geometry.tilt < 1 / 8 := T.geometry.tilt_small
      by_cases hu0 : 0 ≤ u_im
      · have hnorm_u : ‖q‖ ≤ q.re + u_im := by rwa [abs_of_nonneg hu0] at hnorm_le_sum
        have h1 : (T.geometry.tilt / 4) * ‖q‖ ≤ (T.geometry.tilt / 4) * (q.re + u_im) :=
          mul_le_mul_of_nonneg_left hnorm_u (by positivity)
        have h2 : (T.geometry.tilt / 4) * u_im ≤ u_im :=
          (mul_le_mul_of_nonneg_right (by linarith : T.geometry.tilt / 4 ≤ 1) hu0).trans_eq
            (one_mul _)
        have h3 : 0 < T.geometry.tilt * q.re := mul_pos ht_pos hq_re_pos
        linarith [show (T.geometry.tilt / 4) * (q.re + u_im) =
          (1 / 4) * (T.geometry.tilt * q.re) + (T.geometry.tilt / 4) * u_im by ring]
      · replace hu0 : u_im < 0 := lt_of_not_ge hu0
        have habs_u : |u_im| = -u_im := abs_of_neg hu0
        have hu_sm : -u_im < (1 / 512) * q.re :=
          (neg_lt.mp hu_side).trans_le (mul_le_mul_of_nonneg_right hα_sm hq_re_pos.le)
        have hu_tilt : -u_im < (T.geometry.tilt / 64) * q.re :=
          (neg_lt.mp hu_side).trans_le (mul_le_mul_of_nonneg_right hα_tilt hq_re_pos.le)
        have hq_lt_2re : ‖q‖ < 2 * q.re := by linarith
        have h1 : (T.geometry.tilt / 4) * ‖q‖ < (T.geometry.tilt / 4) * (2 * q.re) :=
          mul_lt_mul_of_pos_left hq_lt_2re (by positivity)
        have h2 : 0 < T.geometry.tilt * q.re := mul_pos ht_pos hq_re_pos
        linarith [show (T.geometry.tilt / 4) * (2 * q.re) =
            (1 / 2) * (T.geometry.tilt * q.re) by ring,
          show (T.geometry.tilt / 64) * q.re = (1 / 64) * (T.geometry.tilt * q.re) by ring]
    exact ⟨Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle T.geometry.factor_large
      T.geometry.slope_large h16R_pos (by linarith) hobs, by linarith, by linarith⟩
  have hcc_room := hcc.trans (additiveBChargeCoreFraction_le_roomFraction _)
  have hc'_small : c' ≤ 1 / 4096 := hcc_room.trans (additiveBChargeRoomFraction_le_inv4096_pub _)
  have hc'_anchor : c' * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos_pub (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by positivity
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) := by
      rw [additiveBChargeRoomFraction_eq_pub] at hcc_room
      exact hcc_room.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    have hsum_ge : roomSlowAnchorFactor_pub (additiveBRoomData S) ≤
        (roomSlowPathFactor_pub (additiveBRoomData S) +
          roomSlowAnchorFactor_pub (additiveBRoomData S) +
          roomOuterRightFactor_pub (additiveBRoomData S) +
          roomFastPathFactor_pub (additiveBRoomData S)) *
          (1 + max 0 (additiveBRoomData S).boundRatio) :=
      calc roomSlowAnchorFactor_pub (additiveBRoomData S)
          ≤ (roomSlowPathFactor_pub (additiveBRoomData S) +
              roomSlowAnchorFactor_pub (additiveBRoomData S) +
              roomOuterRightFactor_pub (additiveBRoomData S) +
              roomFastPathFactor_pub (additiveBRoomData S)) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hbr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) hc'.le)
    linarith [show 2048 * c' * ((roomSlowPathFactor_pub (additiveBRoomData S) +
          roomSlowAnchorFactor_pub (additiveBRoomData S) +
          roomOuterRightFactor_pub (additiveBRoomData S) +
          roomFastPathFactor_pub (additiveBRoomData S)) *
          (1 + max 0 (additiveBRoomData S).boundRatio)) =
        c' * (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
          roomSlowAnchorFactor_pub (additiveBRoomData S) +
          roomOuterRightFactor_pub (additiveBRoomData S) +
          roomFastPathFactor_pub (additiveBRoomData S)) *
          (1 + max 0 (additiveBRoomData S).boundRatio)) by ring,
      show 2048 * c' * roomSlowAnchorFactor_pub (additiveBRoomData S) =
        2048 * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
  have hy_δ_prof : ‖y.1‖ < 7 / 4 * c' * P.profileRadius := by
    have hM_prof : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    exact lt_of_lt_of_le (by simpa [mul_assoc] using hy.1)
      (mul_le_mul_of_nonneg_left hM_prof (by positivity))
  refine ⟨hq_th, h4qR, hq_inner, Or.inl (Or.inl hp), ⟨?_, ?_⟩, hu⟩
  · rw [pi_norm_lt_iff T.profileRadius_positive]
    intro i
    have hslot_left : (passagePointB S q Q p y u).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
        Fin.append
          (fun j : Fin S.slow.count =>
            if 0 < S.slow.exponent j then
              y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
            else y.2.1 j)
          (fun _ : Fin 1 => y.1) i := by
      simp [passagePointB, Fin.append_left]
    rw [hslot_left]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight, Fin.append_left]
      simp only [Fin.append_left, hw_eq]
      by_cases hpos : 0 < S.slow.exponent j
      · simp only [hpos, ↓reduceIte]
        let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
        have hrj_pos : 0 < rj := Rat.cast_pos.mpr hpos
        have hexp_norm : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)‖ =
            Real.exp (-rj * Real.log ‖Q‖) := by
          rw [Complex.norm_exp]; congr 1
          have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
          simp [rj, Complex.mul_re, Complex.log_re]
        have hrpow_norm : ‖(Real.rpow (16 * R) rj : ℂ)‖ = Real.exp (Real.log (16 * R) * rj) := by
          change ‖(((16 * R : ℝ) ^ rj : ℝ) : ℂ)‖ = Real.exp (Real.log (16 * R) * rj)
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg h16R_pos.le rj),
            Real.rpow_def_of_pos h16R_pos rj]
        have hprod_exp : Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤
            Real.rpow 128 |rj| := by
          change Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤ (128 : ℝ) ^ |rj|
          rw [← Real.exp_add, abs_of_pos hrj_pos,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 128) rj]
          apply Real.exp_le_exp.mpr
          rw [show -rj * Real.log ‖Q‖ + Real.log (16 * R) * rj =
              rj * Real.log (16 * R / ‖Q‖) by rw [Real.log_div h16R_pos.ne' hQ_pos.ne']; ring]
          have hdiv_le : 16 * R / ‖Q‖ ≤ 128 := (div_le_iff₀ hQ_pos).mpr (by linarith)
          exact (mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos h16R_pos hQ_pos) hdiv_le) hrj_pos.le).trans_eq (mul_comm _ _)
        have hfac_le : Real.rpow 128 |rj| ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) := by
          unfold roomSlowAnchorFactor_pub additiveBRoomData; dsimp only
          have hmem : Real.rpow 128 |rj| ≤
              ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
          (norm_le_pi_norm y.2.1 j).trans hy_χ_prof.le
        rw [norm_mul, norm_mul, hexp_norm]
        change ‖y.2.1 j‖ * Real.exp (-rj * Real.log ‖Q‖) * ‖(Real.rpow (16 * R) rj : ℂ)‖ < _
        rw [hrpow_norm, mul_assoc]
        calc ‖y.2.1 j‖ * (Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj))
            ≤ (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) :=
              mul_le_mul hj_norm (hprod_exp.trans hfac_le)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (mul_nonneg (mul_nonneg (by norm_num) hc'.le) P.profileRadius_positive.le)
          _ = 7 / 4 * P.profileRadius * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) := by
              ring
          _ ≤ 7 / 4 * P.profileRadius * (1 / 2048) :=
              mul_le_mul_of_nonneg_left hc'_anchor
                (mul_nonneg (by norm_num) P.profileRadius_positive.le)
          _ < T.profileRadius := by linarith [P.profileRadius_positive]
      · simp only [hpos, ↓reduceIte, mul_one]
        have hc_prof : 7 / 4 * c' * P.profileRadius ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
          mul_le_mul_of_nonneg_right (by linarith) P.profileRadius_positive.le
        exact (norm_le_pi_norm y.2.1 j).trans_lt
          (hy_χ_prof.trans (by linarith [P.profileRadius_positive, hprof64]))
    · have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count k) = -1 := by
        simp [additiveSlowWeight, Fin.append_right]
      have hnot_pos : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [Fin.append_right, hw_eq, hnot_pos, ↓reduceIte, mul_one]
      have hc_prof : 7 / 4 * c' * P.profileRadius ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
        mul_le_mul_of_nonneg_right (by linarith) P.profileRadius_positive.le
      exact hy_δ_prof.trans (by linarith [P.profileRadius_positive, hprof64])
  · have hslot_right : (fun i : Fin S.ordinaryDimension =>
        (passagePointB S q Q p y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
        y.2.2.2.2.2 := by
      funext i; simp [passagePointB, Fin.append_right]
    rw [hslot_right]
    have hc_ord : 7 / 4 * c' * P.ordinaryRadius ≤ 7 / 4 * (1 / 4096) * P.ordinaryRadius :=
      mul_le_mul_of_nonneg_right (by linarith) P.ordinaryRadius_positive.le
    exact hy_η.trans (by linarith [P.ordinaryRadius_positive, hpar64])

/-! ### 3. Star-shaped primitives, superdiagonal ODE solver, and Chen's identity -/

private lemma exists_star_primitive_oneVar {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ (∀ w ∈ U, HasDerivAt F (f w) w) ∧ F s = 0 := by
  have hf2 : AnalyticOnNhd ℂ (fun y : ℂ × ℂ => f y.2) (Set.univ ×ˢ U) :=
    hf.comp ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticOnNhd _) (fun _ hy => hy.2)
  obtain ⟨G, hGan, hGder, hGs⟩ :=
    Hilbert16.AdditiveA.exists_star_primitive (f := fun (_ : ℂ) => f) isOpen_univ hU hs hstar hf2
  refine ⟨G 0, ?_, fun w hw => hGder 0 (mem_univ 0) w hw, hGs 0 (mem_univ 0)⟩
  intro w hw
  exact (hGan (0, w) ⟨mem_univ 0, hw⟩).comp (f := fun z : ℂ => ((0 : ℂ), z))
    (analyticAt_const.prod analyticAt_id)

/-- Holomorphic primitive on a star-shaped open set `U` normalized to vanish at `p₀`. -/
def starPrimitiveAt (U : Set ℂ) (s p₀ : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  open Classical in
  if h : IsOpen U ∧ s ∈ U ∧ (∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U) ∧
      AnalyticOnNhd ℂ f U then
    let F₀ := Classical.choose (exists_star_primitive_oneVar h.1 h.2.1 h.2.2.1 h.2.2.2)
    fun w => F₀ w - F₀ p₀
  else fun _ => 0

theorem starPrimitiveAt_eval_base (U : Set ℂ) (s p₀ : ℂ) (f : ℂ → ℂ) :
    starPrimitiveAt U s p₀ f p₀ = 0 := by
  classical
  unfold starPrimitiveAt
  split_ifs <;> simp

theorem starPrimitiveAt_analytic {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    (p₀ : ℂ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (starPrimitiveAt U s p₀ f) U := by
  classical
  unfold starPrimitiveAt
  split_ifs with h
  · exact (Classical.choose_spec (exists_star_primitive_oneVar h.1 h.2.1 h.2.2.1 h.2.2.2)).1.sub
      analyticOnNhd_const
  · exact absurd ⟨hU, hs, hstar, hf⟩ h

theorem starPrimitiveAt_hasDerivAt {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    (p₀ : ℂ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {w : ℂ} (hw : w ∈ U) :
    HasDerivAt (starPrimitiveAt U s p₀ f) (f w) w := by
  classical
  unfold starPrimitiveAt
  split_ifs with h
  · let F₀ := Classical.choose (exists_star_primitive_oneVar h.1 h.2.1 h.2.2.1 h.2.2.2)
    have hF₀ := Classical.choose_spec (exists_star_primitive_oneVar h.1 h.2.1 h.2.2.1 h.2.2.2)
    simpa [F₀] using (hF₀.2.1 w hw).sub_const (F₀ p₀)
  · exact absurd ⟨hU, hs, hstar, hf⟩ h

theorem eqOn_of_hasDerivAt_eq_on_star {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {f g f' : ℂ → ℂ} (hf : ∀ w ∈ U, HasDerivAt f (f' w) w)
    (hg : ∀ w ∈ U, HasDerivAt g (f' w) w) {p₀ : ℂ} (hp₀ : p₀ ∈ U) (h0 : f p₀ = g p₀) :
    U.EqOn f g := by
  have hStarConvex : StarConvex ℝ s U := by
    intro p hp a b ha hb hab
    have hseg := hstar p hp b ⟨hb, by linarith⟩
    have habC : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (show a = 1 - b by linarith)
    have heq : a • s + b • p = s + (b : ℂ) * (p - s) := by
      change (a : ℂ) * s + (b : ℂ) * p = _
      rw [habC]; ring
    rwa [heq]
  have hPre : IsPreconnected U := (hStarConvex.isPathConnected hs).isConnected.isPreconnected
  have hfD : DifferentiableOn ℂ f U := fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  have hgD : DifferentiableOn ℂ g U := fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hder : U.EqOn (deriv f) (deriv g) := fun w hw => by rw [(hf w hw).deriv, (hg w hw).deriv]
  exact hU.eqOn_of_deriv_eq hPre hfD hgD hder hp₀ h0

/-- Superdiagonal `(L + 1) × (L + 1)` matrix with entries `a e p` at `(e, e + 1)`. -/
def superdiagMatrix {L : ℕ} (a : Fin L → ℂ → ℂ) (p : ℂ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  fun i j => if h : i.val + 1 = j.val then a ⟨i.val, by omega⟩ p else 0

theorem superdiagMatrix_apply_eq {L : ℕ} (a : Fin L → ℂ → ℂ) (p : ℂ) (e : Fin L) :
    superdiagMatrix a p (Fin.castSucc e) (Fin.succ e) = a e p := by
  unfold superdiagMatrix
  simp

theorem superdiagMatrix_eq_zero_of_ne {L : ℕ} (a : Fin L → ℂ → ℂ) (p : ℂ)
    {i j : Fin (L + 1)} (h : i.val + 1 ≠ j.val) :
    superdiagMatrix a p i j = 0 := by
  unfold superdiagMatrix
  simp [h]

/-- Picard iteration for `dΨ/dp = superdiagMatrix a p * Ψ` normalized by `C₀` at `p₀`. -/
def superdiagODEIter {L : ℕ} (U : Set ℂ) (s p₀ : ℂ) (a : Fin L → ℂ → ℂ)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    ℕ → ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ
  | 0 => fun _ => C₀
  | r + 1 => fun p i k =>
      C₀ i k + starPrimitiveAt U s p₀
        (fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
          superdiagODEIter U s p₀ a C₀ r z m k) p

/-- Exact solution of `dΨ/dp = superdiagMatrix a p * Ψ` on `U` with `Ψ p₀ = C₀`. -/
def superdiagODESolve {L : ℕ} (U : Set ℂ) (s p₀ : ℂ) (a : Fin L → ℂ → ℂ)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  superdiagODEIter U s p₀ a C₀ L

theorem superdiagODESolve_eval_base {L : ℕ} (U : Set ℂ) (s p₀ : ℂ) (a : Fin L → ℂ → ℂ)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    superdiagODESolve U s p₀ a C₀ p₀ = C₀ := by
  unfold superdiagODESolve
  cases L with
  | zero => rfl
  | succ r =>
      ext i k
      simp [superdiagODEIter, starPrimitiveAt_eval_base]

private lemma superdiagODEIter_analytic {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    (p₀ : ℂ) {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    ∀ r (i k : Fin (L + 1)),
      AnalyticOnNhd ℂ (fun p => superdiagODEIter U s p₀ a C₀ r p i k) U := by
  intro r
  induction r with
  | zero => intro i k; exact analyticOnNhd_const
  | succ r ih =>
      intro i k
      have hsum : AnalyticOnNhd ℂ
          (fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
            superdiagODEIter U s p₀ a C₀ r z m k) U := by
        intro z hz
        refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
        unfold superdiagMatrix
        split_ifs with hm
        · exact (ha ⟨i.val, by omega⟩ z hz).mul (ih m k z hz)
        · exact analyticAt_const.mul (ih m k z hz)
      exact analyticOnNhd_const.add (starPrimitiveAt_analytic hU hs hstar p₀ hsum)

theorem superdiagODESolve_analytic {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    (p₀ : ℂ) {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (i k : Fin (L + 1)) :
    AnalyticOnNhd ℂ (fun p => superdiagODESolve U s p₀ a C₀ p i k) U :=
  superdiagODEIter_analytic hU hs hstar p₀ ha C₀ L i k

private lemma superdiagODEIter_stabilize {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {p₀ : ℂ} (hp₀ : p₀ ∈ U) {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    ∀ r (i k : Fin (L + 1)), L - i.val ≤ r →
      ∀ p ∈ U, superdiagODEIter U s p₀ a C₀ (r + 1) p i k =
        superdiagODEIter U s p₀ a C₀ r p i k := by
  intro r
  induction r with
  | zero =>
      intro i k hi p hp
      have hiL : i.val = L := by omega
      let f₀ : ℂ → ℂ := fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
        superdiagODEIter U s p₀ a C₀ 0 z m k
      have hf₀_zero : f₀ = fun _ => 0 := by
        ext z
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne : i.val + 1 ≠ m.val := by omega
        rw [superdiagMatrix_eq_zero_of_ne a z hne, zero_mul]
      have hprim0 : U.EqOn (starPrimitiveAt U s p₀ (fun _ => 0)) (fun _ => 0) :=
        eqOn_of_hasDerivAt_eq_on_star hU hs hstar (f' := fun _ => 0)
          (fun w hw => starPrimitiveAt_hasDerivAt hU hs hstar p₀ analyticOnNhd_const hw)
          (fun w _ => hasDerivAt_const w 0) hp₀ (starPrimitiveAt_eval_base U s p₀ _)
      change C₀ i k + starPrimitiveAt U s p₀ f₀ p = C₀ i k
      rw [hf₀_zero, hprim0 hp, add_zero]
  | succ r ih =>
      intro i k hi p hp
      let f₁ : ℂ → ℂ := fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
        superdiagODEIter U s p₀ a C₀ (r + 1) z m k
      let f₀ : ℂ → ℂ := fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
        superdiagODEIter U s p₀ a C₀ r z m k
      have hf₁_an : AnalyticOnNhd ℂ f₁ U := by
        intro z hz
        refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
        unfold superdiagMatrix
        split_ifs with hm
        · exact (ha ⟨i.val, by omega⟩ z hz).mul
            (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ (r + 1) m k z hz)
        · exact analyticAt_const.mul
            (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ (r + 1) m k z hz)
      have hf₀_an : AnalyticOnNhd ℂ f₀ U := by
        intro z hz
        refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
        unfold superdiagMatrix
        split_ifs with hm
        · exact (ha ⟨i.val, by omega⟩ z hz).mul
            (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ r m k z hz)
        · exact analyticAt_const.mul
            (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ r m k z hz)
      have hf_eq : ∀ z ∈ U, f₁ z = f₀ z := by
        intro z hz
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : i.val + 1 = m.val
        · rw [ih m k (by omega) z hz]
        · rw [superdiagMatrix_eq_zero_of_ne a z hm, zero_mul, zero_mul]
      have hprim_eq : U.EqOn (starPrimitiveAt U s p₀ f₁) (starPrimitiveAt U s p₀ f₀) := by
        refine eqOn_of_hasDerivAt_eq_on_star hU hs hstar (f' := f₀)
          (fun w hw => ?_) (fun w hw => starPrimitiveAt_hasDerivAt hU hs hstar p₀ hf₀_an hw)
          hp₀ (by rw [starPrimitiveAt_eval_base, starPrimitiveAt_eval_base])
        rw [← hf_eq w hw]
        exact starPrimitiveAt_hasDerivAt hU hs hstar p₀ hf₁_an hw
      change C₀ i k + starPrimitiveAt U s p₀ f₁ p = C₀ i k + starPrimitiveAt U s p₀ f₀ p
      rw [hprim_eq hp]

theorem superdiagODESolve_hasDerivAt {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {p₀ : ℂ} (hp₀ : p₀ ∈ U) {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    (C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) {p : ℂ} (hp : p ∈ U)
    (i k : Fin (L + 1)) :
    HasDerivAt (fun z => superdiagODESolve U s p₀ a C₀ z i k)
      ((superdiagMatrix a p * superdiagODESolve U s p₀ a C₀ p) i k) p := by
  let f : ℂ → ℂ := fun z => ∑ m : Fin (L + 1), superdiagMatrix a z i m *
    superdiagODEIter U s p₀ a C₀ L z m k
  have hf_an : AnalyticOnNhd ℂ f U := by
    intro z hz
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
    unfold superdiagMatrix
    split_ifs with hm
    · exact (ha ⟨i.val, by omega⟩ z hz).mul
        (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ L m k z hz)
    · exact analyticAt_const.mul
        (superdiagODEIter_analytic hU hs hstar p₀ ha C₀ L m k z hz)
  have hd1 : HasDerivAt (fun z => superdiagODEIter U s p₀ a C₀ (L + 1) z i k) (f p) p := by
    simpa [superdiagODEIter, f] using
      (starPrimitiveAt_hasDerivAt hU hs hstar p₀ hf_an hp).const_add (C₀ i k)
  have hev : (fun z => superdiagODEIter U s p₀ a C₀ (L + 1) z i k) =ᶠ[𝓝 p]
      (fun z => superdiagODESolve U s p₀ a C₀ z i k) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun z hz =>
      superdiagODEIter_stabilize hU hs hstar hp₀ ha C₀ L i k (Nat.sub_le L i.val) z hz
  exact (hd1.congr_of_eventuallyEq hev.symm).congr_deriv (by simp [f, superdiagODESolve, Matrix.mul_apply])

theorem superdiagODE_unique {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {a : Fin L → ℂ → ℂ} {X Y : ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hX : ∀ p ∈ U, ∀ i k, HasDerivAt (fun z => X z i k) ((superdiagMatrix a p * X p) i k) p)
    (hY : ∀ p ∈ U, ∀ i k, HasDerivAt (fun z => Y z i k) ((superdiagMatrix a p * Y p) i k) p)
    {p₁ : ℂ} (hp₁ : p₁ ∈ U) (h₁ : X p₁ = Y p₁) :
    ∀ p ∈ U, X p = Y p := by
  have hrow : ∀ d : ℕ, ∀ i k : Fin (L + 1), L - i.val = d → ∀ p ∈ U, X p i k = Y p i k := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro i k hd p hp
        have hder_eq : ∀ w ∈ U, ((superdiagMatrix a w * X w) i k) =
            ((superdiagMatrix a w * Y w) i k) := by
          intro w hw
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : i.val + 1 = m.val
          · rw [ih (L - m.val) (by omega) m k rfl w hw]
          · rw [superdiagMatrix_eq_zero_of_ne a w hm, zero_mul, zero_mul]
        exact eqOn_of_hasDerivAt_eq_on_star hU hs hstar
          (f' := fun w => (superdiagMatrix a w * Y w) i k)
          (fun w hw => (hX w hw i k).congr_deriv (hder_eq w hw))
          (fun w hw => hY w hw i k) hp₁ (congr_fun (congr_fun h₁ i) k) hp
  intro p hp
  ext i k
  exact hrow (L - i.val) i k rfl p hp

theorem superdiagODESolve_unitUpperTriangular {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ}
    (hs : s ∈ U) (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {p₀ : ℂ} (hp₀ : p₀ ∈ U) {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    {C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hdiag : ∀ i, C₀ i i = 1) (hlow : ∀ i k, k < i → C₀ i k = 0)
    {p : ℂ} (hp : p ∈ U) :
    (∀ i, superdiagODESolve U s p₀ a C₀ p i i = 1) ∧
    (∀ i k, k < i → superdiagODESolve U s p₀ a C₀ p i k = 0) ∧
    (superdiagODESolve U s p₀ a C₀ p).det = 1 ∧
    IsUnit (superdiagODESolve U s p₀ a C₀ p).det := by
  let Ψ := superdiagODESolve U s p₀ a C₀
  have hlow_all : ∀ k i : Fin (L + 1), k < i → ∀ w ∈ U, Ψ w i k = 0 := by
    intro k i hki
    have hstep : ∀ d : ℕ, ∀ j : Fin (L + 1), L - j.val = d → k < j → ∀ w ∈ U, Ψ w j k = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro j hd hkj w hw
          have hder0 : ∀ z ∈ U, (superdiagMatrix a z * Ψ z) j k = 0 := by
            intro z hz
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun m _ => ?_
            by_cases hm : j.val + 1 = m.val
            · have hkm : k < m := Fin.lt_def.mpr (by omega)
              rw [ih (L - m.val) (by omega) m rfl hkm z hz, mul_zero]
            · rw [superdiagMatrix_eq_zero_of_ne a z hm, zero_mul]
          exact eqOn_of_hasDerivAt_eq_on_star hU hs hstar (f' := fun _ => 0)
            (fun z hz => (superdiagODESolve_hasDerivAt hU hs hstar hp₀ ha C₀ hz j k).congr_deriv
              (hder0 z hz))
            (fun z _ => hasDerivAt_const z 0) hp₀
            (by rw [superdiagODESolve_eval_base]; exact hlow j k hkj) hw
    exact hstep (L - i.val) i rfl hki
  have hdiag_all : ∀ i : Fin (L + 1), ∀ w ∈ U, Ψ w i i = 1 := by
    intro i w hw
    have hder0 : ∀ z ∈ U, (superdiagMatrix a z * Ψ z) i i = 0 := by
      intro z hz
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : i.val + 1 = m.val
      · have him : i < m := Fin.lt_def.mpr (by omega)
        rw [hlow_all i m him z hz, mul_zero]
      · rw [superdiagMatrix_eq_zero_of_ne a z hm, zero_mul]
    exact eqOn_of_hasDerivAt_eq_on_star hU hs hstar (f' := fun _ => 0)
      (fun z hz => (superdiagODESolve_hasDerivAt hU hs hstar hp₀ ha C₀ hz i i).congr_deriv
        (hder0 z hz))
      (fun z _ => hasDerivAt_const z (1 : ℂ)) hp₀
      (by rw [superdiagODESolve_eval_base]; exact hdiag i) hw
  have hbt : (Ψ p).BlockTriangular id := fun i k hki => hlow_all k i hki p hp
  have hdet : (Ψ p).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hbt]
    exact Finset.prod_eq_one fun i _ => hdiag_all i p hp
  exact ⟨fun i => hdiag_all i p hp, fun i k hki => hlow_all k i hki p hp, hdet,
    hdet.symm ▸ isUnit_one⟩

/-- Chen's identity: the solution normalized by `1` at `q` equals `Ψ(p) * (Ψ(q))⁻¹` on `U`. -/
theorem superdiagODE_chen {L : ℕ} {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {q p₀ : ℂ} (hq : q ∈ U) (hp₀ : p₀ ∈ U)
    {a : Fin L → ℂ → ℂ} (ha : ∀ e, AnalyticOnNhd ℂ (a e) U)
    {C₀ : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hdiag : ∀ i, C₀ i i = 1) (hlow : ∀ i k, k < i → C₀ i k = 0)
    {p : ℂ} (hp : p ∈ U) :
    superdiagODESolve U s q a 1 p =
      superdiagODESolve U s p₀ a C₀ p * (superdiagODESolve U s p₀ a C₀ q)⁻¹ := by
  let Φ := superdiagODESolve U s q a 1
  let Ψ := superdiagODESolve U s p₀ a C₀
  obtain ⟨_, _, _, hunit_q⟩ := superdiagODESolve_unitUpperTriangular hU hs hstar hp₀ ha hdiag hlow hq
  have hM_der : ∀ z ∈ U, ∀ i k, HasDerivAt (fun w => (Ψ w * (Ψ q)⁻¹) i k)
      ((superdiagMatrix a z * (Ψ z * (Ψ q)⁻¹)) i k) z := by
    intro z hz i k
    have hsum : HasDerivAt (fun w => ∑ m, Ψ w i m * (Ψ q)⁻¹ m k)
        (∑ m, (superdiagMatrix a z * Ψ z) i m * (Ψ q)⁻¹ m k) z :=
      HasDerivAt.fun_sum fun m _ =>
        (superdiagODESolve_hasDerivAt hU hs hstar hp₀ ha C₀ hz i m).mul_const ((Ψ q)⁻¹ m k)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [Matrix.mul_apply])).congr_deriv ?_
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply]
  have hM_q : Ψ q * (Ψ q)⁻¹ = Φ q := by
    rw [Matrix.mul_nonsing_inv (Ψ q) hunit_q]
    exact (superdiagODESolve_eval_base U s q a 1).symm
  exact superdiagODE_unique hU hs hstar
    (fun z hz i k => superdiagODESolve_hasDerivAt hU hs hstar hq ha 1 hz i k)
    hM_der hq hM_q.symm p hp

/-- Finite Neumann-series inverse of any `(L + 1) × (L + 1)` unit upper-triangular matrix. -/
theorem unitUpperTriangular_inv_eq_sum {L : ℕ} (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hdiag : ∀ i, M i i = 1) (hlow : ∀ i k, k < i → M i k = 0) :
    M⁻¹ = ∑ r ∈ Finset.range (L + 1), (-1 : ℂ) ^ r • (M - 1) ^ r := by
  let N := M - 1
  have hN_strict : ∀ i j : Fin (L + 1), N i j ≠ 0 → i.val < j.val := by
    intro i j hij
    by_contra hnot
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hji | heq
    · have hjlt : j < i := Fin.lt_def.mpr hji
      have h1 : (1 : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) i j = 0 :=
        Matrix.one_apply_ne (ne_of_gt hjlt)
      exact hij (by simp [N, hlow i j hjlt, h1])
    · have hij_eq : i = j := Fin.ext heq.symm
      subst hij_eq
      exact hij (by simp [N, hdiag i])
  have hN_pow : ∀ r : ℕ, ∀ i j : Fin (L + 1), (N ^ r) i j ≠ 0 → i.val + r ≤ j.val := by
    intro r
    induction r with
    | zero =>
        intro i j hij
        have heq : i = j := by
          by_contra hne
          exact hij (by simpa [pow_zero] using Matrix.one_apply_ne hne)
        subst heq; omega
    | succ r ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply] at hij
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
        have h1 := ih i m (left_ne_zero_of_mul hm)
        have h2 := hN_strict m j (right_ne_zero_of_mul hm)
        omega
  have hN_nil : N ^ (L + 1) = 0 := by
    ext i j
    by_contra hne
    have := hN_pow (L + 1) i j hne
    omega
  let S_inv := ∑ r ∈ Finset.range (L + 1), (-1 : ℂ) ^ r • N ^ r
  have hM_eq : M = 1 + N := by simp [N]
  have hprod : M * S_inv = 1 := by
    rw [hM_eq, add_mul, one_mul, Finset.mul_sum]
    have hshift : (∑ x ∈ Finset.range (L + 1), N * ((-1 : ℂ) ^ x • N ^ x)) =
        ∑ x ∈ Finset.range (L + 1), -((-1 : ℂ) ^ (x + 1) • N ^ (x + 1)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm, ← pow_succ', pow_succ (-1 : ℂ), mul_neg_one, neg_smul, neg_neg]
    have htel : ∀ m : ℕ,
        (∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r • N ^ r) +
        (∑ r ∈ Finset.range (m + 1), -((-1 : ℂ) ^ (r + 1) • N ^ (r + 1))) =
        1 - (-1 : ℂ) ^ (m + 1) • N ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
          calc (∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r • N ^ r +
                  (-1 : ℂ) ^ (m + 1) • N ^ (m + 1)) +
                (∑ r ∈ Finset.range (m + 1), -((-1 : ℂ) ^ (r + 1) • N ^ (r + 1)) +
                  -((-1 : ℂ) ^ (m + 2) • N ^ (m + 2)))
              = ((∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r • N ^ r) +
                  (∑ r ∈ Finset.range (m + 1), -((-1 : ℂ) ^ (r + 1) • N ^ (r + 1)))) +
                ((-1 : ℂ) ^ (m + 1) • N ^ (m + 1) + -((-1 : ℂ) ^ (m + 2) • N ^ (m + 2))) := by
                  abel
            _ = (1 - (-1 : ℂ) ^ (m + 1) • N ^ (m + 1)) +
                ((-1 : ℂ) ^ (m + 1) • N ^ (m + 1) + -((-1 : ℂ) ^ (m + 2) • N ^ (m + 2))) := by
                  rw [ih]
            _ = 1 - (-1 : ℂ) ^ (m + 2) • N ^ (m + 2) := by abel
    dsimp only [S_inv]
    rw [hshift, htel L, hN_nil, smul_zero, sub_zero]
  have hbt : M.BlockTriangular id := fun i k hki => hlow i k hki
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hbt]
    exact Finset.prod_eq_one fun i _ => hdiag i
  have hunit : IsUnit M.det := hdet.symm ▸ isUnit_one
  calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ * (M * S_inv) := by rw [hprod]
    _ = (M⁻¹ * M) * S_inv := (Matrix.mul_assoc _ _ _).symm
    _ = S_inv := by rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mul]

/-! ### 4. Weight-lowering basis matrices and vanishing of length-`(n + 1)` words -/

private lemma indexWeight_zero (n : ℕ) : indexWeight (0 : Fin n →₀ ℕ) = 0 := by
  simp [indexWeight]

private lemma indexWeight_add {n : ℕ} (α β : Fin n →₀ ℕ) :
    indexWeight (α + β) = indexWeight α + indexWeight β := by
  unfold indexWeight
  simp_rw [Finsupp.add_apply, mul_add]
  exact Finset.sum_add_distrib

private lemma indexWeight_single {n : ℕ} (i : Fin n) (c : ℕ) :
    indexWeight (Finsupp.single i c) = (i.val + 1) * c := by
  unfold indexWeight
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_eq_same]
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma indexWeight_eq_of_flowSeries_coeff_ne_zero {n m : ℕ} {γ : Fin n →₀ ℕ}
    (h : ((flowSeries n).coeff m).coeff γ ≠ 0) :
    indexWeight γ = m := by
  unfold flowSeries at h
  rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Polynomial.coeff_monomial] at hi
  split_ifs at hi with hm
  · rw [MvPolynomial.coeff_X] at hi
    split_ifs at hi with hγ
    · subst hγ
      rw [indexWeight_single, mul_one, hm]
    · exact absurd rfl hi
  · simp at hi

private lemma indexWeight_eq_of_flowSeries_pow_coeff_ne_zero {n : ℕ} :
    ∀ (l m : ℕ) (γ : Fin n →₀ ℕ),
      (((flowSeries n) ^ l).coeff m).coeff γ ≠ 0 → indexWeight γ = m
  | 0, m, γ, h => by
      rw [pow_zero, Polynomial.coeff_one] at h
      split_ifs at h with hm
      · subst hm
        rw [MvPolynomial.coeff_one] at h
        split_ifs at h with hγ
        · subst hγ; exact indexWeight_zero n
        · exact absurd rfl h
      · simp at h
  | l + 1, m, γ, h => by
      rw [pow_succ, Polynomial.coeff_mul, MvPolynomial.coeff_sum] at h
      obtain ⟨ab, hab, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [MvPolynomial.coeff_mul] at hmul
      obtain ⟨δ, hδ, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
      have h1 := indexWeight_eq_of_flowSeries_pow_coeff_ne_zero l ab.1 δ.1
        (left_ne_zero_of_mul hprod)
      have h2 := indexWeight_eq_of_flowSeries_coeff_ne_zero (right_ne_zero_of_mul hprod)
      have hab_eq : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hδ_eq : δ.1 + δ.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδ
      rw [← hδ_eq, indexWeight_add, h1, h2, hab_eq]

private lemma indexWeight_lt_of_flowRecursion_coeff_ne_zero {n : ℕ} (c : ℕ → ℕ → ℂ)
    (k : Fin n) {γ : Fin n →₀ ℕ} (h : (flowRecursion n c k).coeff γ ≠ 0) :
    indexWeight γ < k.val + 1 := by
  unfold flowRecursion at h
  rw [MvPolynomial.coeff_sum] at h
  obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_sum] at hj_ne
  obtain ⟨l, _, hl_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
  rw [MvPolynomial.coeff_C_mul] at hl_ne
  have hwt := indexWeight_eq_of_flowSeries_pow_coeff_ne_zero l (k.val + 1 - j) γ
    (right_ne_zero_of_mul hl_ne)
  have hj_bounds := Finset.mem_Icc.mp hj
  omega

private lemma indexWeight_lt_of_monomialFlowMatrix_ne_zero {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) ℂ}
    (hF : ∀ k γ, (F k).coeff γ ≠ 0 → indexWeight γ < k.val + 1)
    {α β : Fin n →₀ ℕ} (h : monomialFlowMatrix F α β ≠ 0) :
    indexWeight β < indexWeight α := by
  classical
  unfold monomialFlowMatrix at h
  rw [MvPolynomial.coeff_sum] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_mul] at hk
  obtain ⟨δγ, hδγ, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hpderiv := left_ne_zero_of_mul hprod
  have hFk := right_ne_zero_of_mul hprod
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial] at hpderiv
  split_ifs at hpderiv with hα
  · have hβ : δγ.1 + δγ.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hδγ
    have hγ_lt : indexWeight δγ.2 < k.val + 1 := hF k δγ.2 hFk
    rw [hα, ← hβ, indexWeight_add, indexWeight_add, indexWeight_single, mul_one]
    omega
  · simp at hpderiv

/-- Elementary derivation matrix on `weightedIndices n` with `c j' l' = δ_{j', j + 1} δ_{l', l}`. -/
def basisTransferMatrix (n : ℕ) (j : Fin n) (l : Fin (n + 1)) :
    Matrix (weightedIndices n) (weightedIndices n) ℂ :=
  fun α β =>
    monomialFlowMatrix
      (fun k => flowRecursion n (fun j' l' => if j' = j.val + 1 ∧ l' = l.val then 1 else 0) k)
      α.1 β.1

theorem basisTransferMatrix_weight_lt {n : ℕ} (j : Fin n) (l : Fin (n + 1))
    {α β : weightedIndices n} (h : basisTransferMatrix n j l α β ≠ 0) :
    indexWeight β.1 < indexWeight α.1 :=
  indexWeight_lt_of_monomialFlowMatrix_ne_zero
    (fun k _ hγ => indexWeight_lt_of_flowRecursion_coeff_ne_zero _ k hγ) h

theorem monomialFlowMatrix_flowRecursion_eq_sum (n : ℕ) (c : ℕ → ℕ → ℂ)
    (α β : weightedIndices n) :
    monomialFlowMatrix (fun k => flowRecursion n c k) α.1 β.1 =
      ∑ j : Fin n, ∑ l : Fin (n + 1), c (j.val + 1) l.val * basisTransferMatrix n j l α β := by
  have hrec : ∀ k : Fin n,
      flowRecursion n c k =
        ∑ j : Fin n, ∑ l : Fin (n + 1),
          MvPolynomial.C (c (j.val + 1) l.val) *
            flowRecursion n (fun j' l' => if j' = j.val + 1 ∧ l' = l.val then 1 else 0) k := by
    intro k
    unfold flowRecursion
    have hterm : ∀ j' ∈ Finset.Icc 1 (k.val + 1), ∀ l' ∈ Finset.range (k.val + 2 - j'),
        c j' l' = ∑ j : Fin n, ∑ l : Fin (n + 1),
          c (j.val + 1) l.val * (if j' = j.val + 1 ∧ l' = l.val then 1 else 0) := by
      intro j' hj' l' hl'
      have hj'_bd := Finset.mem_Icc.mp hj'
      have hl'_bd := Finset.mem_range.mp hl'
      let j₀ : Fin n := ⟨j' - 1, by omega⟩
      let l₀ : Fin (n + 1) := ⟨l', by omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single l₀]
        · have hj0 : j₀.val + 1 = j' := by dsimp [j₀]; omega
          have hl0 : l₀.val = l' := rfl
          simp [hj0, hl0]
        · intro l _ hl_ne
          have hne : l' ≠ l.val := fun h => hl_ne (Fin.ext h.symm)
          simp [hne]
        · intro hl0; exact absurd (Finset.mem_univ l₀) hl0
      · intro j _ hj_ne
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : j' ≠ j.val + 1 := by
          intro h
          apply hj_ne
          ext
          dsimp [j₀]
          omega
        simp [hne]
      · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
    calc ∑ j' ∈ Finset.Icc 1 (k.val + 1), ∑ l' ∈ Finset.range (k.val + 2 - j'),
          MvPolynomial.C (c j' l') * ((flowSeries n) ^ l').coeff (k.val + 1 - j')
        = ∑ j' ∈ Finset.Icc 1 (k.val + 1), ∑ l' ∈ Finset.range (k.val + 2 - j'),
            ∑ j : Fin n, ∑ l : Fin (n + 1),
              MvPolynomial.C (c (j.val + 1) l.val) *
                (MvPolynomial.C (if j' = j.val + 1 ∧ l' = l.val then (1 : ℂ) else 0) *
                  ((flowSeries n) ^ l').coeff (k.val + 1 - j')) := by
          refine Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun l' hl' => ?_
          rw [hterm j' hj' l' hl', map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [MvPolynomial.C_mul, mul_assoc]
      _ = ∑ j' ∈ Finset.Icc 1 (k.val + 1),
            ∑ j : Fin n, ∑ l : Fin (n + 1),
              ∑ l' ∈ Finset.range (k.val + 2 - j'),
                MvPolynomial.C (c (j.val + 1) l.val) *
                  (MvPolynomial.C (if j' = j.val + 1 ∧ l' = l.val then (1 : ℂ) else 0) *
                    ((flowSeries n) ^ l').coeff (k.val + 1 - j')) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ l : Fin (n + 1),
            MvPolynomial.C (c (j.val + 1) l.val) *
              ∑ j' ∈ Finset.Icc 1 (k.val + 1), ∑ l' ∈ Finset.range (k.val + 2 - j'),
                MvPolynomial.C (if j' = j.val + 1 ∧ l' = l.val then (1 : ℂ) else 0) *
                  ((flowSeries n) ^ l').coeff (k.val + 1 - j') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => (Finset.mul_sum _ _ _).symm
  unfold basisTransferMatrix monomialFlowMatrix
  rw [MvPolynomial.coeff_sum]
  have hstep : ∀ k : Fin n,
      (MvPolynomial.pderiv k (MvPolynomial.monomial α.1 (1 : ℂ)) * flowRecursion n c k).coeff β.1 =
        ∑ j : Fin n, ∑ l : Fin (n + 1),
          c (j.val + 1) l.val *
            (MvPolynomial.pderiv k (MvPolynomial.monomial α.1 (1 : ℂ)) *
              flowRecursion n (fun j' l' => if j' = j.val + 1 ∧ l' = l.val then 1 else 0) k).coeff
              β.1 := by
    intro k
    rw [hrec k, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm (MvPolynomial.pderiv k (MvPolynomial.monomial α.1 (1 : ℂ)))
      (MvPolynomial.C (c (j.val + 1) l.val)), MvPolynomial.coeff_C_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, ← MvPolynomial.coeff_sum]

/-- Ordered matrix product along a finite word of `(weightedIndices n)`-matrices. -/
def matrixWordProd {n : ℕ} : ∀ {L : ℕ},
    (Fin L → Matrix (weightedIndices n) (weightedIndices n) ℂ) →
      Matrix (weightedIndices n) (weightedIndices n) ℂ
  | 0, _ => 1
  | _ + 1, A => A 0 * matrixWordProd (fun r => A r.succ)

@[simp]
theorem matrixWordProd_zero {n : ℕ}
    (A : Fin 0 → Matrix (weightedIndices n) (weightedIndices n) ℂ) :
    matrixWordProd A = 1 :=
  rfl

@[simp]
theorem matrixWordProd_cons {n L : ℕ}
    (M : Matrix (weightedIndices n) (weightedIndices n) ℂ)
    (A : Fin L → Matrix (weightedIndices n) (weightedIndices n) ℂ) :
    matrixWordProd (Fin.cons M A) = M * matrixWordProd A :=
  rfl

theorem matrixWordProd_weight_le {n : ℕ} : ∀ {L : ℕ}
    {A : Fin L → Matrix (weightedIndices n) (weightedIndices n) ℂ},
    (∀ r α β, A r α β ≠ 0 → indexWeight β.1 < indexWeight α.1) →
    ∀ α β : weightedIndices n, matrixWordProd A α β ≠ 0 → indexWeight β.1 + L ≤ indexWeight α.1
  | 0, _, _, α, β, h => by
      have heq : α = β := by
        by_contra hne
        exact h (Matrix.one_apply_ne hne)
      subst heq; omega
  | L + 1, A, hlt, α, β, h => by
      change (A 0 * matrixWordProd (fun r => A r.succ)) α β ≠ 0 at h
      rw [Matrix.mul_apply] at h
      obtain ⟨γ, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := hlt 0 α γ (left_ne_zero_of_mul hmul)
      have h2 := matrixWordProd_weight_le (fun r => hlt r.succ) γ β (right_ne_zero_of_mul hmul)
      omega

theorem matrixWordProd_eq_zero_of_gt {n L : ℕ} (hL : n < L)
    {A : Fin L → Matrix (weightedIndices n) (weightedIndices n) ℂ}
    (hlt : ∀ r α β, A r α β ≠ 0 → indexWeight β.1 < indexWeight α.1) :
    matrixWordProd A = 0 := by
  ext α β
  by_contra hne
  have hwt := matrixWordProd_weight_le hlt α β hne
  have hα_le : indexWeight α.1 ≤ n := (Finset.mem_filter.mp α.2).2
  omega

/-! ### 5. Balanced drift alphabet, word transport, and anchor-normalized fundamental matrices -/

/-- Unfiltered tuple of indices for a retained drift letter of budget `n`. -/
abbrev DriftLetterTuple (S : AdditiveBSpec) (n : ℕ) :=
  Fin n × Fin (n + 1) ×
    {m : Fin S.left.count → ℕ // m ∈ dummyLeftIndices S n} ×
    {n' : Fin S.right.count → ℕ // n' ∈ dummyRightIndices S n}

/-- Finite alphabet of balanced retained drift letters of budget `n`. -/
def DriftLetter (S : AdditiveBSpec) (n : ℕ) : Type :=
  {t : DriftLetterTuple S n //
    (∑ i, S.left.weight i * t.2.2.1.1 i) = t.1.val + 1 ∧
    (∑ i, S.right.weight i * t.2.2.2.1 i) = t.1.val + 1}

instance (S : AdditiveBSpec) (n : ℕ) : Fintype (DriftLetter S n) :=
  Subtype.fintype _

instance (S : AdditiveBSpec) (n : ℕ) : DecidableEq (DriftLetter S n) :=
  Classical.decEq _

/-- Charge index `j : Fin n` (representing positive charge `j.val + 1`) of a drift letter. -/
def letterJ {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : Fin n := e.1.1

/-- State-derivative order `l : Fin (n + 1)` of a drift letter. -/
def letterL {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : Fin (n + 1) := e.1.2.1

/-- Left fast multi-index of a drift letter. -/
def letterLeft {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : Fin S.left.count → ℕ :=
  e.1.2.2.1.1

/-- Right fast multi-index of a drift letter. -/
def letterRight {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : Fin S.right.count → ℕ :=
  e.1.2.2.2.1

/-- Combined fast multi-index `Fin.append m n'` of a drift letter. -/
def letterIndex {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : AdditiveFastIndex S :=
  Fin.append (letterLeft e) (letterRight e)

/-- Slow-coefficient entry `⟨false, Fin.append m n', l⟩` of a drift letter. -/
def letterEntry {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) : AdditiveBSlowEntry S :=
  ⟨false, letterIndex e, (letterL e).val⟩

theorem letterEntry_eq_leftRequest {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) :
    letterEntry e =
      ⟨false, (AdditiveBTailRequest.left (letterLeft e)).index (letterRight e), (letterL e).val⟩ :=
  rfl

/-- Rational left fast power `∑ i, S.leftPower i * m i` of a drift letter. -/
def letterLeftPower (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℚ :=
  ∑ i, S.leftPower i * (letterLeft e i : ℚ)

/-- Rational right fast power `∑ i, S.rightPower i * n' i` of a drift letter. -/
def letterRightPower (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℚ :=
  ∑ i, S.rightPower i * (letterRight e i : ℚ)

/-- Total rational fast power `κ_e` of a drift letter. -/
def letterFastPower (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℚ :=
  letterLeftPower S e + letterRightPower S e

theorem letterFastPower_eq_additiveFastPower {S : AdditiveBSpec} {n : ℕ} (e : DriftLetter S n) :
    letterFastPower S e = additiveFastPower S (letterIndex e) := by
  unfold letterFastPower letterLeftPower letterRightPower additiveFastPower letterIndex
  simp [Fin.append_left, Fin.append_right]

/-- Rational logarithmic-time degree `κ_e + 1` of a drift letter. -/
def letterDegree (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℚ :=
  letterFastPower S e + 1

/-- Integer numerator of `letterLeftPower S e` over `additiveBDenominator S`. -/
def letterLeftNum (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℤ :=
  ∑ i, ratDenomNum (S.leftPower i) (additiveBDenominator S) * (letterLeft e i : ℤ)

/-- Integer numerator of `letterRightPower S e` over `additiveBDenominator S`. -/
def letterRightNum (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℤ :=
  ∑ i, ratDenomNum (S.rightPower i) (additiveBDenominator S) * (letterRight e i : ℤ)

/-- Integer numerator of `letterDegree S e` over `additiveBDenominator S`. -/
def letterDegreeNum (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) : ℤ :=
  letterLeftNum S e + letterRightNum S e + (additiveBDenominator S : ℤ)

/-- Slow entries of a drift word `w`. -/
def wordEntries {S : AdditiveBSpec} {n L : ℕ} (w : Fin L → DriftLetter S n) :
    Fin L → AdditiveBSlowEntry S :=
  fun r => letterEntry (w r)

/-- Rational degrees `κ + 1` of a drift word `w`. -/
def wordDegrees {S : AdditiveBSpec} {n L : ℕ} (w : Fin L → DriftLetter S n) : Fin L → ℚ :=
  fun r => letterDegree S (w r)

/-- Integer numerator of `slowWordDegree (wordDegrees w) i k` over `additiveBDenominator S`. -/
def wordDegreeNum (S : AdditiveBSpec) {n L : ℕ} (w : Fin L → DriftLetter S n) (i k : ℕ) : ℤ :=
  ∑ r : Fin L, if i ≤ r.val ∧ r.val < k then letterDegreeNum S (w r) else 0

theorem letterLeftNum_div_eq (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) :
    ((letterLeftNum S e : ℤ) : ℂ) / (additiveBDenominator S : ℂ) =
      ((letterLeftPower S e : ℚ) : ℂ) := by
  have hd : 0 < additiveBDenominator S := additiveBDenominator_pos S
  unfold letterLeftNum letterLeftPower
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_right_comm, ratDenomNum_div_eq hd (additiveBDenominator_dvd_left S i)]

theorem letterRightNum_div_eq (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) :
    ((letterRightNum S e : ℤ) : ℂ) / (additiveBDenominator S : ℂ) =
      ((letterRightPower S e : ℚ) : ℂ) := by
  have hd : 0 < additiveBDenominator S := additiveBDenominator_pos S
  unfold letterRightNum letterRightPower
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_right_comm, ratDenomNum_div_eq hd (additiveBDenominator_dvd_right S i)]

theorem letterDegreeNum_div_eq (S : AdditiveBSpec) {n : ℕ} (e : DriftLetter S n) :
    ((letterDegreeNum S e : ℤ) : ℂ) / (additiveBDenominator S : ℂ) =
      ((letterDegree S e : ℚ) : ℂ) := by
  have hd_ne : (additiveBDenominator S : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (additiveBDenominator_pos S).ne'
  unfold letterDegreeNum letterDegree letterFastPower
  push_cast
  rw [add_div, add_div, letterLeftNum_div_eq, letterRightNum_div_eq, div_self hd_ne]

theorem wordDegreeNum_div_eq (S : AdditiveBSpec) {n L : ℕ} (w : Fin L → DriftLetter S n)
    (i k : ℕ) :
    ((wordDegreeNum S w i k : ℤ) : ℂ) / (additiveBDenominator S : ℂ) =
      ((slowWordDegree (wordDegrees w) i k : ℚ) : ℂ) := by
  unfold wordDegreeNum slowWordDegree wordDegrees
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact letterDegreeNum_div_eq S (w r)
  · simp

theorem exp_wordDegree_mul_log_eq_chargePower (S : AdditiveBSpec) {n L : ℕ}
    (w : Fin L → DriftLetter S n) (i k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (((slowWordDegree (wordDegrees w) i k : ℚ) : ℂ) * Complex.log z) =
      chargePower (additiveBDenominator S) (wordDegreeNum S w i k) z := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, wordDegreeNum_div_eq S w i k, mul_comm]

theorem exp_neg_wordDegree_mul_log_eq_chargePower (S : AdditiveBSpec) {n L : ℕ}
    (w : Fin L → DriftLetter S n) (i k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (-((slowWordDegree (wordDegrees w) i k : ℚ) : ℂ) * Complex.log z) =
      chargePower (additiveBDenominator S) (-wordDegreeNum S w i k) z := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Int.cast_neg, neg_div, wordDegreeNum_div_eq S w i k,
    mul_comm]

theorem sum_driftLetter {S : AdditiveBSpec} {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin n → Fin (n + 1) → (Fin S.left.count → ℕ) → (Fin S.right.count → ℕ) → M) :
    (∑ e : DriftLetter S n, F (letterJ e) (letterL e) (letterLeft e) (letterRight e)) =
      ∑ j : Fin n, ∑ l : Fin (n + 1),
        ∑ m ∈ (dummyLeftIndices S n).filter (fun m => (∑ i, S.left.weight i * m i) = j.val + 1),
        ∑ n' ∈ (dummyRightIndices S n).filter (fun n' => (∑ i, S.right.weight i * n' i) = j.val + 1),
          F j l m n' := by
  classical
  let pred : DriftLetterTuple S n → Prop := fun t =>
    (∑ i, S.left.weight i * t.2.2.1.1 i) = t.1.val + 1 ∧
    (∑ i, S.right.weight i * t.2.2.2.1 i) = t.1.val + 1
  change (∑ e : Subtype pred, F e.1.1 e.1.2.1 e.1.2.2.1.1 e.1.2.2.2.1) = _
  rw [← Finset.sum_subtype (Finset.univ.filter pred) (by simp [pred])
    (fun t : DriftLetterTuple S n => F t.1 t.2.1 t.2.2.1.1 t.2.2.2.1), Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ m : {m // m ∈ dummyLeftIndices S n},
      (∑ n' : {n' // n' ∈ dummyRightIndices S n},
        if pred (j, l, m, n') then F j l m.1 n'.1 else 0) =
      ∑ n' ∈ dummyRightIndices S n,
        if (∑ i, S.left.weight i * m.1 i) = j.val + 1 ∧
           (∑ i, S.right.weight i * n' i) = j.val + 1
        then F j l m.1 n' else 0 := by
    intro m
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (dummyRightIndices S n) (fun n' =>
      if (∑ i, S.left.weight i * m.1 i) = j.val + 1 ∧
         (∑ i, S.right.weight i * n' i) = j.val + 1
      then F j l m.1 n' else 0)
  refine (Finset.sum_congr rfl fun m _ => hinner m).trans ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach (dummyLeftIndices S n) (fun m =>
    ∑ n' ∈ dummyRightIndices S n,
      if (∑ i, S.left.weight i * m i) = j.val + 1 ∧
         (∑ i, S.right.weight i * n' i) = j.val + 1
      then F j l m n' else 0)]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : (∑ i, S.left.weight i * m i) = j.val + 1
  · simp [hm]
  · simp [hm]

/-- Passage-independent `(q, Q, y)` scalar factor of a drift letter `e`. -/
def letterScalar (S : AdditiveBSpec) {n : ℕ} (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (e : DriftLetter S n) : ℂ :=
  (((letterL e).val.factorial : ℂ)⁻¹) *
    (fastMonomial y.2.2.1 (letterLeft e) * fastMonomial y.2.2.2.1 (letterRight e)) *
    Complex.exp (-((letterLeftPower S e : ℚ) : ℂ) * Complex.log q) *
    Complex.exp (-((letterRightPower S e : ℚ) : ℂ) * Complex.log Q)

/-- Ordered scalar product `∏ r, letterScalar S q Q y (w r)` of a drift word `w`. -/
def wordScalar (S : AdditiveBSpec) {n : ℕ} (q Q : ℂ) (y : AdditiveBBoundedPoint S) :
    ∀ {L : ℕ}, (Fin L → DriftLetter S n) → ℂ
  | 0, _ => 1
  | _ + 1, w => letterScalar S q Q y (w 0) * wordScalar S q Q y (fun r => w r.succ)

@[simp]
theorem wordScalar_zero (S : AdditiveBSpec) {n : ℕ} (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (w : Fin 0 → DriftLetter S n) :
    wordScalar S q Q y w = 1 :=
  rfl

@[simp]
theorem wordScalar_cons (S : AdditiveBSpec) {n L : ℕ} (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (e : DriftLetter S n) (w : Fin L → DriftLetter S n) :
    wordScalar S q Q y (Fin.cons e w) = letterScalar S q Q y e * wordScalar S q Q y w :=
  rfl

/-- Basis matrix on `weightedIndices n` attached to a drift letter `e`. -/
def letterMatrix {S : AdditiveBSpec} (n : ℕ) (e : DriftLetter S n) :
    Matrix (weightedIndices n) (weightedIndices n) ℂ :=
  basisTransferMatrix n (letterJ e) (letterL e)

/-- Ordered matrix product on `weightedIndices n` attached to a drift word `w`. -/
def wordMatrixProduct {S : AdditiveBSpec} (n : ℕ) {L : ℕ} (w : Fin L → DriftLetter S n) :
    Matrix (weightedIndices n) (weightedIndices n) ℂ :=
  matrixWordProd (fun r => letterMatrix n (w r))

/-- Passage-point kernel `T.entry (letterEntry e) ... * p^{κ_e}` of a drift letter `e`. -/
def letterKernel {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) {n : ℕ}
    (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ)
    (e : DriftLetter S n) (p : ℂ) : ℂ :=
  T.entry (letterEntry e) upper ‖q‖ (16 * R) (passagePointB S q Q p y H) *
    Complex.exp (((letterFastPower S e : ℚ) : ℂ) * Complex.log p)

private lemma fastMonomial_outerLeftProfilesB_one (S : AdditiveBSpec) (q p : ℂ)
    (e_vec : ComplexSpace S.left.count) (m : Fin S.left.count → ℕ) :
    fastMonomial (outerLeftProfilesB S q p e_vec 1) m =
      fastMonomial e_vec m *
        Complex.exp (((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log p) *
        Complex.exp (-((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log q) := by
  unfold fastMonomial outerLeftProfilesB
  have hterm : ∀ i : Fin S.left.count,
      (e_vec i * Complex.exp (((S.leftPower i : ℚ) : ℂ) * (Complex.log p - Complex.log q)) *
          (1 : ℂ) ^ S.left.weight i) ^ m i =
        e_vec i ^ m i *
          Complex.exp ((((S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log p)) *
          Complex.exp (-(((S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log q)) := by
    intro i
    rw [one_pow, mul_one, mul_pow, ← Complex.exp_nat_mul]
    have hsplit : (m i : ℂ) * (((S.leftPower i : ℚ) : ℂ) * (Complex.log p - Complex.log q)) =
        (((S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log p) +
          (-(((S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log q)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← mul_assoc]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  congr 2
  · push_cast; rw [Finset.sum_mul]
  · push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]

private lemma fastMonomial_outerRightProfilesB (S : AdditiveBSpec) (Q p : ℂ)
    (d_vec : ComplexSpace S.right.count) (n' : Fin S.right.count → ℕ) :
    fastMonomial (outerRightProfilesB S Q p d_vec) n' =
      fastMonomial d_vec n' *
        Complex.exp (((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log p) *
        Complex.exp (-((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log Q) := by
  unfold fastMonomial outerRightProfilesB
  have hterm : ∀ i : Fin S.right.count,
      (d_vec i * Complex.exp (((S.rightPower i : ℚ) : ℂ) * (Complex.log p - Complex.log Q))) ^
          n' i =
        d_vec i ^ n' i *
          Complex.exp ((((S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log p)) *
          Complex.exp (-(((S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log Q)) := by
    intro i
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hsplit : (n' i : ℂ) * (((S.rightPower i : ℚ) : ℂ) * (Complex.log p - Complex.log Q)) =
        (((S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log p) +
          (-(((S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log Q)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← mul_assoc]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  congr 2
  · push_cast; rw [Finset.sum_mul]
  · push_cast; rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]

theorem transferMatrix_eq_sum_letters {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (n : ℕ) (upper : Bool) {R : ℝ} {q Q p : ℂ} {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hq_th : T.geometry.threshold < ‖q‖) (h4qR : 4 * ‖q‖ < 16 * R)
    (hdom : passagePointB S q Q p y H ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R)) :
    transferMatrix T n upper R q Q p y H =
      ∑ e : DriftLetter S n,
        (letterScalar S q Q y e * letterKernel T upper R q Q y H e p) • letterMatrix n e := by
  ext α β
  unfold transferMatrix
  rw [monomialFlowMatrix_flowRecursion_eq_sum]
  have hrhs : (∑ e : DriftLetter S n,
      ((letterScalar S q Q y e * letterKernel T upper R q Q y H e p) • letterMatrix n e)) α β =
      ∑ e : DriftLetter S n,
        (letterScalar S q Q y e * letterKernel T upper R q Q y H e p) *
          basisTransferMatrix n (letterJ e) (letterL e) α β := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, letterMatrix]
  rw [hrhs]
  dsimp only [letterScalar, letterKernel, letterLeftPower, letterRightPower, letterFastPower,
    letterEntry, letterIndex]
  rw [sum_driftLetter (fun j l m n' =>
    (((l.val.factorial : ℂ)⁻¹) *
      (fastMonomial y.2.2.1 m * fastMonomial y.2.2.2.1 n') *
      Complex.exp (-((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log q) *
      Complex.exp (-((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log Q) *
      (T.entry ⟨false, Fin.append m n', l.val⟩ upper ‖q‖ (16 * R) (passagePointB S q Q p y H) *
        Complex.exp ((((∑ i, S.leftPower i * (m i : ℚ) : ℚ) +
          (∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℚ) : ℂ) * Complex.log p))) *
    basisTransferMatrix n j l α β)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [driftRecursionCoeff_eq T n upper hq_th h4qR hdom (Nat.succ_le_succ (Nat.zero_le j.val))
    l.val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [fastMonomial_outerLeftProfilesB_one, fastMonomial_outerRightProfilesB]
  have hexp_p :
      Complex.exp ((((∑ i, S.leftPower i * (m i : ℚ) : ℚ) +
        (∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℚ) : ℂ) * Complex.log p) =
      Complex.exp (((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log p) *
        Complex.exp (((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log p) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_p, div_eq_mul_inv]
  ring

theorem letterKernel_analytic {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {n : ℕ} (upper : Bool) {R : ℝ} {q Q : ℂ}
    {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hH : ‖H - (S.stateCenter : ℂ)‖ < T.stateRadius)
    (e : DriftLetter S n) :
    AnalyticOnNhd ℂ (letterKernel T upper R q Q y H e)
      (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) := by
  have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
  have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
    (hqQ.1.trans_le (Complex.re_le_norm q))
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  obtain ⟨hU_open, _, _, _, hU_slit⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
  have hpR := anchor_mem_passagePrincipalPolygon T.geometry upper hq_pos hqR
  obtain ⟨hq_th, _, _⟩ :=
    passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hpR.1 hH
  let Ω : Set (ℂ × ℂ) :=
    passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) ×ˢ
      Metric.ball (S.stateCenter : ℂ) T.stateRadius
  have hΩ_open : IsOpen Ω := hU_open.prod Metric.isOpen_ball
  have hmap_an : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ => passagePointB S q Q pv.1 y pv.2) Ω := by
    intro pv _
    unfold passagePointB
    exact (analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
  have hdrift_an : AnalyticOnNhd ℂ
      (fun pv : ℂ × ℂ => T.driftCoefficient upper ‖q‖ (16 * R) (letterIndex e)
        (passagePointB S q Q pv.1 y pv.2)) Ω :=
    (T.drift_analytic upper ‖q‖ (16 * R) (letterIndex e) hq_th h4qR).comp hmap_an fun pv hpv =>
      (passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hpv.1.1
        (by simpa [Metric.mem_ball, dist_eq_norm] using hpv.2)).2.2
  have hentry_an := analyticOnNhd_iteratedDeriv_snd hΩ_open (letterL e).val hdrift_an
  intro p hp
  have hpH : (p, H) ∈ Ω := ⟨hp, by simpa [Metric.mem_ball, dist_eq_norm] using hH⟩
  have h1 : AnalyticAt ℂ
      (fun z => T.entry (letterEntry e) upper ‖q‖ (16 * R) (passagePointB S q Q z y H)) p := by
    change AnalyticAt ℂ
      (fun z => iteratedDeriv (letterL e).val
        (fun v => T.driftCoefficient upper ‖q‖ (16 * R) (letterIndex e)
          (passagePointB S q Q z y v)) H) p
    exact (hentry_an (p, H) hpH).comp (f := fun z : ℂ => (z, H))
      (analyticAt_id.prod analyticAt_const)
  have h2 : AnalyticAt ℂ
      (fun z => Complex.exp (((letterFastPower S e : ℚ) : ℂ) * Complex.log z)) p :=
    (analyticAt_const.mul (analyticAt_id.clog (hU_slit hp))).cexp
  exact h1.mul h2

theorem isAtomic_letterScalar
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n : ℕ} (e : DriftLetter S n) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ q Q w =>
      letterScalar S q Q (additiveBComplexBounded C w) e) := by
  intro d r θ₀ s₀ α₀ room
  let g : ComplexSpace a → ℂ := fun w =>
    (((letterL e).val.factorial : ℂ)⁻¹) *
      (fastMonomial (additiveBComplexBounded C w).2.2.1 (letterLeft e) *
        fastMonomial (additiveBComplexBounded C w).2.2.2.1 (letterRight e))
  have hg_an : AnalyticOnNhd ℂ g room := by
    let hL_clm : ComplexSpace a →L[ℂ] ComplexSpace S.left.count :=
      (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count) _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp
          ((ContinuousLinearMap.snd ℂ _ _).comp (additiveBComplexBoundedCLM C)))
    let hR_clm : ComplexSpace a →L[ℂ] ComplexSpace S.right.count :=
      (ContinuousLinearMap.fst ℂ (ComplexSpace S.right.count) _).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp
          ((ContinuousLinearMap.snd ℂ _ _).comp
            ((ContinuousLinearMap.snd ℂ _ _).comp (additiveBComplexBoundedCLM C))))
    have h1 : AnalyticOnNhd ℂ
        (fun w => fastMonomial (additiveBComplexBounded C w).2.2.1 (letterLeft e)) room :=
      (fastMonomial_analyticOnNhd (letterLeft e) Set.univ).comp
        (hL_clm.analyticOnNhd room) (fun _ _ => mem_univ _)
    have h2 : AnalyticOnNhd ℂ
        (fun w => fastMonomial (additiveBComplexBounded C w).2.2.2.1 (letterRight e)) room :=
      (fastMonomial_analyticOnNhd (letterRight e) Set.univ).comp
        (hR_clm.analyticOnNhd room) (fun _ _ => mem_univ _)
    exact analyticOnNhd_const.mul (h1.mul h2)
  have hg_bd : ∀ w ∈ room, ‖g w‖ ≤
      P.profileRadius ^ (∑ i, letterLeft e i) * P.profileRadius ^ (∑ i, letterRight e i) := by
    intro w hw
    have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
    rcases hw with ⟨_, _, hy_e, hy_d, _, _⟩
    have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hc_prof : 7 / 4 * c' * P.profileRadius ≤ 7 / 4 * (1 / 4096) * P.profileRadius :=
      mul_le_mul_of_nonneg_right (by linarith) P.profileRadius_positive.le
    have hy_e_prof : ‖(additiveBComplexBounded C w).2.2.1‖ ≤ P.profileRadius := by
      have hlt : ‖(additiveBComplexBounded C w).2.2.1‖ < 7 / 4 * c' * P.profileRadius :=
        lt_of_lt_of_le (by simpa [mul_assoc] using hy_e)
          (mul_le_mul_of_nonneg_left hm_p (by positivity))
      linarith [P.profileRadius_positive]
    have hy_d_le : ‖(additiveBComplexBounded C w).2.2.2.1‖ ≤ P.profileRadius := by
      have hlt : ‖(additiveBComplexBounded C w).2.2.2.1‖ < 7 / 4 * c' * P.profileRadius :=
        lt_of_lt_of_le (by simpa [mul_assoc] using hy_d)
          (mul_le_mul_of_nonneg_left hm_p (by positivity))
      linarith [P.profileRadius_positive]
    have hfac_le : ‖(((letterL e).val.factorial : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _)
    dsimp only [g]
    rw [norm_mul, norm_mul]
    calc ‖(((letterL e).val.factorial : ℂ)⁻¹)‖ *
          (‖fastMonomial (additiveBComplexBounded C w).2.2.1 (letterLeft e)‖ *
            ‖fastMonomial (additiveBComplexBounded C w).2.2.2.1 (letterRight e)‖)
        ≤ 1 * (P.profileRadius ^ (∑ i, letterLeft e i) *
            P.profileRadius ^ (∑ i, letterRight e i)) :=
          mul_le_mul hfac_le
            (mul_le_mul
              (fastMonomial_norm_le P.profileRadius_positive.le hy_e_prof _)
              (fastMonomial_norm_le P.profileRadius_positive.le hy_d_le _)
              (norm_nonneg _) (pow_nonneg P.profileRadius_positive.le _))
            (by positivity) zero_le_one
      _ = P.profileRadius ^ (∑ i, letterLeft e i) *
            P.profileRadius ^ (∑ i, letterRight e i) := one_mul _
  let π : ℤ × ℤ × ℕ × ℕ := (-letterLeftNum S e, -letterRightNum S e, 0, 0)
  have hat := isAtomic_prefactor_analytic (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀)
    (room := room) (upper := upper) π hg_an hg_bd
  refine isAtomic_congr hat 0 fun q Q hqQ _ w _ _ _ _ _ => ?_
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  obtain ⟨hq_ne, hQ_ne, _⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hexp_q : Complex.exp (-((letterLeftPower S e : ℚ) : ℂ) * Complex.log q) =
      chargePower d (-letterLeftNum S e) q := by
    unfold chargePower
    rw [Complex.cpow_def_of_ne_zero hq_ne, Int.cast_neg, neg_div, letterLeftNum_div_eq, mul_comm]
  have hexp_Q : Complex.exp (-((letterRightPower S e : ℚ) : ℂ) * Complex.log Q) =
      chargePower d (-letterRightNum S e) Q := by
    unfold chargePower
    rw [Complex.cpow_def_of_ne_zero hQ_ne, Int.cast_neg, neg_div, letterRightNum_div_eq, mul_comm]
  unfold letterScalar chargePrefactor
  dsimp only [π, g]
  rw [pow_zero, pow_zero, mul_one, mul_one, hexp_q, hexp_Q]
  ring

theorem isAtomic_wordScalar
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n : ℕ} :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∀ {L : ℕ} (w_word : Fin L → DriftLetter S n),
      IsAtomic d r θ₀ s₀ α₀ room upper (fun _ q Q w =>
        wordScalar S q Q (additiveBComplexBounded C w) w_word) := by
  intro d r θ₀ s₀ α₀ room L
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  induction L with
  | zero =>
      intro w_word
      exact isAtomic_one d r θ₀ s₀ α₀ room upper
  | succ L ih =>
      intro w_word
      exact isAtomic_mul hd hr hθ1
        (isAtomic_letterScalar P hc' hcc Pc C upper (w_word 0))
        (ih (fun r => w_word r.succ))

/-- Unipotent word transport matrix normalized by `1` at `q` on `passagePrincipalPolygon`. -/
def wordTransportMatrix {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) {n L : ℕ}
    (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ)
    (w : Fin L → DriftLetter S n) : ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  superdiagODESolve
    (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R))
    (lateralApex upper * (‖q‖ : ℂ))
    q
    (fun r => letterKernel T upper R q Q y H (w r))
    1

/-- Formal anchor matrix at `(R : ℂ)` truncated at order `max 1 ⌊ε * R⌋₊` with reference log `log q`. -/
def wordAnchorMatrix {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {n L : ℕ}
    (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ)
    (w : Fin L → DriftLetter S n) (ε : ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  fun i k =>
    if i = k then 1
    else if k < i then 0
    else (P.formal L (wordEntries w) (wordDegrees w)).truncation i.val k.val (max 1 ⌊ε * R⌋₊)
      (additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
        (passagePointB S q Q (R : ℂ) y H))
      (Complex.log (R : ℂ)) (Complex.log q)

theorem wordAnchorMatrix_unitUpperTriangular {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {n L : ℕ} (upper : Bool) (R : ℝ) (q Q : ℂ)
    (y : AdditiveBBoundedPoint S) (H : ℂ) (w : Fin L → DriftLetter S n) (ε : ℝ) :
    (∀ i, wordAnchorMatrix P upper R q Q y H w ε i i = 1) ∧
    (∀ i k, k < i → wordAnchorMatrix P upper R q Q y H w ε i k = 0) := by
  refine ⟨fun i => by simp [wordAnchorMatrix], fun i k hki => ?_⟩
  have hne : i ≠ k := ne_of_gt hki
  simp [wordAnchorMatrix, hne, hki]

/-- Anchor-normalized word fundamental matrix on `passagePrincipalPolygon` with initial matrix
`wordAnchorMatrix` at `(R : ℂ)`. -/
def wordFundamentalMatrix {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {n L : ℕ}
    (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ)
    (w : Fin L → DriftLetter S n) (ε : ℝ) : ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  superdiagODESolve
    (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R))
    (lateralApex upper * (‖q‖ : ℂ))
    (R : ℂ)
    (fun r => letterKernel T upper R q Q y H (w r))
    (wordAnchorMatrix P upper R q Q y H w ε)

theorem wordTransportMatrix_cons_succ
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {n M : ℕ} (upper : Bool) {R : ℝ} {q Q : ℂ}
    {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hH : ‖H - (S.stateCenter : ℂ)‖ < T.stateRadius)
    (hq_mem : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R))
    (e : DriftLetter S n) (w' : Fin M → DriftLetter S n)
    {p : ℂ} (hp : p ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :
    wordTransportMatrix T upper R q Q y H (Fin.cons e w') p (Fin.succ 0) (Fin.last (M + 1)) =
      wordTransportMatrix T upper R q Q y H w' p 0 (Fin.last M) := by
  have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
  have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
    (hqQ.1.trans_le (Complex.re_le_norm q))
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  obtain ⟨hU, hs, hstar, _, _⟩ := passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
  let ew : Fin (M + 1) → DriftLetter S n := Fin.cons e w'
  have ha_cons : ∀ r : Fin (M + 1),
      AnalyticOnNhd ℂ (letterKernel T upper R q Q y H (ew r))
        (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
    fun r => letterKernel_analytic P hc' hcc Pc upper hqQ hqR hR_up hy hH (ew r)
  have ha_tail : ∀ r : Fin M,
      AnalyticOnNhd ℂ (letterKernel T upper R q Q y H (w' r))
        (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
    fun r => letterKernel_analytic P hc' hcc Pc upper hqQ hqR hR_up hy hH (w' r)
  let X : ℂ → Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
    fun z i k => wordTransportMatrix T upper R q Q y H ew z i.succ k.succ
  have hX_der : ∀ z ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R),
      ∀ i k : Fin (M + 1),
        HasDerivAt (fun w => X w i k)
          ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (w' r)) z * X z) i k) z := by
    intro z hz i k
    have hd := superdiagODESolve_hasDerivAt hU hs hstar hq_mem ha_cons 1 hz i.succ k.succ
    refine hd.congr_deriv ?_
    simp only [Matrix.mul_apply]
    rw [Fin.sum_univ_succ]
    have h0 : superdiagMatrix (fun r => letterKernel T upper R q Q y H (ew r))
        z i.succ 0 = 0 :=
      superdiagMatrix_eq_zero_of_ne _ z (by simp)
    rw [h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : i.val + 1 = m.val
    · let i' : Fin M := ⟨i.val, by omega⟩
      have hi_eq : i = Fin.castSucc i' := Fin.ext rfl
      have hm_eq : m = Fin.succ i' := Fin.ext hm.symm
      have his_eq : i.succ = Fin.castSucc i'.succ := Fin.ext rfl
      have hms_eq : m.succ = Fin.succ i'.succ := Fin.ext (by simp [i', hm])
      rw [his_eq, hms_eq, superdiagMatrix_apply_eq]
      rw [hi_eq, hm_eq, superdiagMatrix_apply_eq]
      have hew_succ : ew i'.succ = w' i' := by simp [ew]
      rw [hew_succ]
      rfl
    · have hm_succ : i.succ.val + 1 ≠ m.succ.val := by simp [hm]
      rw [superdiagMatrix_eq_zero_of_ne _ z hm_succ, superdiagMatrix_eq_zero_of_ne _ z hm,
        zero_mul, zero_mul]
  have hY_der : ∀ z ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R),
      ∀ i k : Fin (M + 1),
        HasDerivAt (fun w => wordTransportMatrix T upper R q Q y H w' w i k)
          ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (w' r)) z *
            wordTransportMatrix T upper R q Q y H w' z) i k) z :=
    fun z hz i k => superdiagODESolve_hasDerivAt hU hs hstar hq_mem ha_tail 1 hz i k
  have hXq : X q = wordTransportMatrix T upper R q Q y H w' q := by
    ext i k
    change wordTransportMatrix T upper R q Q y H ew q i.succ k.succ = _
    unfold wordTransportMatrix
    rw [superdiagODESolve_eval_base, superdiagODESolve_eval_base]
    by_cases hik : i = k
    · subst hik; simp
    · have hsucc : i.succ ≠ k.succ := fun h => hik (Fin.succ_injective _ h)
      rw [Matrix.one_apply_ne hsucc, Matrix.one_apply_ne hik]
  have heq := superdiagODE_unique hU hs hstar hX_der hY_der hq_mem hXq p hp
  have hlast : (Fin.last M).succ = Fin.last (M + 1) := Fin.ext (by simp)
  have heval := congr_fun (congr_fun heq 0) (Fin.last M)
  dsimp only [X, ew] at heval
  rwa [hlast] at heval

/-! ### 6. Word-sum fundamental matrix, Chen factorization, and reduction of `coeff` to words -/

/-- Finite word-sum fundamental matrix of `transferMatrix` on `weightedIndices n`, normalized by
`1` at `q`. -/
def wordSumFundamentalMatrix {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (n : ℕ)
    (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) (p : ℂ) :
    Matrix (weightedIndices n) (weightedIndices n) ℂ :=
  ∑ L ∈ Finset.range (n + 1), ∑ w : Fin L → DriftLetter S n,
    (wordScalar S q Q y w * wordTransportMatrix T upper R q Q y H w p 0 (Fin.last L)) •
      wordMatrixProduct n w

theorem wordSumFundamentalMatrix_eval_q {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (n : ℕ) (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (H : ℂ) :
    wordSumFundamentalMatrix T n upper R q Q y H q = 1 := by
  unfold wordSumFundamentalMatrix
  rw [Finset.sum_range_succ']
  have hpos : ∑ M ∈ Finset.range n, ∑ w : Fin (M + 1) → DriftLetter S n,
      (wordScalar S q Q y w *
        wordTransportMatrix T upper R q Q y H w q 0 (Fin.last (M + 1))) •
        wordMatrixProduct n w = 0 := by
    refine Finset.sum_eq_zero fun M _ => Finset.sum_eq_zero fun w _ => ?_
    have h0 : wordTransportMatrix T upper R q Q y H w q 0 (Fin.last (M + 1)) = 0 := by
      unfold wordTransportMatrix
      rw [superdiagODESolve_eval_base]
      exact Matrix.one_apply_ne (by simp)
    rw [h0, mul_zero, zero_smul]
  rw [hpos, zero_add, Fintype.sum_unique]
  have h1 : wordTransportMatrix T upper R q Q y H
      (default : Fin 0 → DriftLetter S n) q 0 (Fin.last 0) = 1 := by
    unfold wordTransportMatrix
    rw [superdiagODESolve_eval_base]
    have hlast0 : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [hlast0]
    exact Matrix.one_apply_eq 0
  rw [wordScalar_zero, h1, mul_one, one_smul]
  exact matrixWordProd_zero _

theorem wordSumFundamentalMatrix_hasDerivAt
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (n : ℕ) (upper : Bool) {R : ℝ} {q Q : ℂ}
    {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hH : ‖H - (S.stateCenter : ℂ)‖ < T.stateRadius)
    (hq_mem : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R))
    {p : ℂ} (hp : p ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R))
    (α β : weightedIndices n) :
    HasDerivAt (fun z => wordSumFundamentalMatrix T n upper R q Q y H z α β)
      ((transferMatrix T n upper R q Q p y H *
        wordSumFundamentalMatrix T n upper R q Q y H p) α β) p := by
  have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
  have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
    (hqQ.1.trans_le (Complex.re_le_norm q))
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  obtain ⟨hU, hs, hstar, _, _⟩ := passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
  have hsum_der : HasDerivAt
      (fun z => ∑ L ∈ Finset.range (n + 1), ∑ w : Fin L → DriftLetter S n,
        wordScalar S q Q y w *
          wordTransportMatrix T upper R q Q y H w z 0 (Fin.last L) *
          wordMatrixProduct n w α β)
      (∑ L ∈ Finset.range (n + 1), ∑ w : Fin L → DriftLetter S n,
        wordScalar S q Q y w *
          ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (w r)) p *
            wordTransportMatrix T upper R q Q y H w p) 0 (Fin.last L)) *
          wordMatrixProduct n w α β) p := by
    refine HasDerivAt.fun_sum fun L _ => HasDerivAt.fun_sum fun w _ => ?_
    have ha_w : ∀ r : Fin L,
        AnalyticOnNhd ℂ (letterKernel T upper R q Q y H (w r))
          (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
      fun r => letterKernel_analytic P hc' hcc Pc upper hqQ hqR hR_up hy hH (w r)
    exact ((superdiagODESolve_hasDerivAt hU hs hstar hq_mem ha_w 1 hp 0 (Fin.last L)).const_mul
      (wordScalar S q Q y w)).mul_const (wordMatrixProduct n w α β)
  have hfun_eq : (fun z => wordSumFundamentalMatrix T n upper R q Q y H z α β) =
      fun z => ∑ L ∈ Finset.range (n + 1), ∑ w : Fin L → DriftLetter S n,
        wordScalar S q Q y w *
          wordTransportMatrix T upper R q Q y H w z 0 (Fin.last L) *
          wordMatrixProduct n w α β := by
    ext z
    simp [wordSumFundamentalMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun_eq]
  refine hsum_der.congr_deriv ?_
  rw [Finset.sum_range_succ']
  have hL0 : ∑ w : Fin 0 → DriftLetter S n,
      wordScalar S q Q y w *
        ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (w r)) p *
          wordTransportMatrix T upper R q Q y H w p) 0 (Fin.last 0)) *
        wordMatrixProduct n w α β = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    have h0 : (superdiagMatrix (fun r => letterKernel T upper R q Q y H (w r)) p *
        wordTransportMatrix T upper R q Q y H w p) 0 (Fin.last 0) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [superdiagMatrix_eq_zero_of_ne _ p (by omega), zero_mul]
    rw [h0, mul_zero, zero_mul]
  rw [hL0, add_zero]
  have hstep : ∀ M ∈ Finset.range n,
      (∑ w : Fin (M + 1) → DriftLetter S n,
        wordScalar S q Q y w *
          ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (w r)) p *
            wordTransportMatrix T upper R q Q y H w p) 0 (Fin.last (M + 1))) *
          wordMatrixProduct n w α β) =
      ∑ e : DriftLetter S n, ∑ w' : Fin M → DriftLetter S n,
        (letterScalar S q Q y e * letterKernel T upper R q Q y H e p) *
          (wordScalar S q Q y w' *
            wordTransportMatrix T upper R q Q y H w' p 0 (Fin.last M)) *
          (letterMatrix n e * wordMatrixProduct n w') α β := by
    intro M _
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (M + 1) => DriftLetter S n)) _ _
      (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w' _ => ?_
    let ew : Fin (M + 1) → DriftLetter S n := Fin.cons e w'
    change wordScalar S q Q y ew *
        ((superdiagMatrix (fun r => letterKernel T upper R q Q y H (ew r)) p *
          wordTransportMatrix T upper R q Q y H ew p) 0 (Fin.last (M + 1))) *
        wordMatrixProduct n ew α β = _
    have hmul0 : (superdiagMatrix (fun r => letterKernel T upper R q Q y H (ew r)) p *
        wordTransportMatrix T upper R q Q y H ew p) 0 (Fin.last (M + 1)) =
        letterKernel T upper R q Q y H e p *
          wordTransportMatrix T upper R q Q y H w' p 0 (Fin.last M) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.succ 0)]
      · have hcast : (0 : Fin (M + 2)) = Fin.castSucc (0 : Fin (M + 1)) := rfl
        rw [hcast, superdiagMatrix_apply_eq]
        have hew0 : ew 0 = e := by simp [ew]
        rw [hew0, wordTransportMatrix_cons_succ P hc' hcc Pc upper hqQ hqR hR_up hy hH hq_mem e w' hp]
      · intro m _ hm
        have hne : (0 : Fin (M + 2)).val + 1 ≠ m.val := by
          intro h
          apply hm
          exact Fin.ext h.symm
        rw [superdiagMatrix_eq_zero_of_ne _ p hne, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hprod_mat : wordMatrixProduct n ew =
        letterMatrix n e * wordMatrixProduct n w' := by
      unfold wordMatrixProduct
      have hcons_fn : (fun r : Fin (M + 1) => letterMatrix n (ew r)) =
          Fin.cons (letterMatrix n e) (fun r => letterMatrix n (w' r)) := by
        funext r
        exact Fin.cases rfl (fun _ => rfl) r
      rw [hcons_fn, matrixWordProd_cons]
    have hsc : wordScalar S q Q y ew = letterScalar S q Q y e * wordScalar S q Q y w' := rfl
    rw [hsc, hmul0, hprod_mat]
    ring
  rw [Finset.sum_congr rfl hstep]
  obtain ⟨hq_th, _, hdom_p⟩ :=
    passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hp.1 hH
  rw [transferMatrix_eq_sum_letters T n upper hq_th h4qR hdom_p]
  unfold wordSumFundamentalMatrix
  rw [Finset.sum_range_succ _ n]
  have htail_zero :
      (∑ e : DriftLetter S n,
        (letterScalar S q Q y e * letterKernel T upper R q Q y H e p) • letterMatrix n e) *
      (∑ w' : Fin n → DriftLetter S n,
        (wordScalar S q Q y w' *
          wordTransportMatrix T upper R q Q y H w' p 0 (Fin.last n)) •
          wordMatrixProduct n w') = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [smul_mul_smul_comm]
    have hmat0 : letterMatrix n e * wordMatrixProduct n w' = 0 := by
      let ew : Fin (n + 1) → DriftLetter S n := Fin.cons e w'
      have hcons_eq : letterMatrix n e * wordMatrixProduct n w' =
          matrixWordProd (fun r : Fin (n + 1) => letterMatrix n (ew r)) := by
        unfold wordMatrixProduct
        have hcons_fn : (fun r : Fin (n + 1) => letterMatrix n (ew r)) =
            Fin.cons (letterMatrix n e) (fun r => letterMatrix n (w' r)) := by
          funext r
          exact Fin.cases rfl (fun _ => rfl) r
        rw [hcons_fn, matrixWordProd_cons]
      rw [hcons_eq]
      exact matrixWordProd_eq_zero_of_gt (Nat.lt_succ_self n)
        (fun r _ _ hne => basisTransferMatrix_weight_lt _ _ hne)
    rw [hmat0, smul_zero]
  rw [mul_add, htail_zero, add_zero, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]

theorem driftRecursionCoeff_continuousOn
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (n : ℕ) (upper : Bool) {R : ℝ} {q Q : ℂ}
    {y : AdditiveBBoundedPoint S} {H : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc)
      (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hH : ‖H - (S.stateCenter : ℂ)‖ < T.stateRadius)
    (j l : ℕ) :
    ContinuousOn (fun p => driftRecursionCoeff T n upper R q Q p y H j l)
      (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) := by
  let U := passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)
  by_cases hj0 : j = 0
  · subst hj0
    exact (continuousOn_const (c := (0 : ℂ))).congr fun p _ =>
      driftRecursionCoeff_zero T n upper R q Q p y H l
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hθ3 : 3 ≤ additiveBChargeTheta0 Pc := le_max_left 3 Pc.threshold
    have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
      (hqQ.1.trans_le (Complex.re_le_norm q))
    have h4qR : 4 * ‖q‖ < 16 * R := by linarith
    obtain ⟨hU_open, _, _, _, hU_slit⟩ :=
      passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
    have hpR := anchor_mem_passagePrincipalPolygon T.geometry upper hq_pos hqR
    obtain ⟨hq_th, _, _⟩ :=
      passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hpR.1 hH
    let Ω : Set (ℂ × ℂ) := U ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius
    have hΩ_open : IsOpen Ω := hU_open.prod Metric.isOpen_ball
    have hmap_an : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ => passagePointB S q Q pv.1 y pv.2) Ω := by
      intro pv _
      unfold passagePointB
      exact (analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
    have hcont_sum : ContinuousOn
        (fun p => ∑ m ∈ (dummyLeftIndices S n).filter (fun m => (∑ i, S.left.weight i * m i) = j),
          ∑ n' ∈ (dummyRightIndices S n).filter (fun n' => (∑ i, S.right.weight i * n' i) = j),
            (T.entry ⟨false, Fin.append m n', l⟩ upper ‖q‖ (16 * R) (passagePointB S q Q p y H) /
              (l.factorial : ℂ)) *
              fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m *
              fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') U := by
      refine continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n' _ => ?_
      have hdrift_an : AnalyticOnNhd ℂ
          (fun pv : ℂ × ℂ => T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n')
            (passagePointB S q Q pv.1 y pv.2)) Ω :=
        (T.drift_analytic upper ‖q‖ (16 * R) (Fin.append m n') hq_th h4qR).comp hmap_an
          fun pv hpv =>
            (passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hpv.1.1
              (by simpa [Metric.mem_ball, dist_eq_norm] using hpv.2)).2.2
      have hentry_an := analyticOnNhd_iteratedDeriv_snd hΩ_open l hdrift_an
      have h1 : AnalyticOnNhd ℂ
          (fun p => T.entry ⟨false, Fin.append m n', l⟩ upper ‖q‖ (16 * R)
            (passagePointB S q Q p y H) / (l.factorial : ℂ)) U := by
        intro p hp
        have hpH : (p, H) ∈ Ω := ⟨hp, by simpa [Metric.mem_ball, dist_eq_norm] using hH⟩
        have hc : AnalyticAt ℂ
            (fun z => T.entry ⟨false, Fin.append m n', l⟩ upper ‖q‖ (16 * R)
              (passagePointB S q Q z y H)) p := by
          change AnalyticAt ℂ
            (fun z => iteratedDeriv l
              (fun v => T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n')
                (passagePointB S q Q z y v)) H) p
          exact (hentry_an (p, H) hpH).comp (f := fun z : ℂ => (z, H))
            (analyticAt_id.prod analyticAt_const)
        exact hc.mul analyticAt_const
      have h2 : AnalyticOnNhd ℂ
          (fun p => fastMonomial (outerLeftProfilesB S q p y.2.2.1 1) m) U := by
        intro p hp
        have hfn : (fun z => fastMonomial (outerLeftProfilesB S q z y.2.2.1 1) m) =
            fun z => fastMonomial y.2.2.1 m *
              Complex.exp (((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log z) *
              Complex.exp (-((∑ i, S.leftPower i * (m i : ℚ) : ℚ) : ℂ) * Complex.log q) := by
          ext z; exact fastMonomial_outerLeftProfilesB_one S q z y.2.2.1 m
        rw [hfn]
        exact (analyticAt_const.mul
          (analyticAt_const.mul (analyticAt_id.clog (hU_slit hp))).cexp).mul analyticAt_const
      have h3 : AnalyticOnNhd ℂ
          (fun p => fastMonomial (outerRightProfilesB S Q p y.2.2.2.1) n') U := by
        intro p hp
        have hfn : (fun z => fastMonomial (outerRightProfilesB S Q z y.2.2.2.1) n') =
            fun z => fastMonomial y.2.2.2.1 n' *
              Complex.exp (((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log z) *
              Complex.exp (-((∑ i, S.rightPower i * (n' i : ℚ) : ℚ) : ℂ) * Complex.log Q) := by
          ext z; exact fastMonomial_outerRightProfilesB S Q z y.2.2.2.1 n'
        rw [hfn]
        exact (analyticAt_const.mul
          (analyticAt_const.mul (analyticAt_id.clog (hU_slit hp))).cexp).mul analyticAt_const
      exact ((h1.mul h2).mul h3).continuousOn
    refine hcont_sum.congr fun p hp => ?_
    obtain ⟨_, _, hdom_p⟩ :=
      passagePointB_mem_parameterDomain P hc' hcc Pc upper hqQ hqR hR_up hy hp.1 hH
    exact driftRecursionCoeff_eq T n upper hq_th h4qR hdom_p hj1 l

/-- Strict upper-triangular part of a square matrix (`0` on and below the diagonal). -/
def strictUpperMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i k => if i < k then M i k else 0

theorem sub_one_eq_strictUpperMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i, M i i = 1) (hlow : ∀ i k, k < i → M i k = 0) :
    M - 1 = strictUpperMatrix M := by
  ext i k
  unfold strictUpperMatrix
  by_cases hik : i < k
  · have hne : i ≠ k := ne_of_lt hik
    simp [hik, Matrix.one_apply_ne hne]
  · simp only [hik, ↓reduceIte]
    rcases lt_or_eq_of_le (not_lt.mp hik) with hki | rfl
    · have hne : i ≠ k := ne_of_gt hki
      simp [hlow i k hki, Matrix.one_apply_ne hne]
    · simp [hdiag k]

private lemma isAtomic_matrix_pow {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) {m : ℕ}
    (M : ℝ → ℂ → ℂ → ComplexSpace a → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ i k : Fin m, IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => M R q Q w i k)) :
    ∀ (s : ℕ) (i k : Fin m),
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => ((M R q Q w) ^ s) i k)
  | 0, i, k => by
      by_cases hik : i = k
      · subst hik
        simpa [pow_zero] using isAtomic_one d r θ₀ s₀ α₀ room upper
      · simpa [pow_zero, Matrix.one_apply_ne hik] using isAtomic_zero d r θ₀ s₀ α₀ room upper
  | s + 1, i, k => by
      have heq : (fun R q Q w => ((M R q Q w) ^ (s + 1)) i k) =
          fun R q Q w => ∑ j ∈ (Finset.univ : Finset (Fin m)),
            ((M R q Q w) ^ s) i j * M R q Q w j k := by
        ext R q Q w
        rw [pow_succ, Matrix.mul_apply]
      rw [heq]
      exact isAtomic_finset_sum Finset.univ _ fun j _ =>
        isAtomic_mul hd hr hθ₀ (isAtomic_matrix_pow hd hr hθ₀ M hM s i j) (hM j k)

/-- Chen factorization of a single-word transport entry from `q` to `W`: if the anchor-normalized
outer word entries `(0, k)` at `W` and strict-upper inner word entries `(i, m)` at `q` are atomic
for all sufficiently small normalization proportions `ε > 0`, then the unipotent word transport
entry `(0, L)` from `q` to `W` is atomic. -/
theorem isAtomic_wordTransport_of_fundamental
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ) (T₁ : ℝ)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    (w_word : Fin L → DriftLetter S n)
    (hOuter : ∀ k : Fin (L + 1), ∃ ε_out : ℝ, 0 < ε_out ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_out →
      IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
        (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
        (additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
        upper
        (fun R q Q w =>
          wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε
            (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 k))
    (hInner : ∀ i m : Fin (L + 1), i < m → ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_in →
      IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
        (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
        (additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
        upper
        (fun R q Q w =>
          wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε q i m)) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
      wordTransportMatrix T upper R q Q (additiveBComplexBounded C w)
        (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word
        (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 (Fin.last L)) := by
  classical
  intro d r θ₀ s₀ α₀ room
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  let ε_out_fn : Fin (L + 1) → ℝ := fun k => Classical.choose (hOuter k)
  have hε_out_pos : ∀ k, 0 < ε_out_fn k := fun k => (Classical.choose_spec (hOuter k)).1
  have hε_out_at : ∀ k ε, 0 < ε → ε ≤ ε_out_fn k →
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w =>
        wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε
          (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 k) :=
    fun k => (Classical.choose_spec (hOuter k)).2
  let ε_in_fn : Fin (L + 1) × Fin (L + 1) → ℝ :=
    fun p => if h : p.1 < p.2 then Classical.choose (hInner p.1 p.2 h) else 1
  have hε_in_pos : ∀ p, 0 < ε_in_fn p := by
    intro p
    dsimp [ε_in_fn]
    split_ifs with h
    · exact (Classical.choose_spec (hInner p.1 p.2 h)).1
    · exact one_pos
  let ε_w : ℝ := min
    ((Finset.univ : Finset (Fin (L + 1))).inf' Finset.univ_nonempty ε_out_fn)
    ((Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))).inf' Finset.univ_nonempty ε_in_fn)
  have hε_w_pos : 0 < ε_w := by
    refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]
      exact fun k _ => hε_out_pos k
    · rw [Finset.lt_inf'_iff]
      exact fun p _ => hε_in_pos p
  have hε_w_out : ∀ k, ε_w ≤ ε_out_fn k :=
    fun k => (min_le_left _ _).trans (Finset.inf'_le ε_out_fn (Finset.mem_univ k))
  have hε_w_in : ∀ i m (h : i < m), ε_w ≤ Classical.choose (hInner i m h) := by
    intro i m h
    have hle : ε_w ≤ ε_in_fn (i, m) :=
      (min_le_right _ _).trans (Finset.inf'_le ε_in_fn (Finset.mem_univ (i, m)))
    simpa [ε_in_fn, h] using hle
  let N_mat : ℝ → ℂ → ℂ → ComplexSpace a → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
    fun R q Q w =>
      strictUpperMatrix
        (wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε_w q)
  have hN_at : ∀ i m : Fin (L + 1),
      IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => N_mat R q Q w i m) := by
    intro i m
    by_cases him : i < m
    · simpa [N_mat, strictUpperMatrix, him] using
        (Classical.choose_spec (hInner i m him)).2 ε_w hε_w_pos (hε_w_in i m him)
    · simpa [N_mat, strictUpperMatrix, him] using isAtomic_zero d r θ₀ s₀ α₀ room upper
  have hpow_at := isAtomic_matrix_pow hd hr hθ1 N_mat hN_at
  let g_chen : ℝ → ℂ → ℂ → ComplexSpace a → ℂ := fun R q Q w =>
    ∑ k ∈ (Finset.univ : Finset (Fin (L + 1))),
      wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
        (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε_w
        (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 k *
      (∑ s ∈ Finset.range (L + 1),
        (-1 : ℂ) ^ s * ((N_mat R q Q w) ^ s) k (Fin.last L))
  have hg_at : IsAtomic d r θ₀ s₀ α₀ room upper g_chen := by
    refine isAtomic_finset_sum Finset.univ _ fun k _ => ?_
    refine isAtomic_mul hd hr hθ1 (hε_out_at k ε_w hε_w_pos (hε_w_out k)) ?_
    exact isAtomic_finset_sum (Finset.range (L + 1)) _ fun s _ =>
      isAtomic_const_mul hd hr hθ1 ((-1 : ℂ) ^ s) (hpow_at s k (Fin.last L))
  refine isAtomic_congr hg_at (max T₁ (passageCut S Pc)) ?_
  intro q Q hqQ hT w hw R hR₁ hR₂ hqR2
  have hT₁ : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hcut : passageCut S Pc < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  let y := additiveBComplexBounded C w
  let H₀ := u_dummy R q Q y 0 0
  have hy_full := chargeRoom_to_boundedBox_full P C hw
  have hfl := (isDummyTruncatedFlow_iff T n upper R q Q y (u_dummy R q Q y)).mp
    (hflow q Q hqQ hT₁ w hw R hR₁ hR₂)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T n Q) :=
    Metric.mem_ball_self (by linarith [dummyRadius_pos T n Q])
  have hH_bd : ‖H₀ - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have h1 := ((hfl.2.2 0 h0_mem).2 0 (left_mem_Icc.mpr zero_le_one)).1
    linarith [T.stateRadius_positive]
  obtain ⟨hw0, hw1, _, hpath⟩ :=
    passagePath_mem_passagePrincipalPolygon P hc' hcc Pc upper hqQ hcut hy_full hR₁
  have hq_mem : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
    have h0 := (hpath 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hw0] at h0
  have hW_mem : inverseAction (q, y.1, Q) ∈
      passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
    have h1 := (hpath 1 ⟨zero_le_one, le_rfl⟩).1
    rwa [hw1] at h1
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
    (hqQ.1.trans_le (Complex.re_le_norm q))
  have hqR4 : ‖q‖ < 4 * R := by linarith [norm_nonneg q]
  have hR8 : R ≤ 8 * ‖Q‖ := by linarith
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have hR_mem : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
    anchor_mem_passagePrincipalPolygon T.geometry upper hq_pos hqR4
  obtain ⟨hU, hs, hstar, _, _⟩ := passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
  have ha_w : ∀ r_idx : Fin L,
      AnalyticOnNhd ℂ (letterKernel T upper R q Q y H₀ (w_word r_idx))
        (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
    fun r_idx => letterKernel_analytic P hc' hcc Pc upper hqQ hqR4 hR8 hy_full hH_bd (w_word r_idx)
  obtain ⟨hanc_diag, hanc_low⟩ :=
    wordAnchorMatrix_unitUpperTriangular P upper R q Q y H₀ w_word ε_w
  obtain ⟨hΨq_diag, hΨq_low, _, _⟩ :=
    superdiagODESolve_unitUpperTriangular hU hs hstar hR_mem ha_w hanc_diag hanc_low hq_mem
  have hchen := superdiagODE_chen hU hs hstar hq_mem hR_mem ha_w hanc_diag hanc_low hW_mem
  have hinv := unitUpperTriangular_inv_eq_sum
    (wordFundamentalMatrix P upper R q Q y H₀ w_word ε_w q) hΨq_diag hΨq_low
  have hstrict := sub_one_eq_strictUpperMatrix
    (wordFundamentalMatrix P upper R q Q y H₀ w_word ε_w q) hΨq_diag hΨq_low
  change wordTransportMatrix T upper R q Q y H₀ w_word (inverseAction (q, y.1, Q)) 0 (Fin.last L) =
    g_chen R q Q w
  unfold wordTransportMatrix
  rw [hchen, Matrix.mul_apply]
  dsimp only [g_chen, N_mat]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold wordFundamentalMatrix at hinv hstrict ⊢
  rw [hinv, hstrict]
  dsimp only [y, H₀]
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Master reduction of `exists_dummyCoeff_atoms`: if the endpoint polynomial coefficients,
the outer word fundamental entries `(0, k)` at `W`, and the strict-upper inner word fundamental
entries `(i, m)` at `q` are atomic, then `coeff` is atomic on the wide clock room. -/
theorem isAtomic_coeff_of_words
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
    (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
    (coeff : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ) (T₁ : ℝ)
    (hcoeff_def : ∀ (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S),
      coeff R q Q y =
        cauchyTaylorCoeff (dummyRadius T n Q)
          (dummyEndpointValue T n upper R q Q y (u_dummy R q Q y)) n)
    (hflow : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
        (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper → T₁ < ‖Q‖ →
      ∀ w ∈ additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)),
      ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
        IsDummyTruncatedFlow T n upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w)))
    (hEndpoint : ∀ α : weightedIndices n,
      IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
        (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
        (additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
        upper
        (fun R q Q w =>
          (endpointPolynomial T n upper R q Q (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0)).coeff α.1))
    (hOuter : ∀ {L : ℕ}, L ≤ n → ∀ (w_word : Fin L → DriftLetter S n) (k : Fin (L + 1)),
      ∃ ε_out : ℝ, 0 < ε_out ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_out →
        IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
          (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
          (additiveBChargeRoom C
            (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
            (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
          upper
          (fun R q Q w =>
            wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
              (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε
              (inverseAction (q, (additiveBComplexBounded C w).1, Q)) 0 k))
    (hInner : ∀ {L : ℕ}, L ≤ n → ∀ (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)),
      i < m → ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_in →
        IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
          (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
          (additiveBChargeRoom C
            (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
            (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
          upper
          (fun R q Q w =>
            wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
              (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε q i m)) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    IsAtomic d r θ₀ s₀ α₀ room upper
      (fun R q Q w => coeff R q Q (additiveBComplexBounded C w)) := by
  intro d r θ₀ s₀ α₀ room
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hθ1 : 1 ≤ θ₀ := le_trans (by norm_num) (le_max_left 3 Pc.threshold)
  let F_sum : ℝ → ℂ → ℂ → ComplexSpace a → ℂ := fun R q Q w =>
    let y := additiveBComplexBounded C w
    let H₀ := u_dummy R q Q y 0 0
    let W := inverseAction (q, y.1, Q)
    let ρ := dummyRadius T n Q
    ∑ α ∈ (Finset.univ : Finset (weightedIndices n)),
      (endpointPolynomial T n upper R q Q y H₀).coeff α.1 *
        ∑ γ ∈ (Finset.univ : Finset (weightedIndices n)),
          (∑ L ∈ Finset.range (n + 1), ∑ w_word ∈ (Finset.univ : Finset (Fin L → DriftLetter S n)),
            wordMatrixProduct n w_word α γ *
              (wordScalar S q Q y w_word *
                wordTransportMatrix T upper R q Q y H₀ w_word W 0 (Fin.last L))) *
          coeffMonomials n
            (fun i => cauchyTaylorCoeff ρ (fun P_dum => u_dummy R q Q y P_dum 0) ((i : ℕ) + 1)) γ
  have hF_at : IsAtomic d r θ₀ s₀ α₀ room upper F_sum := by
    refine isAtomic_finset_sum Finset.univ _ fun α _ => ?_
    refine isAtomic_mul hd hr hθ1 (hEndpoint α) ?_
    refine isAtomic_finset_sum Finset.univ _ fun γ _ => ?_
    refine isAtomic_mul hd hr hθ1 ?_
      (isAtomic_initial_coeffMonomials P hc' hcc Pc C upper n u_dummy T₁ hflow γ)
    refine isAtomic_finset_sum (Finset.range (n + 1)) _ fun L hL => ?_
    have hL_le : L ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
    refine isAtomic_finset_sum Finset.univ _ fun w_word _ => ?_
    refine isAtomic_const_mul hd hr hθ1 (wordMatrixProduct n w_word α γ) ?_
    exact isAtomic_mul hd hr hθ1
      (isAtomic_wordScalar P hc' hcc Pc C upper w_word)
      (isAtomic_wordTransport_of_fundamental P hc' hcc Pc C upper u_dummy T₁ hflow w_word
        (hOuter hL_le w_word) (hInner hL_le w_word))
  refine isAtomic_congr hF_at (max T₁ (passageCut S Pc)) ?_
  intro q Q hqQ hT w hw R hR₁ hR₂ hqR2
  have hT₁ : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hT
  have hcut : passageCut S Pc < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT
  let y := additiveBComplexBounded C w
  let H₀ := u_dummy R q Q y 0 0
  have hy_full := chargeRoom_to_boundedBox_full P C hw
  have hy_3 := chargeRoom_to_boundedBox P hc' C hw
  have hfl_u := hflow q Q hqQ hT₁ w hw R hR₁ hR₂
  have hfl := (isDummyTruncatedFlow_iff T n upper R q Q y (u_dummy R q Q y)).mp hfl_u
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T n Q) :=
    Metric.mem_ball_self (by linarith [dummyRadius_pos T n Q])
  have hH_bd : ‖H₀ - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    have h1 := ((hfl.2.2 0 h0_mem).2 0 (left_mem_Icc.mpr zero_le_one)).1
    linarith [T.stateRadius_positive]
  obtain ⟨hw0, _, _, hpath⟩ :=
    passagePath_mem_passagePrincipalPolygon P hc' hcc Pc upper hqQ hcut hy_full hR₁
  have hq_mem : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
    have h0 := (hpath 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hw0] at h0
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hq_pos : 0 < ‖q‖ := (lt_of_lt_of_le zero_lt_three hθ3).trans
    (hqQ.1.trans_le (Complex.re_le_norm q))
  have hqR4 : ‖q‖ < 4 * R := by linarith [norm_nonneg q]
  have hR8 : R ≤ 8 * ‖Q‖ := by linarith
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  obtain ⟨hU_open, _, _, _, _⟩ := passagePrincipalPolygon_facts T.geometry upper hq_pos h4qR
  have hYq_eq := wordSumFundamentalMatrix_eval_q T n upper R q Q y H₀
  have hYq_unit : IsUnit (wordSumFundamentalMatrix T n upper R q Q y H₀ q).det := by
    rw [hYq_eq, Matrix.det_one]
    exact isUnit_one
  have htrans := dummyCoeff_transfer P hc' hcc Pc upper n hqQ hcut hy_3 hR₁ hR₂ hfl_u
    hU_open (fun t ht => (hpath t ht).1)
    (fun j l => driftRecursionCoeff_continuousOn P hc' hcc Pc n upper hqQ hqR4 hR8 hy_full hH_bd j l)
    (fun p hp α β => wordSumFundamentalMatrix_hasDerivAt P hc' hcc Pc n upper hqQ hqR4 hR8
      hy_full hH_bd hq_mem hp α β)
    hYq_unit
  rw [hcoeff_def R q Q y]
  dsimp only [y] at htrans ⊢
  rw [htrans]
  dsimp only [F_sum, y, H₀]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  rw [hYq_eq, inv_one, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 1
  simp only [wordSumFundamentalMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun w_word _ => by ring

end Hilbert16.AdditiveB
