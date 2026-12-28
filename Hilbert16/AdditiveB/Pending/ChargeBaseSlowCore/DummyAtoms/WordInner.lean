import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralLogCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterEndpointArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.StarPrimitive
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomInner
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.Basic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.PureLeftState
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordOuter
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyAtoms.WordTransfer
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParamComp
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualAnchorWide
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualCongr
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Inner word fundamental matrix entries as parametric inner families and atoms

1. Parametric analyticity of `superdiagODESolve` on a fixed star-shaped domain `U`, polygon
   monotonicity in `(q₀, R₀)`, and power-decay radial quadrature on `[a₀, b₀]`.
2. Inner-point geometry, working-point verification along `[min R ‖q‖, max R ‖q‖]` and `[‖q‖, q]`,
   and kernel comparison via `residual_moduli_congr` and `residual_anchor_wide`.
3. Construction of `wordInnerParam : SlowChargeInnerParam` (`inner_analytic`, `inner_bound`,
   `inner_formal`, `inner_anchor`) and `SlowChargeInnerParamLink` to the actual passage entry at `q`,
   yielding `isAtomic_wordFundamental_inner` after substituting `I_H0`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink chargeArguments chargePower
  chargePrefactor inverseAction lateralApex sideIm lateral_logarithm_eq_log
  lateral_logarithm_congr oea_sq_identity oea_margin_real oea_sigma_sub_le
  oea_zeta0_negpow chargeArguments_wide)
open scoped BigOperators Matrix Polynomial Topology

/-! ### 1. Parametric `superdiagODESolve`, polygon monotonicity, and radial power quadrature -/

private lemma eqOn_star_zero_of_hasDerivAt {U : Set ℂ} (hU : IsOpen U) {s : ℂ} (hs : s ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {g : ℂ → ℂ} (hg : ∀ w ∈ U, HasDerivAt g 0 w) {p₀ : ℂ} (hp₀ : p₀ ∈ U) (h0 : g p₀ = 0) :
    ∀ w ∈ U, g w = 0 := by
  have hStarConvex : StarConvex ℝ s U := by
    intro p hp a b ha hb hab
    have hseg := hstar p hp b ⟨hb, by linarith only [ha, hab]⟩
    have habC : (a : ℂ) = 1 - (b : ℂ) := by exact_mod_cast (show a = 1 - b by linarith only [hab])
    have heq : a • s + b • p = s + (b : ℂ) * (p - s) := by
      change (a : ℂ) * s + (b : ℂ) * p = _
      rw [habC]; ring
    rwa [heq]
  have hPre : IsPreconnected U := (hStarConvex.isPathConnected hs).isConnected.isPreconnected
  have hdiff : DifferentiableOn ℂ g U := fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv g) 0 U := fun w hw => (hg w hw).deriv
  intro w hw
  exact (hU.is_const_of_deriv_eq_zero hPre hdiff hzero hw hp₀).trans h0

theorem starPrimitiveAt_param_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {V : Set E} (hV : IsOpen V) {U : Set ℂ} (hU : IsOpen U) {s p₀ : ℂ}
    (hs : s ∈ U) (hp₀ : p₀ ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {f : E → ℂ → ℂ} (hf : AnalyticOnNhd ℂ (fun xw : E × ℂ => f xw.1 xw.2) (V ×ˢ U)) :
    AnalyticOnNhd ℂ (fun xw : E × ℂ => starPrimitiveAt U s p₀ (f xw.1) xw.2) (V ×ˢ U) := by
  obtain ⟨G, hGan, hGder, _⟩ := Hilbert16.AdditiveA.exists_star_primitive hV hU hs hstar hf
  let G₀ : E → ℂ → ℂ := fun x w => G x w - G x p₀
  have hG₀_an : AnalyticOnNhd ℂ (fun xw : E × ℂ => G₀ xw.1 xw.2) (V ×ˢ U) := by
    intro xw hxw
    have h1 := hGan xw hxw
    have h2 : AnalyticAt ℂ (fun y : E × ℂ => (y.1, p₀)) xw :=
      analyticAt_fst.prod analyticAt_const
    have h3 := (hGan (xw.1, p₀) ⟨hxw.1, hp₀⟩).comp (f := fun y : E × ℂ => (y.1, p₀)) h2
    exact h1.sub h3
  have heq : ∀ xw ∈ V ×ˢ U, starPrimitiveAt U s p₀ (f xw.1) xw.2 = G₀ xw.1 xw.2 := by
    intro xw hxw
    have hfx : AnalyticOnNhd ℂ (f xw.1) U := fun w hw =>
      (hf (xw.1, w) ⟨hxw.1, hw⟩).comp (f := fun z : ℂ => (xw.1, z))
        (analyticAt_const.prod analyticAt_id)
    have hdiff : ∀ w ∈ U,
        HasDerivAt (starPrimitiveAt U s p₀ (f xw.1) - G₀ xw.1) 0 w := by
      intro w hw
      have hd1 := starPrimitiveAt_hasDerivAt hU hs hstar p₀ hfx hw
      have hd2 : HasDerivAt (G₀ xw.1) (f xw.1 w) w := (hGder xw.1 hxw.1 w hw).sub_const _
      simpa only [sub_self] using hd1.sub hd2
    have hbase : (starPrimitiveAt U s p₀ (f xw.1) - G₀ xw.1) p₀ = 0 := by
      simp [G₀, starPrimitiveAt_eval_base]
    exact sub_eq_zero.mp (eqOn_star_zero_of_hasDerivAt hU hs hstar hdiff hp₀ hbase xw.2 hxw.2)
  intro xw hxw
  exact (hG₀_an xw hxw).congr (Filter.eventuallyEq_of_mem ((hV.prod hU).mem_nhds hxw)
    fun y hy => (heq y hy).symm)

theorem superdiagODESolve_param_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {V : Set E} (hV : IsOpen V) {U : Set ℂ} (hU : IsOpen U) {s p₀ : ℂ}
    (hs : s ∈ U) (hp₀ : p₀ ∈ U)
    (hstar : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ U)
    {L : ℕ} {a : E → Fin L → ℂ → ℂ}
    (ha : ∀ e, AnalyticOnNhd ℂ (fun xw : E × ℂ => a xw.1 e xw.2) (V ×ˢ U))
    {C₀ : E → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hC₀ : ∀ i k, AnalyticOnNhd ℂ (fun x : E => C₀ x i k) V) :
    ∀ i k : Fin (L + 1),
      AnalyticOnNhd ℂ (fun xw : E × ℂ => superdiagODESolve U s p₀ (a xw.1) (C₀ xw.1) xw.2 i k)
        (V ×ˢ U) := by
  have hiter : ∀ (r : ℕ) (i k : Fin (L + 1)),
      AnalyticOnNhd ℂ
        (fun xw : E × ℂ => superdiagODEIter U s p₀ (a xw.1) (C₀ xw.1) r xw.2 i k) (V ×ˢ U) := by
    intro r
    induction r with
    | zero =>
        intro i k xw hxw
        exact (hC₀ i k xw.1 hxw.1).comp (f := fun y : E × ℂ => y.1) analyticAt_fst
    | succ r ih =>
        intro i k
        have hsum : AnalyticOnNhd ℂ
            (fun xw : E × ℂ => ∑ m : Fin (L + 1), superdiagMatrix (a xw.1) xw.2 i m *
              superdiagODEIter U s p₀ (a xw.1) (C₀ xw.1) r xw.2 m k) (V ×ˢ U) := by
          intro xw hxw
          refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
          by_cases hm : i.val + 1 = m.val
          · have hlt : i.val < L := by omega
            have hmat : ∀ y : E × ℂ, superdiagMatrix (a y.1) y.2 i m = a y.1 ⟨i.val, hlt⟩ y.2 := by
              intro y; unfold superdiagMatrix; simp [hm]
            simp_rw [hmat]
            exact (ha ⟨i.val, hlt⟩ xw hxw).mul (ih m k xw hxw)
          · have hmat : ∀ y : E × ℂ, superdiagMatrix (a y.1) y.2 i m = 0 := by
              intro y; exact superdiagMatrix_eq_zero_of_ne (a y.1) y.2 hm
            simp_rw [hmat, zero_mul]
            exact analyticAt_const
        have hprim := starPrimitiveAt_param_analytic hV hU hs hp₀ hstar
          (f := fun x w => ∑ m : Fin (L + 1), superdiagMatrix (a x) w i m *
            superdiagODEIter U s p₀ (a x) (C₀ x) r w m k) hsum
        intro xw hxw
        have hC := (hC₀ i k xw.1 hxw.1).comp (f := fun y : E × ℂ => y.1) analyticAt_fst
        exact hC.add (hprim xw hxw)
  exact hiter L

theorem passagePrincipalPolygon_mono_q (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (hq : q₁ ≤ q₂) :
    passagePrincipalPolygon G upper q₂ R₀ ⊆ passagePrincipalPolygon G upper q₁ R₀ := by
  intro p hp
  rcases hp with ⟨⟨h1, h2, h3, h4⟩, hside⟩
  have hobs : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
    mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
  exact ⟨⟨h1, h2, h3, by linarith only [h4, hobs]⟩, hside⟩

theorem passagePrincipalPolygon_mono_R (G : AdditiveLateralGeometry) (upper : Bool)
    {q₀ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    passagePrincipalPolygon G upper q₀ R₁ ⊆ passagePrincipalPolygon G upper q₀ R₂ := by
  intro p hp
  rcases hp with ⟨⟨h1, h2, h3, h4⟩, hside⟩
  have hf_pos : 0 < G.factor := lt_trans (by norm_num) G.factor_large
  have hs_pos : 0 < G.slope := lt_trans (by norm_num) G.slope_large
  have hfR : G.factor * R₁ ≤ G.factor * R₂ := mul_le_mul_of_nonneg_left hR hf_pos.le
  have hsl : G.slope * (G.factor * R₁ - |p.re|) ≤ G.slope * (G.factor * R₂ - |p.re|) :=
    mul_le_mul_of_nonneg_left (by linarith only [hfR]) hs_pos.le
  exact ⟨⟨by linarith only [h1, hfR], by linarith only [h2, hfR],
    by linarith only [h3, hsl], h4⟩, hside⟩

/-- Power-decay radial quadrature: if `‖E'(t)‖ ≤ M * t ^ (p - 1)` on `[a₀, b₀]` with `0 < a₀ ≤ b₀`
and `p ≤ -2`, then `‖E b₀ - E a₀‖ ≤ M * a₀ ^ p`. -/
theorem radial_rpow_quadrature {a₀ b₀ p M : ℝ} (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀)
    (hp : p ≤ -2) (hM : 0 ≤ M) {E E' : ℂ → ℂ}
    (hder : ∀ t ∈ Icc a₀ b₀, HasDerivAt E (E' (t : ℂ)) (t : ℂ))
    (hbd : ∀ t ∈ Icc a₀ b₀, ‖E' (t : ℂ)‖ ≤ M * t ^ (p - 1)) :
    ‖E (b₀ : ℂ) - E (a₀ : ℂ)‖ ≤ M * a₀ ^ p := by
  have hmp_pos : 0 < -p := by linarith only [hp]
  have hmp_ge1 : 1 ≤ -p := by linarith only [hp]
  let f : ℝ → ℂ := fun t => E (t : ℂ) - E (a₀ : ℂ)
  let f' : ℝ → ℂ := fun t => E' (t : ℂ)
  let B : ℝ → ℝ := fun t => (M / (-p)) * (a₀ ^ p - t ^ p)
  let B' : ℝ → ℝ := fun t => M * t ^ (p - 1)
  have hf_der : ∀ t ∈ Icc a₀ b₀, HasDerivAt f (f' t) t := by
    intro t ht
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [f, f'] using ((hder t ht).scomp t hofR).sub_const (E (a₀ : ℂ))
  have hB_der : ∀ t ∈ Icc a₀ b₀, HasDerivAt B (B' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha₀ ht.1
    have hrp := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht_pos.ne')
    have hsub : HasDerivAt (fun x : ℝ => a₀ ^ p - x ^ p) (0 - p * t ^ (p - 1)) t :=
      (hasDerivAt_const t (a₀ ^ p)).sub hrp
    refine (hsub.const_mul (M / (-p))).congr_deriv ?_
    dsimp [B']
    have hp_ne : p ≠ 0 := by linarith only [hp]
    field_simp [hp_ne]
    ring
  have hf_cont : ContinuousOn f (Icc a₀ b₀) :=
    fun t ht => (hf_der t ht).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn B (Icc a₀ b₀) :=
    fun t ht => (hB_der t ht).continuousAt.continuousWithinAt
  have ha_le : ‖f a₀‖ ≤ B a₀ := by simp [f, B]
  have hstep := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hf_cont
    (fun t ht => (hf_der t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ha_le hB_cont
    (fun t ht => (hB_der t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => hbd t ⟨ht.1, ht.2.le⟩) ⟨hab, le_rfl⟩
  have hb_pos : 0 ≤ b₀ ^ p := Real.rpow_nonneg (lt_of_lt_of_le ha₀ hab).le p
  have hdiv_le : M / (-p) ≤ M := div_le_self hM hmp_ge1
  have hdiff_le : a₀ ^ p - b₀ ^ p ≤ a₀ ^ p := by linarith only [hb_pos]
  calc ‖E (b₀ : ℂ) - E (a₀ : ℂ)‖ = ‖f b₀‖ := rfl
    _ ≤ (M / (-p)) * (a₀ ^ p - b₀ ^ p) := hstep
    _ ≤ (M / (-p)) * a₀ ^ p :=
        mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hM hmp_pos.le)
    _ ≤ M * a₀ ^ p :=
        mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg ha₀.le p)

/-- Two-sided power-decay radial quadrature between any `R > 0` and `s > 0`: if `p ≤ -2`,
`‖E'(t)‖ ≤ M * t ^ (p - 1)` on `[min R s, max R s]`, and `s < 2 * R`, then
`‖E s - E R‖ ≤ (M * 2 ^ (-p)) * s ^ p`. -/
theorem radial_rpow_quadrature_symm {R s p M : ℝ} (hR : 0 < R) (hs : 0 < s) (hsR : s < 2 * R)
    (hp : p ≤ -2) (hM : 0 ≤ M) {E E' : ℂ → ℂ}
    (hder : ∀ t ∈ Icc (min R s) (max R s), HasDerivAt E (E' (t : ℂ)) (t : ℂ))
    (hbd : ∀ t ∈ Icc (min R s) (max R s), ‖E' (t : ℂ)‖ ≤ M * t ^ (p - 1)) :
    ‖E (s : ℂ) - E (R : ℂ)‖ ≤ (M * (2 : ℝ) ^ (-p)) * s ^ p := by
  have hmin_pos : 0 < min R s := lt_min hR hs
  have hminmax : min R s ≤ max R s := min_le_max
  have hquad := radial_rpow_quadrature hmin_pos hminmax hp hM hder hbd
  have hnorm_eq : ‖E (s : ℂ) - E (R : ℂ)‖ = ‖E ((max R s : ℝ) : ℂ) - E ((min R s : ℝ) : ℂ)‖ := by
    rcases le_total R s with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, norm_sub_rev]
  rw [hnorm_eq]
  refine hquad.trans ?_
  have hmp_nn : 0 ≤ -p := by linarith only [hp]
  rcases le_total R s with h | h
  · rw [min_eq_left h]
    have hratio : s / R ≤ 2 := (div_le_iff₀ hR).mpr hsR.le
    have hrp1 : R ^ p * s ^ (-p) = (s / R) ^ (-p) := by
      have h1 : R ^ p = (R ^ (-p))⁻¹ := by
        rw [Real.rpow_neg hR.le, inv_inv]
      rw [h1, Real.div_rpow hs.le hR.le]
      ring
    have hrp2 : (s / R) ^ (-p) ≤ (2 : ℝ) ^ (-p) :=
      Real.rpow_le_rpow (div_nonneg hs.le hR.le) hratio hmp_nn
    have hRp_le : R ^ p ≤ (2 : ℝ) ^ (-p) * s ^ p := by
      have hm := mul_le_mul_of_nonneg_right (hrp1.trans_le hrp2) (Real.rpow_nonneg hs.le p)
      have hcancel : s ^ (-p) * s ^ p = 1 := by
        rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
      rwa [mul_assoc, hcancel, mul_one] at hm
    calc M * R ^ p ≤ M * ((2 : ℝ) ^ (-p) * s ^ p) :=
          mul_le_mul_of_nonneg_left hRp_le hM
      _ = (M * (2 : ℝ) ^ (-p)) * s ^ p := by ring
  · rw [min_eq_right h]
    have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-p) := Real.one_le_rpow (by norm_num) hmp_nn
    calc M * s ^ p = (M * 1) * s ^ p := by ring
      _ ≤ (M * (2 : ℝ) ^ (-p)) * s ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_2 hM)
            (Real.rpow_nonneg hs.le p)

/-- Split Gevrey bound extracting both `t ^ (-J₀)` and `(1 / 8) ^ n` whenever `J₀ ≤ n` and
`K * n ≤ t / 8`. -/
theorem gevrey_split_J0_le {K p t : ℝ} {J₀ n : ℕ} (ht : 0 < t) (hK : 1 ≤ K) (_hp : 0 < p)
    (hpK : p * K ≤ 1 / 8) (hnp : (n : ℝ) ≤ p * t) (hJ₀ : J₀ ≤ n) :
    K ^ n * (n.factorial : ℝ) * (t ^ n)⁻¹ ≤
      (K ^ J₀ * (J₀.factorial : ℝ) * (8 : ℝ) ^ J₀) * t ^ (-(J₀ : ℝ)) * (1 / 8 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hJ₀
  induction m with
  | zero =>
      simp only [Nat.add_zero]
      have hrp : t ^ (-(J₀ : ℝ)) = (t ^ J₀)⁻¹ := by
        rw [Real.rpow_neg ht.le, Real.rpow_natCast]
      have h8 : (8 : ℝ) ^ J₀ * (1 / 8 : ℝ) ^ J₀ = 1 := by
        rw [← mul_pow]; norm_num
      rw [hrp]
      refine le_of_eq ?_
      calc K ^ J₀ * (J₀.factorial : ℝ) * (t ^ J₀)⁻¹
          = K ^ J₀ * (J₀.factorial : ℝ) * (t ^ J₀)⁻¹ * ((8 : ℝ) ^ J₀ * (1 / 8 : ℝ) ^ J₀) := by
              rw [h8, mul_one]
        _ = (K ^ J₀ * (J₀.factorial : ℝ) * (8 : ℝ) ^ J₀) * (t ^ J₀)⁻¹ * (1 / 8 : ℝ) ^ J₀ := by ring
  | succ m ih =>
      have hm_le : ((J₀ + m : ℕ) : ℝ) ≤ p * t :=
        (Nat.cast_le.mpr (Nat.le_succ (J₀ + m))).trans hnp
      have hprev := ih hm_le (Nat.le_add_right J₀ m)
      have hstep_le : K * ((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹ ≤ 1 / 8 := by
        have hdiv : ((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹ ≤ p := by
          rw [← div_eq_mul_inv, div_le_iff₀ ht]; exact hnp
        calc K * ((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹
            = (((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹) * K := by ring
          _ ≤ p * K := mul_le_mul_of_nonneg_right hdiv (zero_le_one.trans hK)
          _ ≤ 1 / 8 := hpK
      have hrew : K ^ (J₀ + (m + 1)) * ((J₀ + (m + 1)).factorial : ℝ) * (t ^ (J₀ + (m + 1)))⁻¹ =
          (K ^ (J₀ + m) * ((J₀ + m).factorial : ℝ) * (t ^ (J₀ + m))⁻¹) *
            (K * ((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹) := by
        have hadd : J₀ + (m + 1) = (J₀ + m) + 1 := by omega
        rw [hadd, pow_succ, Nat.factorial_succ, pow_succ, mul_inv]
        push_cast
        ring
      rw [hrew]
      calc (K ^ (J₀ + m) * ((J₀ + m).factorial : ℝ) * (t ^ (J₀ + m))⁻¹) *
              (K * ((J₀ + m + 1 : ℕ) : ℝ) * t⁻¹)
          ≤ ((K ^ J₀ * (J₀.factorial : ℝ) * (8 : ℝ) ^ J₀) * t ^ (-(J₀ : ℝ)) *
              (1 / 8 : ℝ) ^ (J₀ + m)) * (1 / 8 : ℝ) :=
            mul_le_mul hprev hstep_le (by positivity) (by positivity)
        _ = (K ^ J₀ * (J₀.factorial : ℝ) * (8 : ℝ) ^ J₀) * t ^ (-(J₀ : ℝ)) *
              (1 / 8 : ℝ) ^ (J₀ + (m + 1)) := by
            have hadd : J₀ + (m + 1) = (J₀ + m) + 1 := by omega
            rw [hadd, pow_succ]; ring

/-- Uniform logarithmic growth bound `1 + ‖log s - log q‖ ≤ 5 * s` whenever `3 ≤ ‖q‖ < 2 * s`. -/
theorem inner_one_add_norm_log_sub_le {s : ℝ} {q : ℂ} (hs : 0 < s) (hq3 : 3 ≤ ‖q‖)
    (hqs : ‖q‖ < 2 * s) :
    1 + ‖Complex.log (s : ℂ) - Complex.log q‖ ≤ 5 * s := by
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hs_half : (3 : ℝ) / 2 < s := by linarith only [hq3, hqs]
  have hlog_s : Complex.log (s : ℂ) = (Real.log s : ℂ) := (Complex.ofReal_log hs.le).symm
  rw [hlog_s]
  have hre : ((Real.log s : ℂ) - Complex.log q).re = Real.log s - Real.log ‖q‖ := by
    simp [Complex.log_re]
  have him : |((Real.log s : ℂ) - Complex.log q).im| ≤ 4 := by
    have h1 : ((Real.log s : ℂ) - Complex.log q).im = -(Complex.log q).im := by simp
    rw [h1, abs_neg, Complex.log_im]
    exact (Complex.abs_arg_le_pi q).trans Real.pi_le_four
  have hnorm : ‖(Real.log s : ℂ) - Complex.log q‖ ≤ |Real.log s - Real.log ‖q‖| + 4 := by
    have h := Complex.norm_le_abs_re_add_abs_im ((Real.log s : ℂ) - Complex.log q)
    rw [hre] at h
    linarith only [h, him]
  have ha1 : Real.log s - Real.log ‖q‖ ≤ s / ‖q‖ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hs hq_pos)
    rw [Real.log_div hs.ne' hq_pos.ne'] at h
    linarith only [h]
  have ha2 : Real.log ‖q‖ - Real.log s ≤ ‖q‖ / s := by
    have h := Real.log_le_sub_one_of_pos (div_pos hq_pos hs)
    rw [Real.log_div hq_pos.ne' hs.ne'] at h
    linarith only [h]
  have hs_div_nn : 0 ≤ s / ‖q‖ := div_nonneg hs.le hq_pos.le
  have hq_div_nn : 0 ≤ ‖q‖ / s := div_nonneg hq_pos.le hs.le
  have habs : |Real.log s - Real.log ‖q‖| ≤ s / ‖q‖ + ‖q‖ / s :=
    abs_le.mpr ⟨by linarith only [ha2, hs_div_nn], by linarith only [ha1, hq_div_nn]⟩
  have hsq : s / ‖q‖ ≤ s / 3 := div_le_div_of_nonneg_left hs.le (by norm_num) hq3
  have hqs2 : ‖q‖ / s ≤ 2 := (div_le_iff₀ hs).mpr hqs.le
  linarith only [hnorm, habs, hsq, hqs2, hs_half]

/-! ### 2. Inner geometry, working points, formal arguments, and kernel comparison -/

/-- Modulus-free formal slow arguments along the inner ray/segment at `ζ`. -/
def innerFormalArgsAt (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u ζ : ℂ) :
    AdditiveBSlowArguments S :=
  Fin.append (Fin.append
    (fun j : Fin S.slow.count => y.2.1 j * (if S.slow.exponent j < 0 then
        Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log q))
      else z ^ residualPositivePower S j *
        Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log q))))
    (fun _ : Fin 1 => y.1 * Complex.exp (-((1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log q))))
    (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2)

theorem innerFormalArgsAt_self (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    innerFormalArgsAt S q z y u q = residualInnerFormalArguments S z y u := by
  ext k
  unfold innerFormalArgsAt residualInnerFormalArguments
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  · simp [Fin.append_right]

theorem additiveBSlowPoint_residualInnerSlowArguments (S : AdditiveBSpec) (q ζ z : ℂ)
    (y : AdditiveBBoundedPoint S) (u : ℂ) :
    additiveBSlowPoint S (q / 2) ζ (residualInnerSlowArguments S q z y u) =
      ((q / 2, ζ, residualInnerAmplitudes S q z y), u) := by
  unfold additiveBSlowPoint residualInnerSlowArguments
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right, residualInnerAmplitudes]
  · simp [Fin.append_right]

private lemma cone_half_margin {upper : Bool} {tilt obstacle q₀ : ℝ} {w : ℂ}
    (ht0 : 0 < tilt) (ht8 : tilt < 1 / 8) (_hobs_pos : 0 < obstacle) (hobs : obstacle < tilt / 4)
    (hq0_pos : 0 < q₀) (hw_pos : 0 < ‖w‖) (hq0_le : q₀ < 2 * ‖w‖)
    (hw_re : 0 < w.re) (hw_cone : -((tilt / 64) * w.re) < sideIm upper w) :
    obstacle * q₀ - tilt * |w.re| < sideIm upper w := by
  have habs_re : |w.re| = w.re := abs_of_pos hw_re
  rw [habs_re]
  have hobs_lt : obstacle * q₀ < (tilt / 2) * ‖w‖ := by
    have h1 : obstacle * q₀ < (tilt / 4) * q₀ := mul_lt_mul_of_pos_right hobs hq0_pos
    have h2 : (tilt / 4) * q₀ < (tilt / 4) * (2 * ‖w‖) :=
      mul_lt_mul_of_pos_left hq0_le (by linarith only [ht0])
    linarith only [h1, h2]
  by_cases hbig : (tilt / 2) * ‖w‖ ≤ sideIm upper w
  · have htw : 0 < tilt * w.re := mul_pos ht0 hw_re
    linarith only [hobs_lt, hbig, htw]
  · have hsm : sideIm upper w < (tilt / 2) * ‖w‖ := not_le.mp hbig
    have wre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hlo : -((1 / 16 : ℝ) * ‖w‖) ≤ sideIm upper w := by
      have h1 : tilt / 64 * w.re ≤ (1 / 512 : ℝ) * ‖w‖ := by
        have ht64 : tilt / 64 ≤ 1 / 512 := by linarith only [ht8]
        calc tilt / 64 * w.re ≤ (1 / 512 : ℝ) * w.re :=
              mul_le_mul_of_nonneg_right ht64 hw_re.le
          _ ≤ (1 / 512 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_left wre_le (by norm_num)
      linarith only [hw_cone, h1, hw_pos]
    have hhi : sideIm upper w ≤ (1 / 16 : ℝ) * ‖w‖ := by
      have ht2 : tilt / 2 ≤ 1 / 16 := by linarith only [ht8]
      exact hsm.le.trans (mul_le_mul_of_nonneg_right ht2 hw_pos.le)
    have him_abs : |w.im| ≤ (1 / 16 : ℝ) * ‖w‖ := by
      have habs_s : |sideIm upper w| ≤ (1 / 16 : ℝ) * ‖w‖ := abs_le.mpr ⟨hlo, hhi⟩
      cases upper <;> simpa [sideIm, abs_neg] using habs_s
    have hsq_id : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_sq : w.im ^ 2 ≤ ((1 / 16 : ℝ) * ‖w‖) ^ 2 := by
      rw [← sq_abs w.im]
      exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have hre_sq : (3 / 4 * ‖w‖) ^ 2 ≤ w.re ^ 2 := by
      have hdiff : (1 - (1 / 16 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2) * ‖w‖ ^ 2 ≥ 0 :=
        mul_nonneg (by norm_num) (sq_nonneg ‖w‖)
      have hrew : ‖w‖ ^ 2 - ((1 / 16 : ℝ) * ‖w‖) ^ 2 - (3 / 4 * ‖w‖) ^ 2 =
          (1 - (1 / 16 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2) * ‖w‖ ^ 2 := by ring
      linarith only [hsq_id, him_sq, hdiff, hrew]
    have hre_ge : 3 / 4 * ‖w‖ ≤ w.re :=
      (sq_le_sq₀ (by positivity) hw_re.le).mp hre_sq
    have hcomb : (63 / 64) * tilt * w.re < sideIm upper w + tilt * w.re := by
      linarith only [hw_cone]
    have hprod : (63 / 64) * tilt * (3 / 4 * ‖w‖) ≤ (63 / 64) * tilt * w.re :=
      mul_le_mul_of_nonneg_left hre_ge (by positivity)
    have h189 : (tilt / 2) * ‖w‖ ≤ (63 / 64) * tilt * (3 / 4 * ‖w‖) := by
      have hdiff : 0 ≤ (189 / 256 - 1 / 2) * (tilt * ‖w‖) :=
        mul_nonneg (by norm_num) (mul_nonneg ht0.le hw_pos.le)
      linarith only [hdiff, show (63 / 64) * tilt * (3 / 4 * ‖w‖) - (tilt / 2) * ‖w‖ =
        (189 / 256 - 1 / 2) * (tilt * ‖w‖) by ring]
    linarith only [hobs_lt, h189, hprod, hcomb]

private lemma inner_padding_le_tilt (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ : ℝ}
    (hq_th : G.threshold < q₀) (h4qR : 4 * q₀ < R₀) :
    G.padding ≤ G.tilt - G.obstacle := by
  by_contra hcon
  have hlt : G.tilt - G.obstacle < G.padding := not_le.mp hcon
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one G.threshold_large) hq_th
  have hball := (G.radial_room upper q₀ R₀ q₀ hq_th h4qR ⟨le_rfl, by linarith only [hq0_pos, h4qR]⟩).2
  set c := (G.tilt - G.obstacle) * q₀
  have hc0 : 0 < c := mul_pos (by linarith [G.obstacle_small, G.tilt_positive]) hq0_pos
  set z : ℂ := ⟨q₀, if upper then -c else c⟩
  have hdist : z ∈ Metric.ball (q₀ : ℂ) (G.padding * |q₀|) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzq : z - (q₀ : ℂ) = (((if upper then -c else c) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    rw [hzq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0_pos]
    have hcq : c < G.padding * q₀ := mul_lt_mul_of_pos_right hlt hq0_pos
    cases upper <;> simp [abs_neg, abs_of_pos hc0, hcq]
  have hz2 := hball hdist
  have hobs := hz2.2.2.2
  have hre : |z.re| = q₀ := by simp [z, abs_of_pos hq0_pos]
  have hσ : (if upper then z.im else -z.im) = -c := by cases upper <;> simp [z]
  rw [hre, hσ] at hobs
  have heq : -c = G.obstacle * q₀ - G.tilt * q₀ := by dsimp [c]; ring
  rw [heq] at hobs
  linarith only [hobs]

private lemma inner_ball_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ : ℝ}
    (hq_th : G.threshold < q₀) (h4qR : 4 * q₀ < R₀) {z₀ : ℂ}
    (hz_pos : 0 < ‖z₀‖) (hz_R : ‖z₀‖ ≤ 2 * R₀)
    (hmarg : (1 + G.tilt) * (G.padding / 2 * ‖z₀‖) ≤
      sideIm upper z₀ + G.tilt * |z₀.re| - G.obstacle * q₀) :
    Metric.ball z₀ (G.padding / 2 * ‖z₀‖) ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hR0_pos : 0 < R₀ := by
    have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one G.threshold_large) hq_th
    linarith only [hq0_pos, h4qR]
  have hp_le := inner_padding_le_tilt G upper hq_th h4qR
  have hp_sm : G.padding / 2 ≤ 1 / 16 := by
    linarith [G.tilt_small, G.obstacle_positive, hp_le]
  have hρ_le : G.padding / 2 * ‖z₀‖ ≤ 1 / 16 * ‖z₀‖ :=
    mul_le_mul_of_nonneg_right hp_sm hz_pos.le
  have hz_n : ‖z‖ < 5 * R₀ := by
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
    linarith only [htri, hz, hρ_le, hz_R, hR0_pos]
  have hfR : 8 * R₀ < G.factor * R₀ := mul_lt_mul_of_pos_right G.factor_large hR0_pos
  have hre_n : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him_n : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hre_1 : -|z.re| ≤ z.re := neg_abs_le z.re
  have hre_2 : z.re ≤ |z.re| := le_abs_self z.re
  have hD_pos : 3 * R₀ < G.factor * R₀ - |z.re| := by linarith only [hfR, hz_n, hre_n]
  have hsl_gt : 6 * R₀ < G.slope * (G.factor * R₀ - |z.re|) := by
    have h1 := mul_lt_mul_of_pos_right G.slope_large (by linarith only [hR0_pos, hD_pos] :
      0 < G.factor * R₀ - |z.re|)
    linarith only [h1, hD_pos]
  have hσ := abs_le.mp (oea_sigma_sub_le upper z z₀)
  have hWre : |z₀.re| - |z.re| ≤ ‖z - z₀‖ := by
    have h1 := abs_sub_abs_le_abs_sub z₀.re z.re
    have h2 := Complex.abs_re_le_norm (z - z₀)
    rw [Complex.sub_re, abs_sub_comm] at h2
    linarith only [h1, h2]
  have ht_sub : G.tilt * |z₀.re| - G.tilt * |z.re| ≤ G.tilt * ‖z - z₀‖ := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hWre G.tilt_positive.le
  have h1t : (1 + G.tilt) * ‖z - z₀‖ < (1 + G.tilt) * (G.padding / 2 * ‖z₀‖) :=
    mul_lt_mul_of_pos_left hz (by linarith [G.tilt_positive])
  have hσ_def : (if upper then z₀.im else -z₀.im) = sideIm upper z₀ ∧
      (if upper then z.im else -z.im) = sideIm upper z := by
    cases upper <;> simp [sideIm]
  refine ⟨by linarith only [hre_1, hre_n, hz_n, hfR, hR0_pos],
    by linarith only [hre_2, hre_n, hz_n, hfR, hR0_pos],
    by linarith only [him_n, hz_n, hsl_gt, hR0_pos], ?_⟩
  rw [hσ_def.2]
  rw [hσ_def.1, hσ_def.2] at hσ
  linarith only [hmarg, h1t, ht_sub, hσ.1]

theorem inner_radial_ball_polygon (G : AdditiveLateralGeometry) (upper : Bool) {q₀ R₀ s : ℝ}
    (hq_th : G.threshold < q₀) (h4qR : 4 * q₀ < R₀) (hs_pos : 0 < s)
    (hq0_s : q₀ ≤ 2 * s) (hs_R0 : s ≤ 2 * R₀) :
    (s : ℂ) ∈ passagePrincipalPolygon G upper q₀ R₀ ∧
    Metric.ball (s : ℂ) (G.padding / 2 * ‖(s : ℂ)‖) ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  have hs_norm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hp_le := inner_padding_le_tilt G upper hq_th h4qR
  have hmarg : (1 + G.tilt) * (G.padding / 2 * ‖(s : ℂ)‖) ≤
      sideIm upper (s : ℂ) + G.tilt * |(s : ℂ).re| - G.obstacle * q₀ := by
    have hside0 : sideIm upper (s : ℂ) = 0 := by cases upper <;> simp [sideIm]
    have hre_s : |(s : ℂ).re| = s := by simp [abs_of_pos hs_pos]
    rw [hs_norm, hside0, hre_s, zero_add]
    have h1 : G.padding / 2 ≤ (G.tilt - G.obstacle) / 2 := by linarith only [hp_le]
    have h2 : (1 + G.tilt) ≤ 9 / 8 := by linarith [G.tilt_small]
    have hto_nn : 0 ≤ G.tilt - G.obstacle := by linarith [G.obstacle_small, G.tilt_positive]
    have h3 : (1 + G.tilt) * (G.padding / 2) ≤ (9 / 8) * ((G.tilt - G.obstacle) / 2) :=
      mul_le_mul h2 h1 (half_pos G.padding_positive).le (by norm_num)
    have h4 : G.obstacle * q₀ ≤ 2 * G.obstacle * s := by
      have hm := mul_le_mul_of_nonneg_left hq0_s G.obstacle_positive.le
      linarith only [hm]
    have h5 : (9 / 8) * ((G.tilt - G.obstacle) / 2) ≤ G.tilt - 2 * G.obstacle := by
      have hobs := G.obstacle_small
      have ht0 := G.tilt_positive
      linarith only [hobs, ht0]
    have h6 : (1 + G.tilt) * (G.padding / 2 * s) ≤ (G.tilt - 2 * G.obstacle) * s := by
      calc (1 + G.tilt) * (G.padding / 2 * s)
          = ((1 + G.tilt) * (G.padding / 2)) * s := by ring
        _ ≤ (G.tilt - 2 * G.obstacle) * s :=
            mul_le_mul_of_nonneg_right (h3.trans h5) hs_pos.le
    linarith only [h4, h6]
  have hball := inner_ball_polygon G upper hq_th h4qR
    (by rw [hs_norm]; exact hs_pos) (by rw [hs_norm]; exact hs_R0) hmarg
  have hmem_poly : (s : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper :=
    hball (Metric.mem_ball_self (by rw [hs_norm]; exact mul_pos (half_pos G.padding_positive) hs_pos))
  exact ⟨⟨hmem_poly, Or.inl (by simp [hs_pos])⟩, hball⟩

theorem inner_arc_segment_geometry (G : AdditiveLateralGeometry) (upper : Bool)
    {θ₀ α₀ q₀ R₀ : ℝ} {q : ℂ} (hθ3 : 3 ≤ θ₀) (hα_tilt : α₀ ≤ G.tilt / 64)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hq_th : G.threshold < q₀) (hq4_le : ‖q‖ / 4 ≤ q₀) (hq0_le : q₀ ≤ ‖q‖) (h4qR : 4 * q₀ < R₀) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ))
      0 < z.re ∧
      ‖q‖ / 2 ≤ ‖z‖ ∧
      ‖z‖ ≤ ‖q‖ ∧
      z ∈ passagePrincipalPolygon G upper q₀ R₀ ∧
      Metric.ball z (G.padding / 2 * ‖z‖) ⊆
        additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  intro t ht z
  have hq_re : 0 < q.re := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_three hθ3) hq.1.le
  have hq_pos : 0 < ‖q‖ := hq_re.trans_le (Complex.re_le_norm q)
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one G.threshold_large) hq_th
  have hz_re_eq : z.re = (1 - t) * ‖q‖ + t * q.re := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, sub_zero, zero_mul]
    ring
  have hz_im_eq : z.im = t * q.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.sub_re, Complex.sub_im, sub_zero]
    ring
  have hz_re : 0 < z.re := by
    rw [hz_re_eq]
    by_cases ht1 : t = 1
    · rw [ht1]; linarith only [hq_re]
    · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      have hm1 : 0 < (1 - t) * ‖q‖ := mul_pos h1t hq_pos
      have hm2 : 0 ≤ t * q.re := mul_nonneg ht.1 hq_re.le
      linarith only [hm1, hm2]
  have hz_hi : ‖z‖ ≤ ‖q‖ := by
    have hzeq : z = ((1 - t : ℝ) : ℂ) * (‖q‖ : ℂ) + (t : ℂ) * q := by
      dsimp only [z]; push_cast; ring
    rw [hzeq]
    have htri := norm_add_le (((1 - t : ℝ) : ℂ) * (‖q‖ : ℂ)) ((t : ℂ) * q)
    have h1t_n : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have ht_n : ‖((t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    rw [norm_mul, norm_mul, h1t_n, ht_n, hqn] at htri
    linarith only [htri]
  have hz_lo : ‖q‖ / 2 ≤ ‖z‖ := by
    have hsq_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq_q : q.re ^ 2 + q.im ^ 2 = ‖q‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcross : 0 ≤ 2 * (1 - t) * t * ‖q‖ * q.re :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr ht.2)) ht.1)
        hq_pos.le) hq_re.le
    have ht_half : 1 / 4 ≤ (1 - t) ^ 2 + t ^ 2 := by
      have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg (t - 1 / 2)
      linarith only [hsq, show (1 - t) ^ 2 + t ^ 2 - 1 / 4 = 2 * (t - 1 / 2) ^ 2 - 1 / 4 + 1 / 2 by ring]
    have hsq_ge : (‖q‖ / 2) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hsq_z, hz_re_eq, hz_im_eq]
      have hexp : ((1 - t) * ‖q‖ + t * q.re) ^ 2 + (t * q.im) ^ 2 =
          ((1 - t) ^ 2 + t ^ 2) * ‖q‖ ^ 2 + t ^ 2 * (q.re ^ 2 + q.im ^ 2 - ‖q‖ ^ 2) +
            2 * (1 - t) * t * ‖q‖ * q.re := by ring
      rw [hexp, hsq_q, sub_self, mul_zero, add_zero]
      have hm := mul_le_mul_of_nonneg_right ht_half (sq_nonneg ‖q‖)
      linarith only [hm, hcross, show (1 / 4 : ℝ) * ‖q‖ ^ 2 = (‖q‖ / 2) ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg z)).mp hsq_ge
  have hsQ : -((G.tilt / 64) * q.re) < (if upper then q.im else -q.im) := by
    have hm := mul_le_mul_of_nonneg_right hα_tilt hq_re.le
    have hq2 : -(α₀ * q.re) < (if upper then q.im else -q.im) := hq.2
    linarith only [hm, hq2]
  have hoK : G.obstacle * q₀ ≤ G.tilt / 4 * ‖q‖ := by
    have h1 := mul_le_mul_of_nonneg_right G.obstacle_small.le hq0_pos.le
    have h2 := mul_le_mul_of_nonneg_left hq0_le (by linarith [G.tilt_positive] : 0 ≤ G.tilt / 4)
    linarith only [h1, h2]
  have hmargQ := oea_margin_real hq_re hsQ (oea_sq_identity upper q) hq_pos
    G.tilt_positive G.tilt_small hoK
  have hp_le := inner_padding_le_tilt G upper hq_th h4qR
  have hp_tilt : G.padding ≤ G.tilt := by linarith [hp_le, G.obstacle_positive]
  have hmargQ_pad : (1 + G.tilt) * (G.padding / 2 * ‖q‖) ≤
      sideIm upper q + G.tilt * q.re - G.obstacle * q₀ := by
    have h1 : (1 + G.tilt) * (G.padding / 2 * ‖q‖) ≤ (1 + G.tilt) * (G.tilt / 2 * ‖q‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [hp_tilt]) hq_pos.le)
        (by linarith [G.tilt_positive])
    have h1t_58 : (1 + G.tilt) * (G.tilt / 2 * ‖q‖) ≤ 5 / 8 * G.tilt * ‖q‖ := by
      have h2 : 1 + G.tilt ≤ 9 / 8 := by linarith [G.tilt_small]
      calc (1 + G.tilt) * (G.tilt / 2 * ‖q‖)
          ≤ (9 / 8) * (G.tilt / 2 * ‖q‖) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (half_pos G.tilt_positive).le hq_pos.le)
        _ = (9 / 16) * (G.tilt * ‖q‖) := by ring
        _ ≤ 5 / 8 * G.tilt * ‖q‖ := by
            have hnn : 0 ≤ G.tilt * ‖q‖ := mul_nonneg G.tilt_positive.le hq_pos.le
            linarith only [hnn]
    have hσ_eq : (if upper then q.im else -q.im) = sideIm upper q := by
      cases upper <;> simp [sideIm]
    rw [hσ_eq] at hmargQ
    linarith only [h1, h1t_58, hmargQ]
  have hmarg0 : (1 + G.tilt) * (G.padding / 2 * ‖q‖) ≤ G.tilt * ‖q‖ - G.obstacle * q₀ := by
    have h1 : G.padding / 2 ≤ (G.tilt - G.obstacle) / 2 := by linarith only [hp_le]
    have h2 : (1 + G.tilt) ≤ 9 / 8 := by linarith [G.tilt_small]
    have h3 : (1 + G.tilt) * (G.padding / 2) ≤ (9 / 8) * ((G.tilt - G.obstacle) / 2) :=
      mul_le_mul h2 h1 (half_pos G.padding_positive).le (by norm_num)
    have h4 : G.obstacle * q₀ ≤ G.obstacle * ‖q‖ :=
      mul_le_mul_of_nonneg_left hq0_le G.obstacle_positive.le
    have h5 : (9 / 8) * ((G.tilt - G.obstacle) / 2) ≤ G.tilt - G.obstacle := by
      linarith [G.obstacle_small, G.tilt_positive]
    have h6 : (1 + G.tilt) * (G.padding / 2 * ‖q‖) ≤ (G.tilt - G.obstacle) * ‖q‖ := by
      calc (1 + G.tilt) * (G.padding / 2 * ‖q‖)
          = ((1 + G.tilt) * (G.padding / 2)) * ‖q‖ := by ring
        _ ≤ (G.tilt - G.obstacle) * ‖q‖ :=
            mul_le_mul_of_nonneg_right (h3.trans h5) hq_pos.le
    linarith only [h4, h6]
  have hmarg_z : (1 + G.tilt) * (G.padding / 2 * ‖z‖) ≤
      sideIm upper z + G.tilt * |z.re| - G.obstacle * q₀ := by
    have hside_z : sideIm upper z = t * sideIm upper q := by
      cases upper <;> simp [sideIm, hz_im_eq]
    rw [hside_z, abs_of_pos hz_re, hz_re_eq]
    have hz_pad : (1 + G.tilt) * (G.padding / 2 * ‖z‖) ≤
        (1 + G.tilt) * (G.padding / 2 * ‖q‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hz_hi (half_pos G.padding_positive).le)
        (by linarith [G.tilt_positive])
    have hm1 := mul_le_mul_of_nonneg_left hmarg0 (sub_nonneg.mpr ht.2)
    have hm2 := mul_le_mul_of_nonneg_left hmargQ_pad ht.1
    linarith only [hz_pad, hm1, hm2]
  have hz_pos : 0 < ‖z‖ := by linarith only [hz_lo, hq_pos]
  have hz_2R0 : ‖z‖ ≤ 2 * R₀ := by linarith only [hz_hi, hq4_le, h4qR, hq0_pos]
  have hball := inner_ball_polygon G upper hq_th h4qR hz_pos hz_2R0 hmarg_z
  have hmem_poly := hball (Metric.mem_ball_self (mul_pos (half_pos G.padding_positive) hz_pos))
  exact ⟨hz_re, hz_lo, hz_hi, ⟨hmem_poly, Or.inl hz_re⟩, hball⟩


private lemma clog_div_two_eq {q : ℂ} (hq : q ≠ 0) :
    Complex.log (q / 2) = Complex.log q - Complex.log 2 := by
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) :=
    (show ((2 : ℝ) : ℂ) = 2 by norm_num) ▸
      (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  let z : ℂ := Complex.log q - (Real.log 2 : ℂ)
  have hzim : z.im = q.arg := by simp [z, Complex.log_im]
  have hexp : Complex.exp z = q / 2 := by
    dsimp [z]
    rw [Complex.exp_sub, Complex.exp_log hq, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hlog2, ← hexp]
  exact Complex.log_exp (hzim ▸ Complex.neg_pi_lt_arg q) (hzim ▸ Complex.arg_le_pi q)

theorem innerClock_half_mem_innerRoom {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {θ₀ α₀ q₀ R₀ : ℝ} {q : ℂ}
    (hθ3 : 3 ≤ θ₀) (hα_tilt : α₀ ≤ T.geometry.tilt / 64)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hadm : ResidualInnerAdmissible T q q₀ R₀) :
    q / 2 ∈ T.geometry.innerRoom upper q₀ R₀ ∧
    q / 2 ∈ passagePrincipalPolygon T.geometry upper q₀ R₀ := by
  rcases hadm with ⟨hq_th, hq4_lt, hq0_lt, h4qR⟩
  have hq_re : 0 < q.re := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_three hθ3) hq.1.le
  have hq_pos : 0 < ‖q‖ := hq_re.trans_le (Complex.re_le_norm q)
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq_th
  have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, h4qR]
  have hnhalf : ‖q / 2‖ = ‖q‖ / 2 := by rw [norm_div]; norm_num
  have hre_half : 0 < (q / 2).re := by simp [hq_re]
  have hcone_half : -((T.geometry.tilt / 64) * (q / 2).re) < sideIm upper (q / 2) := by
    have hm := mul_le_mul_of_nonneg_right hα_tilt hq_re.le
    have hq2 : -(α₀ * q.re) < sideIm upper q := by
      cases upper <;> simpa [sideIm] using hq.2
    have hre2 : (q / 2).re = q.re / 2 := by simp
    have him2 : sideIm upper (q / 2) = sideIm upper q / 2 := by
      cases upper
      · simp [sideIm]; ring
      · simp [sideIm]
    rw [hre2, him2]
    linarith only [hm, hq2]
  have hob_half : T.geometry.obstacle * q₀ - T.geometry.tilt * |(q / 2).re| <
      (if upper then (q / 2).im else -(q / 2).im) := by
    have h := cone_half_margin T.geometry.tilt_positive T.geometry.tilt_small
      T.geometry.obstacle_positive T.geometry.obstacle_small hq0_pos
      (by rw [hnhalf]; positivity) (by rw [hnhalf]; linarith only [hq0_lt])
      hre_half hcone_half
    cases upper <;> simpa [sideIm] using h
  have hpoly_half : q / 2 ∈ additivePolygon T.geometry.factor T.geometry.slope
      T.geometry.obstacle T.geometry.tilt q₀ R₀ upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle T.geometry.factor_large
      T.geometry.slope_large hR0_pos (by rw [hnhalf]; linarith only [hq4_lt, h4qR, hR0_pos])
      hob_half
  have hinner : q / 2 ∈ T.geometry.innerRoom upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.innerRoom
    rw [Set.mem_ofPred_eq]
    exact ⟨hpoly_half, by rw [hnhalf]; linarith only [hq0_lt],
      by rw [hnhalf]; linarith only [hq4_lt, h4qR]⟩
  exact ⟨hinner, ⟨hpoly_half, Or.inl hre_half⟩⟩

private lemma c_core_anchor_le_inv2048
    {S : AdditiveBSpec} {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S)) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
      roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
  intro d r
  have hr16 := additiveBChargeRadius_ge_sixteen d
  have hcc_prod : c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) ≤
      additiveBChargeRoomFraction (additiveBRoomData S) := by
    have hden_pos : 0 < (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
      pow_pos (by linarith only [hr16]) _
    have hcc' : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) /
        (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := hcc
    rwa [le_div_iff₀ hden_pos] at hcc'
  obtain ⟨hf1, hf2, hf3, hf4⟩ := roomFactors_pos_pub (additiveBRoomData S)
  have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
    linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
  have hsum_pos : 0 < roomSlowPathFactor_pub (additiveBRoomData S) +
      roomSlowAnchorFactor_pub (additiveBRoomData S) +
      roomOuterRightFactor_pub (additiveBRoomData S) +
      roomFastPathFactor_pub (additiveBRoomData S) := by linarith only [hf1, hf2, hf3, hf4]
  have hden_pos : 0 < 2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
      roomSlowAnchorFactor_pub (additiveBRoomData S) +
      roomOuterRightFactor_pub (additiveBRoomData S) +
      roomFastPathFactor_pub (additiveBRoomData S)) *
      (1 + max 0 (additiveBRoomData S).boundRatio) :=
    mul_pos (mul_pos (by norm_num) hsum_pos) (by linarith only [hbr])
  have hfrac_le : additiveBChargeRoomFraction (additiveBRoomData S) ≤
      1 / (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) := by
    rw [additiveBChargeRoomFraction_eq_pub]
    exact min_le_right _ _
  have hle := hcc_prod.trans hfrac_le
  rw [le_div_iff₀ hden_pos] at hle
  have hfac_le_den : 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤
      2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
        roomSlowAnchorFactor_pub (additiveBRoomData S) +
        roomOuterRightFactor_pub (additiveBRoomData S) +
        roomFastPathFactor_pub (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by
    calc 2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)
        = (2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)) * 1 := (mul_one _).symm
      _ ≤ (2048 * (roomSlowPathFactor_pub (additiveBRoomData S) +
            roomSlowAnchorFactor_pub (additiveBRoomData S) +
            roomOuterRightFactor_pub (additiveBRoomData S) +
            roomFastPathFactor_pub (additiveBRoomData S))) *
            (1 + max 0 (additiveBRoomData S).boundRatio) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hf1, hf2, hf3, hf4])
            (by norm_num)) hbr zero_le_one (by positivity)
  have hprod_nn : 0 ≤ c' *
      (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
    mul_nonneg hc'.le (pow_nonneg (by linarith only [hr16]) _)
  have hmul_le := (mul_le_mul_of_nonneg_left hfac_le_den hprod_nn).trans hle
  linarith only [hmul_le, show c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
    (2048 * roomSlowAnchorFactor_pub (additiveBRoomData S)) =
    2048 * (c' * (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
      roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]

private lemma pos_slot_rpow_bound (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hge0 : 0 ≤ S.slow.exponent j) {q z : ℂ} {s : ℝ} (hq_pos : 0 < ‖q‖) (hs_pos : 0 < s)
    (hcap : ‖z‖ ^ additiveBDenominator S * s ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖) :
    ‖z ^ residualPositivePower S j‖ * ‖q‖ ^ (-((S.slow.exponent j : ℚ) : ℝ)) *
      s ^ ((S.slow.exponent j : ℚ) : ℝ) ≤
    (8 * additiveBChargeRadius (additiveBDenominator S)) ^
      (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
      roomSlowAnchorFactor_pub (additiveBRoomData S) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
  have hrj_nn : 0 ≤ rj := Rat.cast_nonneg.mpr hge0
  obtain ⟨hcast_eq, hp_le⟩ := residualPositivePower_le_roomBound S j hge0
  have hr16 := additiveBChargeRadius_ge_sixteen d
  have hX_le : ‖z‖ ^ d * s / ‖q‖ ≤ 128 * (8 * r) ^ d := (div_le_iff₀ hq_pos).mpr hcap
  have hkey : (‖z‖ ^ d * s / ‖q‖) ^ rj =
      ‖z ^ residualPositivePower S j‖ * ‖q‖ ^ (-rj) * s ^ rj := by
    rw [norm_pow, Real.div_rpow (by positivity) hq_pos.le,
      Real.mul_rpow (by positivity) hs_pos.le, Real.rpow_neg hq_pos.le,
      ← Real.rpow_natCast ‖z‖ d, ← Real.rpow_mul (norm_nonneg z), mul_comm (d : ℝ) rj,
      ← hcast_eq, Real.rpow_natCast]
    ring
  rw [← hkey]
  have h1 : (‖z‖ ^ d * s / ‖q‖) ^ rj ≤ (128 * (8 * r) ^ d) ^ rj :=
    Real.rpow_le_rpow (div_nonneg (by positivity) hq_pos.le) hX_le hrj_nn
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
  have h128 : (128 : ℝ) ^ rj ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) := by
    have habs : rj = |rj| := (abs_of_nonneg hrj_nn).symm
    rw [habs]
    unfold roomSlowAnchorFactor_pub additiveBRoomData
    dsimp only
    have hs : Real.rpow 128 |rj| ≤
        ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
      Finset.single_le_sum
        (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
        (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
    have heq128 : (128 : ℝ) ^ |rj| = Real.rpow 128 |rj| := rfl
    linarith only [hs, heq128]
  have h8r_pow : ((8 * r) ^ d) ^ rj ≤
      (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) := by
    rw [← Real.rpow_natCast (8 * r) d, ← Real.rpow_mul (by linarith only [hr16]),
      mul_comm (d : ℝ) rj, ← hcast_eq, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by linarith only [hr16]) hp_le
  calc (‖z‖ ^ d * s / ‖q‖) ^ rj
      ≤ (128 : ℝ) ^ rj * ((8 * r) ^ d) ^ rj := h1
    _ ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) *
          (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
        mul_le_mul h128 h8r_pow (Real.rpow_nonneg (by positivity) _)
          (zero_le_one.trans (roomFactors_pos_pub (additiveBRoomData S)).2.1)
    _ = (8 * r) ^ (d * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
          roomSlowAnchorFactor_pub (additiveBRoomData S) := mul_comm _ _

theorem residualInnerSlowArguments_boxes
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {q z : ℂ} {R₀ : ℝ} (hq_pos : 0 < ‖q‖) (hR0_pos : 0 < R₀)
    (hcap : ‖z‖ ^ additiveBDenominator S * R₀ ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {u : ℂ} (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2) :
    let y := additiveBComplexBounded C w
    ‖fun i : Fin (S.slow.count + 1) =>
      residualInnerSlowArguments S q z y u (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
      A.formal.profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualInnerSlowArguments S q z y u (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < A.formal.ordinaryRadius ∧
    residualInnerAmplitudes S q z y ∈
      radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R₀ ∧
    ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
  intro y
  obtain ⟨ho_form, _, hp_form, _, ho_par, ho_st, _⟩ := commonRadii_bounds P
  obtain ⟨_, _, hy_χ, _, _, _, _, _, _, hy_η⟩ :=
    boundedPoint_radii_bounds P hc' hcc (chargeRoom_to_boundedBox_full P C hw)
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hc'_anc := c_core_anchor_le_inv2048 hc' hcc
  have hPprof_pos : 0 < P.profileRadius := P.profileRadius_positive
  have hPord_pos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  have hprof : ‖fun i : Fin (S.slow.count + 1) =>
      residualInnerSlowArguments S q z y u (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ < P.profileRadius := by
    rw [pi_norm_lt_iff hPprof_pos]
    intro i
    have hslot : residualInnerSlowArguments S q z y u (Fin.castAdd (1 + S.ordinaryDimension) i) =
        residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) := by
      simp [residualInnerSlowArguments, Fin.append_left]
    rw [hslot]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight, Fin.append_left]
      have hamp_j : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [residualInnerAmplitudes, Fin.append_left]
      rw [hamp_j, hw_eq]
      have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
        (norm_le_pi_norm y.2.1 j).trans hy_χ.le
      let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      by_cases hlt0 : S.slow.exponent j < 0
      · have hn0 : ¬ (0 < S.slow.exponent j) := not_lt_of_gt hlt0
        simp only [hlt0, hn0, ↓reduceIte, mul_one, norm_mul, Complex.norm_exp]
        have hrj_neg : rj < 0 := Rat.cast_lt_zero.mpr hlt0
        have hre : (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2).re = |rj| * Real.log 2 := by
          have hl2 : (Complex.log 2).re = Real.log 2 := by rw [Complex.log_re]; norm_num
          simp [rj, Complex.mul_re, hl2, abs_of_neg hrj_neg]
        rw [hre, show Real.exp (|rj| * Real.log 2) = (2 : ℝ) ^ |rj| by
          rw [Real.rpow_def_of_pos two_pos, mul_comm]]
        have h2_le : (2 : ℝ) ^ |rj| ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) := by
          have h128 : (2 : ℝ) ^ |rj| ≤ (128 : ℝ) ^ |rj| :=
            Real.rpow_le_rpow two_pos.le (by norm_num) (abs_nonneg rj)
          unfold roomSlowAnchorFactor_pub additiveBRoomData
          dsimp only
          have hs := Finset.single_le_sum
            (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
            (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          have heq128 : (128 : ℝ) ^ |rj| = Real.rpow 128 |rj| := rfl
          linarith only [h128, hs, heq128]
        have h8r1 : 1 ≤ (8 * additiveBChargeRadius (additiveBDenominator S)) ^
            (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
          one_le_pow₀ (by linarith [additiveBChargeRadius_ge_sixteen (additiveBDenominator S)])
        have hm1 : ‖y.2.1 j‖ * (2 : ℝ) ^ |rj| ≤
            (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) :=
          mul_le_mul hj_norm h2_le (by positivity) (by positivity)
        have hm2 : c' * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
          have h := le_mul_of_one_le_right hc'.le h8r1
          have hm := mul_le_mul_of_nonneg_right h (by
            obtain ⟨_, hf2, _, _⟩ := roomFactors_pos_pub (additiveBRoomData S)
            linarith only [hf2] : 0 ≤ roomSlowAnchorFactor_pub (additiveBRoomData S))
          exact hm.trans hc'_anc
        have hm3 := mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ 7 / 4 * P.profileRadius by positivity)
        linarith only [hm1, hm3, hPprof_pos,
          show (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) =
            (7 / 4 * P.profileRadius) * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
      · have hge0 : 0 ≤ S.slow.exponent j := not_lt.mp hlt0
        have hpos_j : 0 < S.slow.exponent j := lt_of_le_of_ne hge0 (S.slow.nonzero j).symm
        simp only [hlt0, hpos_j, ↓reduceIte]
        have hexp_q : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖ =
            ‖q‖ ^ (-rj) := by
          rw [Complex.norm_exp, Real.rpow_def_of_pos hq_pos]
          congr 1; simp [rj, Complex.mul_re, Complex.log_re]; ring
        have hexp_R : ‖(Real.rpow R₀ rj : ℂ)‖ = R₀ ^ rj := by
          change ‖((R₀ ^ rj : ℝ) : ℂ)‖ = R₀ ^ rj
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR0_pos.le _)]
        have hnorm_eq : ‖y.2.1 j * (z ^ residualPositivePower S j *
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) *
              (Real.rpow R₀ rj : ℂ)‖ =
            ‖y.2.1 j‖ * (‖z ^ residualPositivePower S j‖ * ‖q‖ ^ (-rj) * R₀ ^ rj) := by
          rw [norm_mul, norm_mul, norm_mul, hexp_q, hexp_R]; ring
        change ‖y.2.1 j * (z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) *
            (Real.rpow R₀ rj : ℂ)‖ < P.profileRadius
        rw [hnorm_eq]
        have hslot_bd := pos_slot_rpow_bound S j hge0 hq_pos hR0_pos hcap
        have hm1 := mul_le_mul hj_norm hslot_bd (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hc'_anc (show (0 : ℝ) ≤ 7 / 4 * P.profileRadius by positivity)
        linarith only [hm1, hm2, hPprof_pos,
          show (7 / 4 * c' * P.profileRadius) *
            ((8 * additiveBChargeRadius (additiveBDenominator S)) ^
              (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
              roomSlowAnchorFactor_pub (additiveBRoomData S)) =
            (7 / 4 * P.profileRadius) *
              (c' * (8 * additiveBChargeRadius (additiveBDenominator S)) ^
                (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
                roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight, Fin.append_right]
      have hn0 : ¬ (0 : ℚ) < -1 := by norm_num
      have hamp_k : residualInnerAmplitudes S q z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        simp [residualInnerAmplitudes, Fin.append_left, Fin.append_right]
      rw [hamp_k, hw_eq]
      simp only [hn0, ↓reduceIte, mul_one, norm_mul, Complex.norm_ofNat]
      have hy_δ : ‖y.1‖ < 7 / 4 * c' * P.profileRadius := by
        rcases hw with ⟨hδ, _, _, _, _, _⟩
        have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        exact lt_of_lt_of_le (by simpa [y, mul_assoc] using hδ)
          (mul_le_mul_of_nonneg_left hm_p (by positivity))
      have hm := mul_le_mul_of_nonneg_right hc'_small hPprof_pos.le
      linarith only [hy_δ, hm, hPprof_pos]
  have hord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualInnerSlowArguments S q z y u (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < P.ordinaryRadius := by
    rw [pi_norm_lt_iff hPord_pos]
    intro i
    have hslot : residualInnerSlowArguments S q z y u (Fin.natAdd (S.slow.count + 1) i) =
        Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2 i := by
      simp [residualInnerSlowArguments, Fin.append_right]
    simp only [Pi.sub_apply, hslot, additiveBSlowCenter]
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · have hi0 : i0 = 0 := Subsingleton.elim i0 0
      subst hi0; simp only [Fin.append_left]; linarith only [hu, hPord_pos]
    · simp only [Fin.append_right]
      have hi1 := (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) i1).trans hy_η.le
      simp only [Pi.sub_apply] at hi1
      have hm := mul_le_mul_of_nonneg_right hc'_small hPord_pos.le
      linarith only [hi1, hm, hPord_pos]
  have hbox_T : residualInnerAmplitudes S q z y ∈
      radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R₀ := by
    refine ⟨?_, ?_⟩
    · have heq : (fun i : Fin (S.slow.count + 1) =>
          residualInnerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
            (if 0 < additiveSlowWeight S.slow i then
              (Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
          (fun i : Fin (S.slow.count + 1) =>
            residualInnerSlowArguments S q z y u (Fin.castAdd (1 + S.ordinaryDimension) i) *
              (if 0 < additiveSlowWeight S.slow i then
                (Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
        funext i; simp [residualInnerSlowArguments, Fin.append_left]
      rw [heq]
      exact hprof.trans (by linarith [A.formal.profileRoom, hp_form, hPprof_pos])
    · have heq : (fun i : Fin S.ordinaryDimension =>
          residualInnerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2.2.2 := by
        funext i; simp [residualInnerAmplitudes, Fin.append_right]
      rw [heq]
      have hm := mul_le_mul_of_nonneg_right hc'_small hPord_pos.le
      linarith only [hy_η, hm, ho_par, hPord_pos]
  exact ⟨hprof.trans (by linarith only [hp_form, hPprof_pos]),
    hord.trans (by linarith only [ho_form, hPord_pos]),
    hbox_T, by linarith only [hu, ho_st, hPord_pos]⟩

theorem innerFormalArgsAt_box_bounds
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {q z ζ : ℂ} (hq_pos : 0 < ‖q‖) (hqζ : ‖q‖ / 2 ≤ ‖ζ‖)
    (hcap : ‖z‖ ^ additiveBDenominator S * ‖ζ‖ ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {u : ℂ} (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2) :
    let y := additiveBComplexBounded C w
    ‖fun i : Fin (S.slow.count + 1) =>
      innerFormalArgsAt S q z y u ζ (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      P.profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      innerFormalArgsAt S q z y u ζ (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < P.ordinaryRadius := by
  intro y
  have hζ_pos : 0 < ‖ζ‖ := by linarith only [hq_pos, hqζ]
  obtain ⟨_, _, hy_χ, _, _, _, _, _, _, hy_η⟩ :=
    boundedPoint_radii_bounds P hc' hcc (chargeRoom_to_boundedBox_full P C hw)
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeCoreFraction_le_inv4096 _)
  have hc'_anc := c_core_anchor_le_inv2048 hc' hcc
  have hPprof_pos : 0 < P.profileRadius := P.profileRadius_positive
  have hPord_pos : 0 < P.ordinaryRadius := P.ordinaryRadius_positive
  refine ⟨?_, ?_⟩
  · rw [pi_norm_lt_iff hPprof_pos]
    intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have hslot : innerFormalArgsAt S q z y u ζ
          (Fin.castAdd (1 + S.ordinaryDimension) (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log q))
          else z ^ residualPositivePower S j *
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log q))) := by
        simp [innerFormalArgsAt, Fin.append_left]
      rw [hslot]
      have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
        (norm_le_pi_norm y.2.1 j).trans hy_χ.le
      let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      by_cases hlt0 : S.slow.exponent j < 0
      · simp only [hlt0, ↓reduceIte, norm_mul, Complex.norm_exp]
        have hrj_neg : rj < 0 := Rat.cast_lt_zero.mpr hlt0
        have hre : (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log q)).re =
            rj * (Real.log ‖ζ‖ - Real.log ‖q‖) := by
          simp [rj, Complex.mul_re, Complex.sub_re, Complex.log_re]
        have hlog_ge : -Real.log 2 ≤ Real.log ‖ζ‖ - Real.log ‖q‖ := by
          have hdiv : (1 : ℝ) / 2 ≤ ‖ζ‖ / ‖q‖ := (div_le_div_iff₀ two_pos hq_pos).mpr
            (by linarith only [hqζ])
          have hl := Real.log_le_log (by norm_num) hdiv
          rw [Real.log_div hζ_pos.ne' hq_pos.ne', show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
            Real.log_inv] at hl
          exact hl
        have hexp_le : Real.exp (rj * (Real.log ‖ζ‖ - Real.log ‖q‖)) ≤ (2 : ℝ) ^ |rj| := by
          rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2), abs_of_neg hrj_neg]
          refine Real.exp_le_exp.mpr ?_
          have hm := mul_le_mul_of_nonpos_left hlog_ge hrj_neg.le
          linarith only [hm]
        rw [hre]
        have h2_le : (2 : ℝ) ^ |rj| ≤ roomSlowAnchorFactor_pub (additiveBRoomData S) := by
          have h128 : (2 : ℝ) ^ |rj| ≤ (128 : ℝ) ^ |rj| :=
            Real.rpow_le_rpow two_pos.le (by norm_num) (abs_nonneg rj)
          unfold roomSlowAnchorFactor_pub additiveBRoomData
          dsimp only
          have hs := Finset.single_le_sum
            (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
            (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          have heq128 : (128 : ℝ) ^ |rj| = Real.rpow 128 |rj| := rfl
          linarith only [h128, hs, heq128]
        have h8r1 : 1 ≤ (8 * additiveBChargeRadius (additiveBDenominator S)) ^
            (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) :=
          one_le_pow₀ (by linarith [additiveBChargeRadius_ge_sixteen (additiveBDenominator S)])
        have hm1 : ‖y.2.1 j‖ * Real.exp (rj * (Real.log ‖ζ‖ - Real.log ‖q‖)) ≤
            (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) :=
          mul_le_mul hj_norm (hexp_le.trans h2_le) (Real.exp_pos _).le (by positivity)
        have hm2 : c' * roomSlowAnchorFactor_pub (additiveBRoomData S) ≤ 1 / 2048 := by
          have h := le_mul_of_one_le_right hc'.le h8r1
          have hm := mul_le_mul_of_nonneg_right h (by
            obtain ⟨_, hf2, _, _⟩ := roomFactors_pos_pub (additiveBRoomData S)
            linarith only [hf2] : 0 ≤ roomSlowAnchorFactor_pub (additiveBRoomData S))
          exact hm.trans hc'_anc
        have hm3 := mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ 7 / 4 * P.profileRadius by positivity)
        linarith only [hm1, hm3, hPprof_pos,
          show (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor_pub (additiveBRoomData S) =
            (7 / 4 * P.profileRadius) * (c' * roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
      · have hge0 : 0 ≤ S.slow.exponent j := not_lt.mp hlt0
        simp only [hlt0, ↓reduceIte, norm_mul]
        have hexp_eq : ‖Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
            (Complex.log ζ - Complex.log q))‖ =
            ‖q‖ ^ (-rj) * ‖ζ‖ ^ rj := by
          rw [Complex.norm_exp, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hζ_pos,
            ← Real.exp_add]
          congr 1; simp [rj, Complex.mul_re, Complex.sub_re, Complex.log_re]; ring
        rw [hexp_eq, ← mul_assoc (‖z ^ residualPositivePower S j‖)]
        have hslot_bd := pos_slot_rpow_bound S j hge0 hq_pos hζ_pos hcap
        have hm1 := mul_le_mul hj_norm hslot_bd (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hc'_anc (show (0 : ℝ) ≤ 7 / 4 * P.profileRadius by positivity)
        linarith only [hm1, hm2, hPprof_pos,
          show (7 / 4 * c' * P.profileRadius) *
            ((8 * additiveBChargeRadius (additiveBDenominator S)) ^
              (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
              roomSlowAnchorFactor_pub (additiveBRoomData S)) =
            (7 / 4 * P.profileRadius) *
              (c' * (8 * additiveBChargeRadius (additiveBDenominator S)) ^
                (additiveBDenominator S * (1 + additiveBRoomExponentBound (additiveBRoomData S))) *
                roomSlowAnchorFactor_pub (additiveBRoomData S)) by ring]
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hslot : innerFormalArgsAt S q z y u ζ
          (Fin.castAdd (1 + S.ordinaryDimension) (Fin.natAdd S.slow.count 0)) =
          y.1 * Complex.exp (-((1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log q)) := by
        simp [innerFormalArgsAt, Fin.append_left, Fin.append_right]
      rw [hslot, norm_mul, Complex.norm_exp]
      have hre : (-((1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log q)).re =
          Real.log ‖q‖ - Real.log ‖ζ‖ := by
        simp [Complex.sub_re, Complex.log_re]
      have hexp_le : Real.exp (Real.log ‖q‖ - Real.log ‖ζ‖) ≤ 2 := by
        rw [← Real.log_div hq_pos.ne' hζ_pos.ne', Real.exp_log (div_pos hq_pos hζ_pos)]
        exact (div_le_iff₀ hζ_pos).mpr (by linarith only [hqζ])
      rw [hre]
      have hy_δ : ‖y.1‖ < 7 / 4 * c' * P.profileRadius := by
        rcases hw with ⟨hδ, _, _, _, _, _⟩
        have hm_p : min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ P.profileRadius :=
          ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        exact lt_of_lt_of_le (by simpa [y, mul_assoc] using hδ)
          (mul_le_mul_of_nonneg_left hm_p (by positivity))
      have hm1 := mul_le_mul hy_δ.le hexp_le (Real.exp_pos _).le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hc'_small hPprof_pos.le
      linarith only [hm1, hm2, hPprof_pos]
  · rw [pi_norm_lt_iff hPord_pos]
    intro i
    have hslot : innerFormalArgsAt S q z y u ζ (Fin.natAdd (S.slow.count + 1) i) =
        Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2 i := by
      simp [innerFormalArgsAt, Fin.append_right]
    simp only [Pi.sub_apply, hslot, additiveBSlowCenter]
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · have hi0 : i0 = 0 := Subsingleton.elim i0 0
      subst hi0; simp only [Fin.append_left]; linarith only [hu, hPord_pos]
    · simp only [Fin.append_right]
      have hi1 := (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) i1).trans hy_η.le
      simp only [Pi.sub_apply] at hi1
      have hm := mul_le_mul_of_nonneg_right hc'_small hPord_pos.le
      linarith only [hi1, hm, hPord_pos]

theorem innerFormalArgsAt_eq_formal {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q₀ R₀ : ℝ}
    (hq_th : T.geometry.threshold < q₀) (h4qR : 4 * q₀ < R₀)
    {q z ζ : ℂ} (hq_ne : q ≠ 0) (y : AdditiveBBoundedPoint S) (u : ℂ)
    (hq2_mem : q / 2 ∈ passagePrincipalPolygon T.geometry upper q₀ R₀)
    (hζ_mem : ζ ∈ passagePrincipalPolygon T.geometry upper q₀ R₀) :
    additiveBFormalArguments T.geometry S upper q₀ R₀
      ((q / 2, ζ, residualInnerAmplitudes S q z y), u) =
      innerFormalArgsAt S q z y u ζ := by
  have hℓζ := passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th h4qR hζ_mem
  have hℓq2 := (passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th h4qR
    hq2_mem).trans (clog_div_two_eq hq_ne)
  ext k
  unfold additiveBFormalArguments innerFormalArgsAt
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, lateralSlowProfiles, hℓζ, hℓq2]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
    · have hw_j : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      simp only [residualInnerAmplitudes, Fin.append_left, hw_j]
      rcases lt_or_gt_of_ne (S.slow.nonzero j) with hneg | hpos
      · have hnp : ¬ (0 < S.slow.exponent j) := not_lt.mpr hneg.le
        simp only [hneg, hnp, ↓reduceIte, mul_assoc]
        congr 1
        rw [← Complex.exp_add]
        congr 1; ring
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.mpr hpos.le
        simp only [hpos, hnn, ↓reduceIte, mul_assoc]
        congr 2
        rw [← Complex.exp_add]
        congr 1; ring
    · have hidx0 : idx = 0 := Subsingleton.elim idx 0
      subst hidx0
      have hw_0 : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hnp : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [residualInnerAmplitudes, Fin.append_left, Fin.append_right, hw_0, hnp,
        ↓reduceIte]
      have hexp2 : Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log ζ - (Complex.log q - Complex.log 2))) =
          (2 : ℂ)⁻¹ * Complex.exp (-((1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log q)) := by
        have hsplit : ((-1 : ℚ) : ℂ) * (Complex.log ζ - (Complex.log q - Complex.log 2)) =
            (-Complex.log 2) + (-((1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log q)) := by
          push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_log two_ne_zero]
      rw [hexp2]
      ring
  · simp [Fin.append_right, residualInnerAmplitudes]

/-- Kernel of a drift letter along the inner polygon at moduli `(q₀, R₀)` and clock `q / 2`. -/
def innerLetterKernel {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) {n : ℕ}
    (upper : Bool) (q₀ R₀ : ℝ) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ)
    (e : DriftLetter S n) (ζ : ℂ) : ℂ :=
  T.entry (letterEntry e) upper q₀ R₀ ((q / 2, ζ, residualInnerAmplitudes S q z y), u) *
    Complex.exp (((letterFastPower S e : ℚ) : ℂ) * Complex.log ζ)

/-- Modulus-free anchor matrix at `(R : ℂ)` for the inner word ODE. -/
def innerAnchorMatrix {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (R : ℝ) (q z : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ) (ε : ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  fun a b =>
    if a = b then 1
    else if b < a then 0
    else (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a.val b.val
      (max 1 ⌊ε * R⌋₊) (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)

theorem innerAnchorMatrix_unitUpperTriangular {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {n L : ℕ} (w_word : Fin L → DriftLetter S n)
    (R : ℝ) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) (ε : ℝ) :
    (∀ a, innerAnchorMatrix P w_word R q z y u ε a a = 1) ∧
    (∀ a b, b < a → innerAnchorMatrix P w_word R q z y u ε a b = 0) := by
  refine ⟨fun a => by simp [innerAnchorMatrix], fun a b hba => ?_⟩
  have hne : a ≠ b := ne_of_gt hba
  simp [innerAnchorMatrix, hne, hba]

/-- Anchor-normalized inner word fundamental matrix on `passagePrincipalPolygon`. -/
def innerWordMatrix {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {n L : ℕ}
    (θ₀ : ℝ) (upper : Bool) (w_word : Fin L → DriftLetter S n) (ε : ℝ)
    (R : ℝ) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) (ζ : ℂ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  if 0 < R then
    let q₀ := residualInnerModulus T θ₀ q R
    let R₀ := residualOuterModulus θ₀ R
    superdiagODESolve
      (passagePrincipalPolygon T.geometry upper q₀ R₀)
      (lateralApex upper * (q₀ : ℂ))
      (R : ℂ)
      (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (innerAnchorMatrix P w_word R q z y u ε)
      ζ
  else 0

/-- Rescaled `(i, m)` inner word entry `q^{-deg(i, m)} * innerWordMatrix(q)_{i, m}`. -/
def wordInnerVal {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) {n L : ℕ}
    (θ₀ : ℝ) (upper : Bool) (w_word : Fin L → DriftLetter S n)
    (i m : Fin (L + 1)) (ε : ℝ)
    (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ) : ℂ :=
  Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q) *
    innerWordMatrix P θ₀ upper w_word ε R q z (additiveBComplexBounded C w) u q i m

/-- Formal coefficient of order `k` in `q⁻¹` of `wordInnerVal`. -/
def wordInnerFormal {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1))
    (k : ℕ) (z : ℂ) (w : ComplexSpace a) (u : ℂ) : ℂ :=
  ((P.formal L (wordEntries w_word) (wordDegrees w_word)).polynomial i.val m.val k
    (residualInnerFormalArguments S z (additiveBComplexBounded C w) u)).coeff 0

private lemma analyticOnNhd_iteratedDeriv_open {U : Set ℂ} :
    ∀ (l : ℕ) {f : ℂ → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ (iteratedDeriv l f) U
  | 0, _, hf => hf
  | l + 1, f, hf => fun z hz => by
      rw [iteratedDeriv_succ]
      exact (analyticOnNhd_iteratedDeriv_open l hf z hz).deriv

private lemma iteratedDeriv_sub_ball {c₀ : ℂ} {ρ : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball c₀ ρ)) (hg : AnalyticOnNhd ℂ g (Metric.ball c₀ ρ)) :
    ∀ (l : ℕ) {v : ℂ}, v ∈ Metric.ball c₀ ρ →
      iteratedDeriv l (fun w => f w - g w) v = iteratedDeriv l f v - iteratedDeriv l g v
  | 0, _, _ => rfl
  | l + 1, v, hv => by
      have hev : iteratedDeriv l (fun w => f w - g w) =ᶠ[nhds v]
          fun w => iteratedDeriv l f w - iteratedDeriv l g w :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hv) fun w hw =>
          iteratedDeriv_sub_ball hf hg l hw
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_succ]
      have hfl := (analyticOnNhd_iteratedDeriv_open l hf v hv).differentiableAt.hasDerivAt
      have hgl := (analyticOnNhd_iteratedDeriv_open l hg v hv).differentiableAt.hasDerivAt
      exact (hfl.sub hgl).deriv

/-- Exact inner-modulus congruence `q₁ ≤ q₂` at fixed outer modulus `R₀` for `T.entry (letterEntry e)`. -/
theorem entry_moduli_congr {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {n : ℕ} (e : DriftLetter S n) (upper : Bool) {q₁ q₂ R₀ : ℝ}
    (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂)
    {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ T.geometry.innerRoom upper q₁ R₀)
    (hz₂ : z₂ ∈ T.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      T.profileRadius T.parameterRadius R₀)
    (hprof : ∀ ζ ∈ T.geometry.domain upper q₂ R₀,
      lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles T.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    {u : ℂ} (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius)
    {ζ : ℂ} (hζ : ζ ∈ T.geometry.domain upper q₂ R₀) :
    T.entry (letterEntry e) upper q₁ R₀ ((z₁, ζ, a₁), u) =
      T.entry (letterEntry e) upper q₂ R₀ ((z₂, ζ, a₂), u) := by
  have hev : (fun v => T.driftCoefficient upper q₁ R₀ (letterIndex e) ((z₁, ζ, a₁), v)) =ᶠ[nhds u]
      (fun v => T.driftCoefficient upper q₂ R₀ (letterIndex e) ((z₂, ζ, a₂), v)) := by
    have hu_mem : u ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    refine Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hu_mem) fun v hv => ?_
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    exact (residual_moduli_congr T upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha₁ ha₂ hprof hord
      (letterIndex e) hv' ζ hζ).2
  exact hev.iteratedDeriv_eq (letterL e).val

/-- Outer-modulus comparison `R₁ ≤ R₂` at fixed inner modulus `q₀` for `T.entry (letterEntry e)` via
`residual_anchor_wide` and `cauchy_iteratedDeriv_bound`. -/
theorem entry_anchor_wide_diff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    {n : ℕ} (e : DriftLetter S n) :
    ∃ c C_e : ℝ, 0 < c ∧ 0 < C_e ∧
      ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (z₁ ζ : ℂ)
        (a₁ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ),
        T.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ →
        z₁ ∈ T.geometry.innerRoom upper q₀ R₁ →
        z₁ ∈ T.geometry.innerRoom upper q₀ R₂ →
        ζ ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q₀ R₁ upper →
        ‖ζ‖ ≤ R₁ →
        a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R₁ →
        a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R₂ →
        ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 →
        ‖T.entry (letterEntry e) upper q₀ R₁ ((z₁, ζ, a₁), u) -
          T.entry (letterEntry e) upper q₀ R₂ ((z₁, ζ, a₁), u)‖ ≤
          C_e * Real.exp (-(c * R₁)) := by
  obtain ⟨c, M, hc, hM_nn, _, hwide⟩ :=
    residual_anchor_wide T false (.left (letterLeft e))
  let l := (letterL e).val
  let ρ₀ := T.stateRadius / 4
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity [T.stateRadius_positive]
  let fac : ℝ := (l.factorial : ℝ) * (4 / ρ₀) ^ l
  let C_e : ℝ := max 1 (fac * M (letterRight e))
  refine ⟨c, C_e, hc, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro upper q₀ R₁ R₂ z₁ ζ a₁ u hq₀ h4R₁ hR₁₂ hz₁₁ hz₁₂ hζ_poly hζ_R₁ ha₁₁ ha₁₂ hu
  have hR₂ : 4 * q₀ < R₂ := lt_of_lt_of_le h4R₁ hR₁₂
  let f₁ : ℂ → ℂ := fun v => T.driftCoefficient upper q₀ R₁ (letterIndex e) ((z₁, ζ, a₁), v)
  let f₂ : ℂ → ℂ := fun v => T.driftCoefficient upper q₀ R₂ (letterIndex e) ((z₁, ζ, a₁), v)
  have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (S.stateCenter : ℂ) ρ₀) := by
    intro v hv
    have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have hv' : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
        simpa [ρ₀, Metric.mem_ball, dist_eq_norm] using hv
      linarith [T.stateRadius_positive]
    have hdom : ((z₁, ζ, a₁), v) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₁ :=
      ⟨hz₁₁, Or.inl (Or.inl hζ_poly), ha₁₁, hv_st⟩
    exact (T.drift_analytic upper q₀ R₁ (letterIndex e) hq₀ h4R₁ _ hdom).comp
      (analyticAt_const.prod analyticAt_id)
  have hf₂_an : AnalyticOnNhd ℂ f₂ (Metric.ball (S.stateCenter : ℂ) ρ₀) := by
    intro v hv
    have hv_st : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have hv' : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
        simpa [ρ₀, Metric.mem_ball, dist_eq_norm] using hv
      linarith [T.stateRadius_positive]
    have hpoly₂ : ζ ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
        T.geometry.tilt q₀ R₂ upper := by
      rcases hζ_poly with ⟨h1, h2, h3, h4⟩
      have hf_pos : 0 < T.geometry.factor := lt_trans (by norm_num) T.geometry.factor_large
      have hs_pos : 0 < T.geometry.slope := lt_trans (by norm_num) T.geometry.slope_large
      have hfR : T.geometry.factor * R₁ ≤ T.geometry.factor * R₂ :=
        mul_le_mul_of_nonneg_left hR₁₂ hf_pos.le
      have hsl : T.geometry.slope * (T.geometry.factor * R₁ - |ζ.re|) ≤
          T.geometry.slope * (T.geometry.factor * R₂ - |ζ.re|) :=
        mul_le_mul_of_nonneg_left (by linarith only [hfR]) hs_pos.le
      exact ⟨by linarith only [h1, hfR], by linarith only [h2, hfR],
        by linarith only [h3, hsl], h4⟩
    have hdom : ((z₁, ζ, a₁), v) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₂ :=
      ⟨hz₁₂, Or.inl (Or.inl hpoly₂), ha₁₂, hv_st⟩
    exact (T.drift_analytic upper q₀ R₂ (letterIndex e) hq₀ hR₂ _ hdom).comp
      (analyticAt_const.prod analyticAt_id)
  have hdiff_an : AnalyticOnNhd ℂ (fun v => f₁ v - f₂ v) (Metric.ball (S.stateCenter : ℂ) ρ₀) :=
    fun v hv => (hf₁_an v hv).sub (hf₂_an v hv)
  have hdiff_bd : ∀ v ∈ Metric.ball (S.stateCenter : ℂ) ρ₀,
      ‖f₁ v - f₂ v‖ ≤ M (letterRight e) * Real.exp (-(c * R₁)) := by
    intro v hv
    have hv' : ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 := by
      simpa [ρ₀, Metric.mem_ball, dist_eq_norm] using hv
    exact hwide upper q₀ R₁ R₂ z₁ ζ a₁ v (letterRight e) hq₀ h4R₁ hR₁₂ hz₁₁ hζ_poly hζ_R₁ ha₁₂ hv'
  have hu_half : u ∈ Metric.ball (S.stateCenter : ℂ) (ρ₀ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [ρ₀]
    linarith only [hu]
  have hu_full : u ∈ Metric.ball (S.stateCenter : ℂ) ρ₀ :=
    Metric.ball_subset_ball (by linarith only [hρ₀]) hu_half
  have hcau := cauchy_iteratedDeriv_bound hρ₀ hdiff_an hdiff_bd l hu_half
  have hsub_eq := iteratedDeriv_sub_ball hf₁_an hf₂_an l hu_full
  change ‖iteratedDeriv l f₁ u - iteratedDeriv l f₂ u‖ ≤ _
  rw [← hsub_eq]
  calc ‖iteratedDeriv l (fun w => f₁ w - f₂ w) u‖
      ≤ fac * (M (letterRight e) * Real.exp (-(c * R₁))) := hcau
    _ = (fac * M (letterRight e)) * Real.exp (-(c * R₁)) := by ring
    _ ≤ C_e * Real.exp (-(c * R₁)) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le

/-! ### 3. `SlowChargeInnerParam` analyticity, formal bounds, uniform radial-arc bounds, and anchor comparison -/

private lemma analyticAt_complexSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {f : E → ComplexSpace k} {x : E}
    (hf : ∀ i : Fin k, AnalyticAt ℂ (fun p => f p i) x) :
    AnalyticAt ℂ f x := by
  have heq : f = fun p => ∑ i : Fin k, f p i • Pi.single i (1 : ℂ) := by
    ext p j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i).smul analyticAt_const

private lemma isOpen_additiveInnerRoom_local (θ₀ α₀ : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom θ₀ α₀ upper) := by
  unfold additiveInnerRoom
  rw [Set.ofPred_and]
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  cases upper
  · simpa using isOpen_lt Complex.continuous_im (continuous_const.mul Complex.continuous_re)
  · simpa using isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im

private lemma additiveInnerRoom_slit {θ₀ α₀ : ℝ} {upper : Bool} (hθ0 : 0 ≤ θ₀) {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) :
    0 < q.re ∧ q ∈ Complex.slitPlane := by
  have hre : 0 < q.re := lt_of_le_of_lt hθ0 hq.1
  exact ⟨hre, Complex.mem_slitPlane_iff.mpr (Or.inl hre)⟩

private lemma domR_cap_R0 (S : AdditiveBSpec) {θ₀ α₀ R : ℝ} {upper : Bool} {q z : ℂ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hz : ‖z‖ < 2 * additiveBChargeRadius (additiveBDenominator S))
    (hcap : ‖z‖ ^ additiveBDenominator S * R < 128 * ‖q‖) :
    ‖z‖ ^ additiveBDenominator S * residualOuterModulus θ₀ R ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖ := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  have hd_pos : 0 < d := additiveBDenominator_pos S
  have hr16 := additiveBChargeRadius_ge_sixteen d
  have h8r_128 : 128 ≤ (8 * r) ^ d := by
    calc (128 : ℝ) = 128 ^ 1 := (pow_one _).symm
      _ ≤ (8 * r) ^ 1 := pow_le_pow_left₀ (by norm_num) (by linarith only [hr16]) 1
      _ ≤ (8 * r) ^ d := pow_le_pow_right₀ (by linarith only [hr16]) hd_pos
  unfold residualOuterModulus
  rcases max_choice (2 * R) (4 * θ₀) with hmax | hmax
  · rw [hmax]
    calc ‖z‖ ^ d * (2 * R) = 2 * (‖z‖ ^ d * R) := by ring
      _ ≤ 2 * (128 * ‖q‖) := mul_le_mul_of_nonneg_left hcap.le zero_le_two
      _ = 256 * ‖q‖ := by ring
      _ ≤ (128 * (8 * r) ^ d) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [h8r_128]) (norm_nonneg q)
  · rw [hmax]
    have hθ_q : θ₀ ≤ ‖q‖ := hq.1.le.trans (Complex.re_le_norm q)
    have hzd : ‖z‖ ^ d ≤ (8 * r) ^ d :=
      pow_le_pow_left₀ (norm_nonneg z) (hz.le.trans (by linarith only [hr16])) d
    by_cases hθ0 : 0 ≤ θ₀
    · calc ‖z‖ ^ d * (4 * θ₀)
          ≤ (8 * r) ^ d * (4 * ‖q‖) :=
            mul_le_mul hzd (by linarith only [hθ_q]) (by positivity) (by positivity)
        _ = (4 * (8 * r) ^ d) * ‖q‖ := by ring
        _ ≤ (128 * (8 * r) ^ d) * ‖q‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith [h8r_128]) (norm_nonneg q)
    · have hnp : ‖z‖ ^ d * (4 * θ₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg z) d) (by linarith only [hθ0])
      exact hnp.trans (by positivity)

private lemma analyticAt_bounded_parts {S : AdditiveBSpec}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fy : E → AdditiveBBoundedPoint S} {x : E} (hy : AnalyticAt ℂ fy x) :
    AnalyticAt ℂ (fun p => (fy p).1) x ∧
    (∀ j : Fin S.slow.count, AnalyticAt ℂ (fun p => (fy p).2.1 j) x) ∧
    (∀ j : Fin S.ordinaryDimension, AnalyticAt ℂ (fun p => (fy p).2.2.2.2.2 j) x) := by
  have h1 : AnalyticAt ℂ (fun p => (fy p).1) x :=
    analyticAt_fst.comp (f := fy) hy
  have h2 : AnalyticAt ℂ (fun p => (fy p).2) x :=
    analyticAt_snd.comp (f := fy) hy
  have h21 : AnalyticAt ℂ (fun p => (fy p).2.1) x :=
    analyticAt_fst.comp (f := fun p => (fy p).2) h2
  have h22 : AnalyticAt ℂ (fun p => (fy p).2.2) x :=
    analyticAt_snd.comp (f := fun p => (fy p).2) h2
  have h222 : AnalyticAt ℂ (fun p => (fy p).2.2.2) x :=
    analyticAt_snd.comp (f := fun p => (fy p).2.2) h22
  have h2222 : AnalyticAt ℂ (fun p => (fy p).2.2.2.2) x :=
    analyticAt_snd.comp (f := fun p => (fy p).2.2.2) h222
  have h22222 : AnalyticAt ℂ (fun p => (fy p).2.2.2.2.2) x :=
    analyticAt_snd.comp (f := fun p => (fy p).2.2.2.2) h2222
  refine ⟨h1, fun j => ?_, fun j => ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt ((fy x).2.1)).comp
      (f := fun p => (fy p).2.1) h21
  · exact ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt ((fy x).2.2.2.2.2)).comp
      (f := fun p => (fy p).2.2.2.2.2) h22222

private lemma residualInnerFormalArguments_analytic
    {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {p : ℂ × ComplexSpace a × ℂ} :
    AnalyticAt ℂ
      (fun x : ℂ × ComplexSpace a × ℂ =>
        residualInnerFormalArguments S x.1 (additiveBComplexBounded C x.2.1) x.2.2) p := by
  refine analyticAt_complexSpace fun k => ?_
  have hx2 : AnalyticAt ℂ (fun x : ℂ × ComplexSpace a × ℂ => x.2) p := analyticAt_snd
  have hx21 : AnalyticAt ℂ (fun x : ℂ × ComplexSpace a × ℂ => x.2.1) p :=
    analyticAt_fst.comp (f := fun x : ℂ × ComplexSpace a × ℂ => x.2) hx2
  have hw_an : AnalyticAt ℂ (fun x : ℂ × ComplexSpace a × ℂ => additiveBComplexBounded C x.2.1) p :=
    ((additiveBComplexBoundedCLM C).analyticAt p.2.1).comp
      (f := fun x : ℂ × ComplexSpace a × ℂ => x.2.1) hx21
  obtain ⟨hδ_an, hχ_an, hη_an⟩ := analyticAt_bounded_parts hw_an
  have hz_an : AnalyticAt ℂ (fun x : ℂ × ComplexSpace a × ℂ => x.1) p := analyticAt_fst
  have hu_an : AnalyticAt ℂ (fun x : ℂ × ComplexSpace a × ℂ => x.2.2) p :=
    analyticAt_snd.comp (f := fun x : ℂ × ComplexSpace a × ℂ => x.2) hx2
  unfold residualInnerFormalArguments
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
    · simp only [Fin.append_left]
      by_cases hlt0 : S.slow.exponent j < 0
      · simp only [hlt0, ↓reduceIte, mul_one]; exact hχ_an j
      · simp only [hlt0, ↓reduceIte]; exact (hχ_an j).mul (hz_an.pow _)
    · simp only [Fin.append_right]
      exact hδ_an
  · simp only [Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hu_an
    · simp only [Fin.append_right]; exact hη_an j

theorem wordInnerFormal_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m) (k : ℕ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace a × ℂ => wordInnerFormal P C w_word i m k p.1 p.2.1 p.2.2)
      (Metric.ball 0 (8 * r) ×ˢ room ×ˢ
        Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2)) := by
  intro d r room p hp
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  have hzn : ‖p.1‖ < 8 * r := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
  have hu : ‖p.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hp.2.2
  have hcap1 : ‖p.1‖ ^ d * ‖(1 : ℂ)‖ ≤ (128 * (8 * r) ^ d) * ‖(1 : ℂ)‖ := by
    rw [norm_one, mul_one, mul_one]
    have h1 : ‖p.1‖ ^ d ≤ (8 * r) ^ d := pow_le_pow_left₀ (norm_nonneg _) hzn.le d
    have h8r : 0 ≤ (8 * r) ^ d := by positivity [additiveBChargeRadius_ge_sixteen d]
    linarith only [h1, h8r]
  obtain ⟨hp_sl, hp_or⟩ := innerFormalArgsAt_box_bounds P hc' hcc C
    (by simp : 0 < ‖(1 : ℂ)‖) (by norm_num : ‖(1 : ℂ)‖ / 2 ≤ ‖(1 : ℂ)‖) hcap1 hp.2.1 hu
  rw [innerFormalArgsAt_self] at hp_sl hp_or
  have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
      residualInnerFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2
        (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
    hp_sl.trans_le ((by linarith [P.profileRadius_positive] :
      P.profileRadius ≤ 8 * P.profileRadius).trans
      (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
  have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
      residualInnerFormalArguments S p.1 (additiveBComplexBounded C p.2.1) p.2.2
        (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
    hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] :
      P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
      (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
  exact (B.analytic i.val m.val k 0 him.le (Nat.le_of_lt_succ m.isLt) _ ⟨hp_B1, hp_B2⟩).comp
    (f := fun x : ℂ × ComplexSpace a × ℂ =>
      residualInnerFormalArguments S x.1 (additiveBComplexBounded C x.2.1) x.2.2)
    (residualInnerFormalArguments_analytic C)

theorem wordInnerFormal_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m)
    {G_gev : ℝ} (hB_le : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ G_gev)
    (k : ℕ) {z : ℂ} (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    {w : ComplexSpace a}
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    {u : ℂ} (hu : u ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2)) :
    ‖wordInnerFormal P C w_word i m k z w u‖ ≤ G_gev ^ (k + 1) * (k.factorial : ℝ) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  have hu' : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hcap1 : ‖z‖ ^ d * ‖(1 : ℂ)‖ ≤ (128 * (8 * r) ^ d) * ‖(1 : ℂ)‖ := by
    rw [norm_one, mul_one, mul_one]
    have h1 : ‖z‖ ^ d ≤ (8 * r) ^ d := pow_le_pow_left₀ (norm_nonneg _) hz.le d
    have h8r : 0 ≤ (8 * r) ^ d := by positivity [additiveBChargeRadius_ge_sixteen d]
    linarith only [h1, h8r]
  obtain ⟨hp_sl, hp_or⟩ := innerFormalArgsAt_box_bounds P hc' hcc C
    (by simp : 0 < ‖(1 : ℂ)‖) (by norm_num : ‖(1 : ℂ)‖ / 2 ≤ ‖(1 : ℂ)‖) hcap1 hw hu'
  rw [innerFormalArgsAt_self] at hp_sl hp_or
  have hp_B1 : ‖fun a_i : Fin (S.slow.count + 1) =>
      residualInnerFormalArguments S z (additiveBComplexBounded C w) u
        (Fin.castAdd (1 + S.ordinaryDimension) a_i)‖ < B.profileRadius :=
    hp_sl.trans_le ((by linarith [P.profileRadius_positive] :
      P.profileRadius ≤ 8 * P.profileRadius).trans
      (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
  have hp_B2 : ‖(fun a_i : Fin (1 + S.ordinaryDimension) =>
      residualInnerFormalArguments S z (additiveBComplexBounded C w) u
        (Fin.natAdd (S.slow.count + 1) a_i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
    hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] :
      P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
      (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
  have hgev := B.gevrey i.val m.val k _ him.le (Nat.le_of_lt_succ m.isLt) hp_B1 hp_B2
  have h0_le : ‖wordInnerFormal P C w_word i m k z w u‖ ≤
      ∑ l ∈ Finset.range (m.val - i.val + 1),
        ‖(B.polynomial i.val m.val k
          (residualInnerFormalArguments S z (additiveBComplexBounded C w) u)).coeff l‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  calc ‖wordInnerFormal P C w_word i m k z w u‖
      ≤ B.constant ^ (k + 1) * (k.factorial : ℝ) := h0_le.trans hgev
    _ ≤ G_gev ^ (k + 1) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ B.constant_positive.le hB_le (k + 1)) (Nat.cast_nonneg _)

private lemma innerFormalArgsAt_analytic_fixed
    {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (ζ₀ : ℂ) {p : ℂ × ℂ × ComplexSpace a × ℂ} (hq_slit : p.1 ∈ Complex.slitPlane) :
    AnalyticAt ℂ
      (fun x : ℂ × ℂ × ComplexSpace a × ℂ =>
        innerFormalArgsAt S x.1 x.2.1 (additiveBComplexBounded C x.2.2.1) x.2.2.2 ζ₀) p := by
  refine analyticAt_complexSpace fun k => ?_
  have hq_an : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.1) p := analyticAt_fst
  have hx2 : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2) p := analyticAt_snd
  have hz_an : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.1) p :=
    analyticAt_fst.comp (f := fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2) hx2
  have hx22 : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2) p :=
    analyticAt_snd.comp (f := fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2) hx2
  have hx221 : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2.1) p :=
    analyticAt_fst.comp (f := fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2) hx22
  have hw_an : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ComplexSpace a × ℂ => additiveBComplexBounded C x.2.2.1) p :=
    ((additiveBComplexBoundedCLM C).analyticAt p.2.2.1).comp
      (f := fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2.1) hx221
  obtain ⟨hδ_an, hχ_an, hη_an⟩ := analyticAt_bounded_parts hw_an
  have hu_an : AnalyticAt ℂ (fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2.2) p :=
    analyticAt_snd.comp (f := fun x : ℂ × ℂ × ComplexSpace a × ℂ => x.2.2) hx22
  have hlog_diff : AnalyticAt ℂ
      (fun x : ℂ × ℂ × ComplexSpace a × ℂ => Complex.log ζ₀ - Complex.log x.1) p :=
    analyticAt_const.sub (hq_an.clog hq_slit)
  unfold innerFormalArgsAt
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
    · simp only [Fin.append_left]
      by_cases hlt0 : S.slow.exponent j < 0
      · simp only [hlt0, ↓reduceIte]
        exact (hχ_an j).mul (analyticAt_const.mul hlog_diff).cexp
      · simp only [hlt0, ↓reduceIte]
        exact (hχ_an j).mul ((hz_an.pow _).mul (analyticAt_const.mul hlog_diff).cexp)
    · simp only [Fin.append_right]
      exact hδ_an.mul (analyticAt_const.mul hlog_diff).cexp
  · simp only [Fin.append_right]
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hu_an
    · simp only [Fin.append_right]; exact hη_an j

private lemma residualInnerAmplitudes_analytic
    {S : AdditiveBSpec} {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fq fz : E → ℂ} {fw : E → ComplexSpace a} {x : E}
    (hfq : AnalyticAt ℂ fq x) (hslit : fq x ∈ Complex.slitPlane)
    (hfz : AnalyticAt ℂ fz x) (hfw : AnalyticAt ℂ fw x) :
    AnalyticAt ℂ
      (fun p => residualInnerAmplitudes S (fq p) (fz p) (additiveBComplexBounded C (fw p))) x := by
  refine analyticAt_complexSpace fun k => ?_
  have hy_an : AnalyticAt ℂ (fun p => additiveBComplexBounded C (fw p)) x :=
    ((additiveBComplexBoundedCLM C).analyticAt (fw x)).comp (f := fw) hfw
  obtain ⟨hδ_an, hχ_an, hη_an⟩ := analyticAt_bounded_parts hy_an
  unfold residualInnerAmplitudes
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) i
    · simp only [Fin.append_left]
      by_cases hlt0 : S.slow.exponent j < 0
      · simp only [hlt0, ↓reduceIte]; exact (hχ_an j).mul analyticAt_const
      · simp only [hlt0, ↓reduceIte]
        exact (hχ_an j).mul ((hfz.pow _).mul (analyticAt_const.mul (hfq.clog hslit)).cexp)
    · simp only [Fin.append_right]
      exact analyticAt_const.mul hδ_an
  · simp only [Fin.append_right]
    exact hη_an j

theorem wordInner_analytic
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (ε : ℝ) (R : ℝ) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ × ComplexSpace a × ℂ =>
        wordInnerVal P C θ₀ upper w_word i m ε R p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
        p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2)} := by
  intro d r θ₀ α₀ room
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : α₀ ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  let E := ℂ × ℂ × ComplexSpace a × ℂ
  let Dom_R : Set E := {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧
    ‖p.2.1‖ < 2 * r ∧ p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
    p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2)}
  by_cases hR : 0 < R
  · intro p₀ hp₀
    let R₀ := residualOuterModulus θ₀ R
    let q₀_star := residualInnerModulus T θ₀ p₀.1 R
    obtain ⟨hadm₀, _⟩ := residualModuli_admissible Pc hp₀.1 hp₀.2.1
    rcases hadm₀ with ⟨hq_th, hq4_lt0, hq0_lt0, h4qR⟩
    have hq0_pos : 0 < q₀_star := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq_th
    have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, h4qR]
    let U_star := passagePrincipalPolygon T.geometry upper q₀_star R₀
    obtain ⟨hU_open, hs_star, hstar, _, hU_slit⟩ :=
      passagePrincipalPolygon_facts T.geometry upper hq0_pos h4qR
    have h2R_R0 : 2 * R ≤ R₀ := le_max_left (2 * R) (4 * θ₀)
    have hR_mem : (R : ℂ) ∈ U_star :=
      (inner_radial_ball_polygon T.geometry upper hq_th h4qR hR
        (by linarith only [hq0_lt0, hp₀.2.1])
        (show R ≤ 2 * R₀ by linarith only [h2R_R0, hR0_pos])).1
    have hp0_U : p₀.1 ∈ U_star := by
      have h1 := (inner_arc_segment_geometry T.geometry upper hθ3 hα_tilt hp₀.1
        hq_th hq4_lt0.le hq0_lt0.le h4qR 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
      simpa using h1
    have hDom_open : IsOpen Dom_R := by
      have h1 : IsOpen {p : E | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
        (isOpen_additiveInnerRoom_local θ₀ α₀ upper).preimage continuous_fst
      have h2 : IsOpen {p : E | ‖p.1‖ < 2 * R} := isOpen_lt continuous_fst.norm continuous_const
      have h3 : IsOpen {p : E | ‖p.2.1‖ < 2 * r} :=
        isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const
      have h4 : IsOpen {p : E | p.2.2.1 ∈ room} :=
        (additiveBChargeRoom_isOpen C _ _ _).preimage
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have h5 : IsOpen {p : E | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
        isOpen_lt (((continuous_fst.comp continuous_snd).norm.pow d).mul continuous_const)
          (continuous_const.mul continuous_fst.norm)
      have h6 : IsOpen {p : E | p.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2)} :=
        Metric.isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
    let V : Set E := {p | p ∈ Dom_R ∧ q₀_star < ‖p.1‖ ∧ ‖p.1‖ < 4 * q₀_star ∧ p.1 ∈ U_star}
    have hV_open : IsOpen V :=
      hDom_open.inter ((isOpen_lt continuous_const continuous_fst.norm).inter
        ((isOpen_lt continuous_fst.norm continuous_const).inter (hU_open.preimage continuous_fst)))
    have hp0_V : p₀ ∈ V := ⟨hp₀, hq0_lt0, by linarith only [hq4_lt0], hp0_U⟩
    -- Joint analyticity of frozen-q₀_star kernel on V ×ˢ U_star
    have ha_star : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
        (fun xw : E × ℂ => innerLetterKernel T upper q₀_star R₀ xw.1.1 xw.1.2.1
          (additiveBComplexBounded C xw.1.2.2.1) xw.1.2.2.2 (w_word r_idx) xw.2)
        (V ×ˢ U_star) := by
      intro r_idx
      let Ω : Set ((E × ℂ) × ℂ) := (V ×ˢ U_star) ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius
      have hΩ_open : IsOpen Ω := (hV_open.prod hU_open).prod Metric.isOpen_ball
      have hmap_an : AnalyticOnNhd ℂ
          (fun pv : (E × ℂ) × ℂ =>
            ((pv.1.1.1 / 2, pv.1.2,
              residualInnerAmplitudes S pv.1.1.1 pv.1.1.2.1
                (additiveBComplexBounded C pv.1.1.2.2.1)), pv.2)) Ω := by
        intro pv hpv
        have hq_sl : pv.1.1.1 ∈ Complex.slitPlane :=
          (additiveInnerRoom_slit (by linarith only [hθ3]) hpv.1.1.1.1).2
        have hp_e : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1) pv :=
          analyticAt_fst.comp (f := fun qv : (E × ℂ) × ℂ => qv.1) analyticAt_fst
        have hq_p : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.1) pv :=
          analyticAt_fst.comp (f := fun qv : (E × ℂ) × ℂ => qv.1.1) hp_e
        have he2 : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.2) pv :=
          analyticAt_snd.comp (f := fun qv : (E × ℂ) × ℂ => qv.1.1) hp_e
        have hz_p : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.2.1) pv :=
          analyticAt_fst.comp (f := fun qv : (E × ℂ) × ℂ => qv.1.1.2) he2
        have he22 : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.2.2) pv :=
          analyticAt_snd.comp (f := fun qv : (E × ℂ) × ℂ => qv.1.1.2) he2
        have hw_p : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.2.2.1) pv :=
          analyticAt_fst.comp (f := fun qv : (E × ℂ) × ℂ => qv.1.1.2.2) he22
        have h1 : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.1.1 / 2) pv := hq_p.div_const
        have h2 : AnalyticAt ℂ (fun qv : (E × ℂ) × ℂ => qv.1.2) pv :=
          analyticAt_snd.comp (f := fun qv : (E × ℂ) × ℂ => qv.1) analyticAt_fst
        have h3 := residualInnerAmplitudes_analytic C hq_p hq_sl hz_p hw_p
        exact (h1.prod (h2.prod h3)).prod analyticAt_snd
      have hdrift_an : AnalyticOnNhd ℂ
          (fun pv : (E × ℂ) × ℂ => T.driftCoefficient upper q₀_star R₀
            (letterIndex (w_word r_idx))
            ((pv.1.1.1 / 2, pv.1.2,
              residualInnerAmplitudes S pv.1.1.1 pv.1.1.2.1
                (additiveBComplexBounded C pv.1.1.2.2.1)), pv.2)) Ω := by
        intro pv hpv
        rcases hpv with ⟨⟨hp_V, hζ_U⟩, hv_ball⟩
        have hadm_p : ResidualInnerAdmissible T pv.1.1.1 q₀_star R₀ :=
          ⟨hq_th, by linarith only [hp_V.2.2.1], hp_V.2.1, h4qR⟩
        have hq_pos : 0 < ‖pv.1.1.1‖ := lt_trans hq0_pos hp_V.2.1
        have hu_p : ‖pv.1.1.2.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hp_V.1.2.2.2.2.2
        have hbox := (residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0_pos
          (domR_cap_R0 S hp_V.1.1 hp_V.1.2.2.1 hp_V.1.2.2.2.2.1) hp_V.1.2.2.2.1 hu_p).2.2.1
        have hv_st : ‖pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
          simpa [Metric.mem_ball, dist_eq_norm] using hv_ball
        have hdom_pv : ((pv.1.1.1 / 2, pv.1.2,
            residualInnerAmplitudes S pv.1.1.1 pv.1.1.2.1
              (additiveBComplexBounded C pv.1.1.2.2.1)), pv.2) ∈
            additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
              upper q₀_star R₀ :=
          ⟨(innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hp_V.1.1 hadm_p).1,
            Or.inl (Or.inl hζ_U.1), hbox, hv_st⟩
        exact (T.drift_analytic upper q₀_star R₀ (letterIndex (w_word r_idx))
          hq_th h4qR _ hdom_pv).comp
          (f := fun pv : (E × ℂ) × ℂ =>
            ((pv.1.1.1 / 2, pv.1.2,
              residualInnerAmplitudes S pv.1.1.1 pv.1.1.2.1
                (additiveBComplexBounded C pv.1.1.2.2.1)), pv.2))
          (hmap_an pv ⟨⟨hp_V, hζ_U⟩, hv_ball⟩)
      have hentry_an := analyticOnNhd_iteratedDeriv_snd hΩ_open (letterL (w_word r_idx)).val hdrift_an
      intro xw hxw
      have hu_x : ‖xw.1.2.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxw.1.1.2.2.2.2.2
      obtain ⟨_, _, _, _, _, ho_st, _⟩ := commonRadii_bounds P
      have hu_st : xw.1.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [hu_x, ho_st, P.ordinaryRadius_positive]
      have h_u1 : AnalyticAt ℂ (fun yz : E × ℂ => yz.1.2) xw :=
        analyticAt_snd.comp (f := fun yz : E × ℂ => yz.1) analyticAt_fst
      have h_u2 : AnalyticAt ℂ (fun yz : E × ℂ => yz.1.2.2) xw :=
        analyticAt_snd.comp (f := fun yz : E × ℂ => yz.1.2) h_u1
      have h_u3 : AnalyticAt ℂ (fun yz : E × ℂ => yz.1.2.2.2) xw :=
        analyticAt_snd.comp (f := fun yz : E × ℂ => yz.1.2.2) h_u2
      have h1 : AnalyticAt ℂ
          (fun yz : E × ℂ => T.entry (letterEntry (w_word r_idx)) upper q₀_star R₀
            ((yz.1.1 / 2, yz.2, residualInnerAmplitudes S yz.1.1 yz.1.2.1
              (additiveBComplexBounded C yz.1.2.2.1)), yz.1.2.2.2)) xw :=
        (hentry_an (xw, xw.1.2.2.2) ⟨hxw, hu_st⟩).comp
          (f := fun yz : E × ℂ => (yz, yz.1.2.2.2))
          (analyticAt_id.prod h_u3)
      have h2 : AnalyticAt ℂ
          (fun yz : E × ℂ =>
            Complex.exp (((letterFastPower S (w_word r_idx) : ℚ) : ℂ) * Complex.log yz.2)) xw :=
        (analyticAt_const.mul (analyticAt_snd.clog (hU_slit hxw.2))).cexp
      exact h1.mul h2
    -- Analyticity of innerAnchorMatrix on V
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    have hC0_an : ∀ a_idx b_idx : Fin (L + 1), AnalyticOnNhd ℂ
        (fun x : E => innerAnchorMatrix P w_word R x.1 x.2.1
          (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε a_idx b_idx) V := by
      intro a_idx b_idx
      by_cases hab : a_idx = b_idx
      · subst hab; simp_rw [show ∀ x : E, innerAnchorMatrix P w_word R x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε a_idx a_idx = 1 from fun _ =>
            (innerAnchorMatrix_unitUpperTriangular P w_word R _ _ _ _ ε).1 a_idx]
        exact analyticOnNhd_const
      · by_cases hba : b_idx < a_idx
        · simp_rw [show ∀ x : E, innerAnchorMatrix P w_word R x.1 x.2.1
              (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε a_idx b_idx = 0 from fun _ =>
              (innerAnchorMatrix_unitUpperTriangular P w_word R _ _ _ _ ε).2 a_idx b_idx hba]
          exact analyticOnNhd_const
        · have hab_lt : a_idx < b_idx := lt_of_le_of_ne (not_lt.mp hba) hab
          intro x hx
          have hq_sl : x.1 ∈ Complex.slitPlane :=
            (additiveInnerRoom_slit (by linarith only [hθ3]) hx.1.1).2
          have hq_pos : 0 < ‖x.1‖ := lt_trans hq0_pos hx.2.1
          have hR_norm : ‖(R : ℂ)‖ = R := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
          have hcap_R : ‖x.2.1‖ ^ d * ‖(R : ℂ)‖ ≤ (128 * (8 * r) ^ d) * ‖x.1‖ := by
            rw [hR_norm]
            have h8r1 : 1 ≤ (8 * r) ^ d :=
              one_le_pow₀ (by linarith [additiveBChargeRadius_ge_sixteen d])
            exact hx.1.2.2.2.2.1.le.trans (mul_le_mul_of_nonneg_right
              (by nlinarith [h8r1]) hq_pos.le)
          have hu_x : ‖x.2.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hx.1.2.2.2.2.2
          obtain ⟨hp_sl, hp_or⟩ := innerFormalArgsAt_box_bounds P hc' hcc C hq_pos
            (by rw [hR_norm]; linarith only [hx.1.2.1]) hcap_R hx.1.2.2.2.1 hu_x
          have hp_B1 := hp_sl.trans_le ((by linarith [P.profileRadius_positive] :
            P.profileRadius ≤ 8 * P.profileRadius).trans
            (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
          have hp_B2 := hp_or.trans_le ((by linarith [P.ordinaryRadius_positive] :
            P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
            (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
          have hX_an := innerFormalArgsAt_analytic_fixed C (R : ℂ) hq_sl
          have hΔ_an : AnalyticAt ℂ (fun y : E => Complex.log (R : ℂ) - Complex.log y.1) x :=
            analyticAt_const.sub (analyticAt_fst.clog hq_sl)
          have htr_eq : ∀ y ∈ V, innerAnchorMatrix P w_word R y.1 y.2.1
              (additiveBComplexBounded C y.2.2.1) y.2.2.2 ε a_idx b_idx =
              Complex.exp ((slowWordDegree (wordDegrees w_word) a_idx.val b_idx.val : ℂ) *
                Complex.log (R : ℂ)) *
              ∑ j ∈ Finset.range (max 1 ⌊ε * R⌋₊),
                Complex.exp (-Complex.log (R : ℂ)) ^ j *
                  ∑ l ∈ Finset.range (b_idx.val - a_idx.val + 1),
                    (B.polynomial a_idx.val b_idx.val j
                      (innerFormalArgsAt S y.1 y.2.1 (additiveBComplexBounded C y.2.2.1)
                        y.2.2.2 (R : ℂ))).coeff l *
                      (Complex.log (R : ℂ) - Complex.log y.1) ^ l := by
            intro y hy
            have hy_pos : 0 < ‖y.1‖ := lt_trans hq0_pos hy.2.1
            have hy_cap : ‖y.2.1‖ ^ d * ‖(R : ℂ)‖ ≤ (128 * (8 * r) ^ d) * ‖y.1‖ := by
              rw [hR_norm]
              have h8r1 : 1 ≤ (8 * r) ^ d :=
                one_le_pow₀ (by linarith [additiveBChargeRadius_ge_sixteen d])
              exact hy.1.2.2.2.2.1.le.trans (mul_le_mul_of_nonneg_right
                (by nlinarith [h8r1]) hy_pos.le)
            have huy : ‖y.2.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
              simpa [Metric.mem_ball, dist_eq_norm] using hy.1.2.2.2.2.2
            obtain ⟨hy_sl, hy_or⟩ := innerFormalArgsAt_box_bounds P hc' hcc C hy_pos
              (by rw [hR_norm]; linarith only [hy.1.2.1]) hy_cap hy.1.2.2.2.1 huy
            have hy_B1 := hy_sl.trans_le ((by linarith [P.profileRadius_positive] :
              P.profileRadius ≤ 8 * P.profileRadius).trans
              (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
            have hy_B2 := hy_or.trans_le ((by linarith [P.ordinaryRadius_positive] :
              P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
              (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
            simp only [innerAnchorMatrix, hab, hba, ↓reduceIte, FormalSlowPrimitives.truncation]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
              (B.log_degree a_idx.val b_idx.val j _ hab_lt.le (Nat.le_of_lt_succ b_idx.isLt)
                hy_B1 hy_B2)) (Complex.log (R : ℂ) - Complex.log y.1)
          have hsum_an : AnalyticAt ℂ
              (fun y : E => Complex.exp ((slowWordDegree (wordDegrees w_word) a_idx.val b_idx.val : ℂ) *
                  Complex.log (R : ℂ)) *
                ∑ j ∈ Finset.range (max 1 ⌊ε * R⌋₊),
                  Complex.exp (-Complex.log (R : ℂ)) ^ j *
                    ∑ l ∈ Finset.range (b_idx.val - a_idx.val + 1),
                      (B.polynomial a_idx.val b_idx.val j
                        (innerFormalArgsAt S y.1 y.2.1 (additiveBComplexBounded C y.2.2.1)
                          y.2.2.2 (R : ℂ))).coeff l *
                        (Complex.log (R : ℂ) - Complex.log y.1) ^ l) x := by
            refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun j _ => ?_)
            refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => ?_)
            have hc_an := (B.analytic a_idx.val b_idx.val j l hab_lt.le
              (Nat.le_of_lt_succ b_idx.isLt) _ ⟨hp_B1, hp_B2⟩).comp
              (f := fun y : E =>
                innerFormalArgsAt S y.1 y.2.1 (additiveBComplexBounded C y.2.2.1) y.2.2.2 (R : ℂ))
              hX_an
            exact hc_an.mul (hΔ_an.pow l)
          exact hsum_an.congr (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hx)
            fun y hy => (htr_eq y hy).symm)
    have hODE_an := superdiagODESolve_param_analytic hV_open hU_open hs_star hR_mem hstar
      (a := fun x r_idx ζ => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
        (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx) ζ)
      (C₀ := fun x => innerAnchorMatrix P w_word R x.1 x.2.1
        (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε)
      ha_star hC0_an i m
    have hdiag_an : AnalyticAt ℂ (fun x : E =>
        superdiagODESolve U_star (lateralApex upper * (q₀_star : ℂ)) (R : ℂ)
          (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx))
          (innerAnchorMatrix P w_word R x.1 x.2.1 (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε)
          x.1 i m) p₀ :=
      (hODE_an (p₀, p₀.1) ⟨hp0_V, hp0_U⟩).comp (f := fun x : E => (x, x.1))
        (analyticAt_id.prod analyticAt_fst)
    have hp0_slit : p₀.1 ∈ Complex.slitPlane :=
      (additiveInnerRoom_slit (by linarith only [hθ3]) hp₀.1).2
    have hpref_an : AnalyticAt ℂ (fun x : E =>
        Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
          Complex.log x.1)) p₀ :=
      (analyticAt_const.mul (analyticAt_fst.clog hp0_slit)).cexp
    -- Pointwise agreement on V via superdiagODE_unique on max q₀ q₀_star
    have heq_V : ∀ x ∈ V,
        wordInnerVal P C θ₀ upper w_word i m ε R x.1 x.2.1 x.2.2.1 x.2.2.2 =
        Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
          Complex.log x.1) *
        superdiagODESolve U_star (lateralApex upper * (q₀_star : ℂ)) (R : ℂ)
          (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx))
          (innerAnchorMatrix P w_word R x.1 x.2.1 (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε)
          x.1 i m := by
      intro x hx
      unfold wordInnerVal innerWordMatrix
      simp only [hR, ↓reduceIte]
      congr 1
      let q₀_x := residualInnerModulus T θ₀ x.1 R
      obtain ⟨hadm_x, _⟩ := residualModuli_admissible Pc hx.1.1 hx.1.2.1
      have hadm_star : ResidualInnerAdmissible T x.1 q₀_star R₀ :=
        ⟨hq_th, by linarith only [hx.2.2.1], hx.2.1, h4qR⟩
      let q_max := max q₀_x q₀_star
      have h4qm : 4 * q_max < R₀ := by
        dsimp [q_max]
        rcases max_choice q₀_x q₀_star with h | h <;> rw [h]
        · exact hadm_x.2.2.2
        · exact hadm_star.2.2.2
      have hadm_max : ResidualInnerAdmissible T x.1 q_max R₀ :=
        ⟨hadm_x.1.trans_le (le_max_left _ _), hadm_x.2.1.trans_le (le_max_left _ _),
          max_lt hadm_x.2.2.1 hadm_star.2.2.1, h4qm⟩
      have hqx_pos : 0 < q₀_x := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm_x.1
      have hqm_pos : 0 < q_max := lt_of_lt_of_le hqx_pos (le_max_left _ _)
      let U_x := passagePrincipalPolygon T.geometry upper q₀_x R₀
      let U_m := passagePrincipalPolygon T.geometry upper q_max R₀
      obtain ⟨hUx_open, hs_x, hstar_x, _, _⟩ :=
        passagePrincipalPolygon_facts T.geometry upper hqx_pos hadm_x.2.2.2
      obtain ⟨hUm_open, hs_m, hstar_m, _, _⟩ :=
        passagePrincipalPolygon_facts T.geometry upper hqm_pos hadm_max.2.2.2
      have hUm_sub_x : U_m ⊆ U_x :=
        passagePrincipalPolygon_mono_q T.geometry upper (le_max_left q₀_x q₀_star)
      have hUm_sub_star : U_m ⊆ U_star :=
        passagePrincipalPolygon_mono_q T.geometry upper (le_max_right q₀_x q₀_star)
      have hR_Um : (R : ℂ) ∈ U_m :=
        (inner_radial_ball_polygon T.geometry upper hadm_max.1 hadm_max.2.2.2 hR
          (by linarith only [hadm_max.2.2.1, hx.1.2.1])
          (show R ≤ 2 * R₀ by linarith only [h2R_R0, hR0_pos])).1
      have hx_Um : x.1 ∈ U_m := by
        simpa using (inner_arc_segment_geometry T.geometry upper hθ3 hα_tilt hx.1.1
          hadm_max.1 hadm_max.2.1.le hadm_max.2.2.1.le hadm_max.2.2.2 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
      have hqx_norm : 0 < ‖x.1‖ := lt_trans hq0_pos hx.2.1
      have hu_x : ‖x.2.2.2 - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx.1.2.2.2.2.2
      obtain ⟨_, _, hbox_x, hu_st⟩ := residualInnerSlowArguments_boxes P hc' hcc C hqx_norm hR0_pos
        (domR_cap_R0 S hx.1.1 hx.1.2.2.1 hx.1.2.2.2.2.1) hx.1.2.2.2.1 hu_x
      -- Analyticity of innerLetterKernel at q₀_x on U_x
      have ha_x : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
          (innerLetterKernel T upper q₀_x R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) U_x := by
        intro r_idx
        obtain ⟨_, _, _, _, hUx_slit⟩ :=
          passagePrincipalPolygon_facts T.geometry upper hqx_pos hadm_x.2.2.2
        let Ωx : Set (ℂ × ℂ) := U_x ×ˢ Metric.ball (S.stateCenter : ℂ) T.stateRadius
        have hΩx_open : IsOpen Ωx := hUx_open.prod Metric.isOpen_ball
        have hmap_x : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ =>
            ((x.1 / 2, pv.1, residualInnerAmplitudes S x.1 x.2.1
              (additiveBComplexBounded C x.2.2.1)), pv.2)) Ωx :=
          fun _ _ => (analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
        have hdr_x : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ =>
            T.driftCoefficient upper q₀_x R₀ (letterIndex (w_word r_idx))
              ((x.1 / 2, pv.1, residualInnerAmplitudes S x.1 x.2.1
                (additiveBComplexBounded C x.2.2.1)), pv.2)) Ωx := by
          intro pv hpv
          have hv' : ‖pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
            simpa [Metric.mem_ball, dist_eq_norm] using hpv.2
          have hdom_x : ((x.1 / 2, pv.1, residualInnerAmplitudes S x.1 x.2.1
              (additiveBComplexBounded C x.2.2.1)), pv.2) ∈
              additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
                T.stateRadius upper q₀_x R₀ :=
            ⟨(innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hx.1.1 hadm_x).1,
              Or.inl (Or.inl hpv.1.1), hbox_x, hv'⟩
          exact (T.drift_analytic upper q₀_x R₀ (letterIndex (w_word r_idx))
            hadm_x.1 hadm_x.2.2.2 _ hdom_x).comp
            (f := fun pv : ℂ × ℂ =>
              ((x.1 / 2, pv.1, residualInnerAmplitudes S x.1 x.2.1
                (additiveBComplexBounded C x.2.2.1)), pv.2))
            (hmap_x pv hpv)
        have hen_x := analyticOnNhd_iteratedDeriv_snd hΩx_open (letterL (w_word r_idx)).val hdr_x
        intro ζ hζ
        have hu_mem : x.2.2.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu_st
        have h1 := (hen_x (ζ, x.2.2.2) ⟨hζ, hu_mem⟩).comp (f := fun z : ℂ => (z, x.2.2.2))
          (analyticAt_id.prod analyticAt_const)
        have h2 : AnalyticAt ℂ
            (fun z : ℂ => Complex.exp (((letterFastPower S (w_word r_idx) : ℚ) : ℂ) * Complex.log z)) ζ :=
          (analyticAt_const.mul (analyticAt_id.clog (hUx_slit hζ))).cexp
        exact h1.mul h2
      have ha_star_x : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
          (innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) U_star := by
        intro r_idx ζ hζ
        exact (ha_star r_idx (x, ζ) ⟨hx, hζ⟩).comp (f := fun z : ℂ => (x, z))
          (analyticAt_const.prod analyticAt_id)
      -- Kernel congruence on U_m: q₀_x = q_max = q₀_star
      have hker_eq : ∀ r_idx : Fin L, ∀ ζ ∈ U_m,
          innerLetterKernel T upper q₀_x R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx) ζ =
          innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx) ζ := by
        intro r_idx ζ hζ
        unfold innerLetterKernel
        congr 1
        have hζ_dom : ζ ∈ T.geometry.domain upper q_max R₀ := Or.inl (Or.inl hζ.1)
        have hz_x := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hx.1.1 hadm_x).1
        have hz_s := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hx.1.1 hadm_star).1
        have hz_m := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hx.1.1 hadm_max).1
        have hz_m_dom : x.1 / 2 ∈ T.geometry.domain upper q_max R₀ := Or.inl (Or.inl hz_m.1)
        have hprof_xm : ∀ w' ∈ T.geometry.domain upper q_max R₀,
            lateralSlowProfiles T.geometry S.slow upper q₀_x R₀
              (x.1 / 2, w', residualInnerAmplitudes S x.1 x.2.1 (additiveBComplexBounded C x.2.2.1)) =
            lateralSlowProfiles T.geometry S.slow upper q_max R₀
              (x.1 / 2, w', residualInnerAmplitudes S x.1 x.2.1 (additiveBComplexBounded C x.2.2.1)) := by
          intro w' hw'
          have hℓw := lateral_logarithm_congr T.geometry upper hadm_x.1 hadm_x.2.2.2
            hadm_max.1 hadm_max.2.2.2 (le_max_left _ _) w' hw'
          have hℓz := lateral_logarithm_congr T.geometry upper hadm_x.1 hadm_x.2.2.2
            hadm_max.1 hadm_max.2.2.2 (le_max_left _ _) (x.1 / 2) hz_m_dom
          ext k; unfold lateralSlowProfiles; rw [hℓw, hℓz]
        have hprof_sm : ∀ w' ∈ T.geometry.domain upper q_max R₀,
            lateralSlowProfiles T.geometry S.slow upper q₀_star R₀
              (x.1 / 2, w', residualInnerAmplitudes S x.1 x.2.1 (additiveBComplexBounded C x.2.2.1)) =
            lateralSlowProfiles T.geometry S.slow upper q_max R₀
              (x.1 / 2, w', residualInnerAmplitudes S x.1 x.2.1 (additiveBComplexBounded C x.2.2.1)) := by
          intro w' hw'
          have hℓw := lateral_logarithm_congr T.geometry upper hadm_star.1 hadm_star.2.2.2
            hadm_max.1 hadm_max.2.2.2 (le_max_right _ _) w' hw'
          have hℓz := lateral_logarithm_congr T.geometry upper hadm_star.1 hadm_star.2.2.2
            hadm_max.1 hadm_max.2.2.2 (le_max_right _ _) (x.1 / 2) hz_m_dom
          ext k; unfold lateralSlowProfiles; rw [hℓw, hℓz]
        have h1 := entry_moduli_congr T (w_word r_idx) upper hadm_x.1 hadm_x.2.2.2
          hadm_max.1 hadm_max.2.2.2 (le_max_left _ _) hz_x hz_m hbox_x hbox_x
          hprof_xm (fun _ => rfl) hu_st hζ_dom
        have h2 := entry_moduli_congr T (w_word r_idx) upper hadm_star.1 hadm_star.2.2.2
          hadm_max.1 hadm_max.2.2.2 (le_max_right _ _) hz_s hz_m hbox_x hbox_x
          hprof_sm (fun _ => rfl) hu_st hζ_dom
        exact h1.trans h2.symm
      -- Both solvers satisfy the same ODE on U_m with identical initial value at (R : ℂ)
      let C₀_x := innerAnchorMatrix P w_word R x.1 x.2.1
        (additiveBComplexBounded C x.2.2.1) x.2.2.2 ε
      let Y_x := superdiagODESolve U_x (lateralApex upper * (q₀_x : ℂ)) (R : ℂ)
        (fun r_idx => innerLetterKernel T upper q₀_x R₀ x.1 x.2.1
          (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) C₀_x
      let Y_s := superdiagODESolve U_star (lateralApex upper * (q₀_star : ℂ)) (R : ℂ)
        (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
          (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) C₀_x
      have hYx_der : ∀ ζ ∈ U_m, ∀ a_i b_i : Fin (L + 1),
          HasDerivAt (fun w' => Y_x w' a_i b_i)
            ((superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
              (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) ζ * Y_x ζ) a_i b_i) ζ := by
        intro ζ hζ a_i b_i
        have hd := superdiagODESolve_hasDerivAt hUx_open hs_x hstar_x (hUm_sub_x hR_Um) ha_x C₀_x
          (hUm_sub_x hζ) a_i b_i
        refine hd.congr_deriv ?_
        have hmat : superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀_x R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) ζ =
            superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
            (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) ζ := by
          ext u1 u2; unfold superdiagMatrix; split_ifs with h
          · exact hker_eq _ ζ hζ
          · rfl
        rw [hmat]
      have hYx_base : Y_x (R : ℂ) = C₀_x := superdiagODESolve_eval_base _ _ _ _ _
      have hYs_der : ∀ ζ ∈ U_m, ∀ a_i b_i : Fin (L + 1),
          HasDerivAt (fun w' => Y_s w' a_i b_i)
            ((superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀_star R₀ x.1 x.2.1
              (additiveBComplexBounded C x.2.2.1) x.2.2.2 (w_word r_idx)) ζ * Y_s ζ) a_i b_i) ζ :=
        fun ζ hζ a_i b_i => superdiagODESolve_hasDerivAt hU_open hs_star hstar hR_mem ha_star_x C₀_x
          (hUm_sub_star hζ) a_i b_i
      have hYs_base : Y_s (R : ℂ) = C₀_x := superdiagODESolve_eval_base _ _ _ _ _
      have hun := superdiagODE_unique hUm_open hs_m hstar_m hYx_der hYs_der hR_Um
        (hYx_base.trans hYs_base.symm) x.1 hx_Um
      exact congrFun (congrFun hun i) m
    exact (hpref_an.mul hdiag_an).congr (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hp0_V)
      fun x hx => (heq_V x hx).symm)
  · intro p hp
    exfalso
    have hq_re := (additiveInnerRoom_slit (by linarith only [hθ3]) hp.1).1
    have hq_pos : 0 < ‖p.1‖ := hq_re.trans_le (Complex.re_le_norm p.1)
    linarith only [hq_pos, hp.2.1, hR]


/-! ### 3b. Lateral bounds, contour working points, and truncation comparison -/

private lemma norm_exp_rat_mul_log_eq_rpow (c : ℚ) {ζ : ℂ} (hζ : 0 < ‖ζ‖) :
    ‖Complex.exp (((c : ℚ) : ℂ) * Complex.log ζ)‖ = ‖ζ‖ ^ ((c : ℚ) : ℝ) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hζ]
  congr 1
  simp [Complex.mul_re, Complex.log_re, Complex.ratCast_re, Complex.ratCast_im]
  ring

private lemma geom_sum_half_le_two_inner (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h := geom_sum_mul (1 / 2 : ℝ) J
  have hn : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  linarith only [h, hn]

private lemma slowWordDegree_cons_step_inner {L : ℕ} (d : Fin L → ℚ) (e : Fin L) {k : ℕ}
    (hek : e.val < k) :
    slowWordDegree d e.val k = d e + slowWordDegree d (e.val + 1) k := by
  unfold slowWordDegree
  have hsplit : ∀ r : Fin L,
      (if e.val ≤ r.val ∧ r.val < k then d r else 0) =
        (if r = e then d e else 0) +
          (if e.val + 1 ≤ r.val ∧ r.val < k then d r else 0) := by
    intro r
    by_cases hre : r = e
    · subst hre
      have hnot : ¬ (r.val + 1 ≤ r.val) := by omega
      simp [hek, hnot]
    · have hval_ne : r.val ≠ e.val := fun h => hre (Fin.ext h)
      by_cases hlt : r.val < k
      · by_cases hle : e.val ≤ r.val
        · have hle1 : e.val + 1 ≤ r.val := by omega
          simp [hle, hlt, hre, hle1]
        · have hle1 : ¬ (e.val + 1 ≤ r.val) := by omega
          simp [hle, hlt, hre, hle1]
      · simp [hlt, hre]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e]
  simp

/-- Sum of ceiling absolute word degrees plus `1` per letter. -/
def wordAbsDegreeBound {S : AdditiveBSpec} {n L : ℕ} (w_word : Fin L → DriftLetter S n) : ℕ :=
  ∑ r_idx : Fin L, (⌈|((wordDegrees w_word r_idx : ℚ) : ℝ)|⌉₊ + 1)

/-- Base radial power shift `2 * D_abs + L + 4` forcing all subword decay exponents `≤ -4`. -/
def wordBaseShift {S : AdditiveBSpec} {n L : ℕ} (w_word : Fin L → DriftLetter S n) : ℕ :=
  2 * wordAbsDegreeBound w_word + L + 4

/-- Fixed base truncation order `N_0 + L + 2` for uniform `InnerValid` boundedness. -/
def wordBaseOrder {S : AdditiveBSpec} {n L : ℕ} (w_word : Fin L → DriftLetter S n) : ℕ :=
  wordBaseShift w_word + L + 2

/-- Subword radial decay exponent `deg(a, m) - N_0`. -/
def wordDecayExp {S : AdditiveBSpec} {n L : ℕ} (w_word : Fin L → DriftLetter S n)
    (a m : Fin (L + 1)) : ℝ :=
  ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) - (wordBaseShift w_word : ℝ)

private lemma wordDecayExp_facts {S : AdditiveBSpec} {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (a m : Fin (L + 1)) :
    |((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ)| ≤
      (wordAbsDegreeBound w_word : ℝ) ∧
    wordDecayExp w_word a m ≤ -4 ∧
    (∀ (e : Fin L) (a' : Fin (L + 1)), a.val = e.val → a'.val = e.val + 1 → e.val < m.val →
      ((letterFastPower S (w_word e) : ℚ) : ℝ) +
        ((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) =
        ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) - 1 ∧
      ((letterFastPower S (w_word e) : ℚ) : ℝ) + wordDecayExp w_word a' m =
        wordDecayExp w_word a m - 1) := by
  have habs : |((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ)| ≤
      (wordAbsDegreeBound w_word : ℝ) := by
    unfold slowWordDegree wordAbsDegreeBound
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r_idx _ => ?_)
    split_ifs
    · have h1 := Nat.le_ceil |((wordDegrees w_word r_idx : ℚ) : ℝ)|
      linarith only [h1]
    · rw [Rat.cast_zero, abs_zero]
      positivity
  have hle4 : wordDecayExp w_word a m ≤ -4 := by
    unfold wordDecayExp wordBaseShift
    have h1 := (abs_le.mp habs).2
    have hD : (0 : ℝ) ≤ (wordAbsDegreeBound w_word : ℝ) := Nat.cast_nonneg _
    have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith only [h1, hD, hL]
  refine ⟨habs, hle4, fun e a' ha ha' hem => ?_⟩
  have hstep := slowWordDegree_cons_step_inner (wordDegrees w_word) e hem
  have hdeg_e : ((wordDegrees w_word e : ℚ) : ℝ) =
      ((letterFastPower S (w_word e) : ℚ) : ℝ) + 1 := by
    unfold wordDegrees letterDegree; push_cast; ring
  have h1 : ((letterFastPower S (w_word e) : ℚ) : ℝ) +
      ((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) =
      ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) - 1 := by
    rw [ha, ha', hstep]; push_cast; linarith only [hdeg_e]
  refine ⟨h1, ?_⟩
  unfold wordDecayExp
  linarith only [h1]

/-- Uniform scalar constants `(C_lb, c_all, K_tot, F_max)` over all letters of `w_word`. -/
theorem exists_wordLateralBounds
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    (upper : Bool) {n L : ℕ} (w_word : Fin L → DriftLetter S n) :
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    ∃ C_lb c_all K_tot F_max : ℝ,
      1 ≤ C_lb ∧ 0 < c_all ∧ 1 ≤ K_tot ∧ 1 ≤ F_max ∧
      A.formal.constant L (wordEntries w_word) ≤ K_tot ∧
      B.constant ≤ K_tot ∧
      (∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg z : ℂ) (z_slow : AdditiveBSlowArguments S),
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
          C_lb) ∧
      (∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg z : ℂ) (z_slow : AdditiveBSlowArguments S) (J : ℕ),
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J → (J : ℝ) ≤ c_all * ‖z‖ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
          additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
          F_max * K_tot ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹) := by
  classical
  intro B
  have hlb_ex : ∀ e : Fin L, ∃ C_e : ℝ, 0 < C_e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤ C_e := by
    intro e
    obtain ⟨_, M_lb, _, _, _, _, hbd⟩ :=
      A.formal.lateral_bound false (.left (letterLeft (w_word e))) (letterL (w_word e)).val 0
    refine ⟨max 1 (M_lb (letterRight (w_word e))), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro q₀ R₀ qArg z z_slow hq₀ hR₀ hwork
    have hrhs : M_lb (letterRight (w_word e)) *
        ‖z‖ ^ (((radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] : ℚ) : ℝ)) =
        M_lb (letterRight (w_word e)) := by
      have hrw : radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] = 0 := rfl
      rw [hrw, Rat.cast_zero, Real.rpow_zero, mul_one]
    exact ((hbd upper q₀ R₀ qArg z z_slow [] (letterRight (w_word e)) hq₀ hR₀ le_rfl
      hwork).trans_eq hrhs).trans (le_max_right 1 _)
  have hlr_ex : ∀ e : Fin L, ∃ K_e c_e F_e : ℝ, 1 ≤ K_e ∧ 0 < c_e ∧ 0 < F_e ∧
      ∀ q₀ R₀ : ℝ, ∀ qArg z : ℂ, ∀ z_slow : AdditiveBSlowArguments S, ∀ J : ℕ,
        T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J → (J : ℝ) ≤ c_e * ‖z‖ →
        additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
          upper q₀ R₀ qArg z z_slow →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow) -
          additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
            upper q₀ R₀ (additiveBSlowPoint S qArg z z_slow)‖ ≤
          F_e * K_e ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹ := by
    intro e
    obtain ⟨K_lr, c_lr, M_lr, hK_lr, hc_lr, hM_nn, hM_sum, hM_tsum, hrem⟩ :=
      A.formal.lateral_remainder false (.left (letterLeft (w_word e))) (letterL (w_word e)).val 0
    let ν := letterRight (w_word e)
    let fpow := A.formal.fastRadius ^ additiveFastDegree ν
    have hfpow : 0 < fpow := pow_pos A.formal.fastRadius_positive _
    let K_e := max 1 K_lr
    refine ⟨K_e, c_lr, fpow⁻¹ * K_e, le_max_left 1 K_lr, hc_lr, by positivity, ?_⟩
    intro q₀ R₀ qArg z z_slow J hq₀ hR₀ hJ1 hJz hwork
    have hrhs : M_lr J ν *
        Real.rpow ‖z‖ ((radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] : ℝ) - (J : ℝ)) =
        M_lr J ν * (‖z‖ ^ J)⁻¹ := by
      have hrw : radialJetWeight (p := 1 + S.ordinaryDimension) S.slow [] = 0 := rfl
      rw [hrw, Rat.cast_zero, zero_sub]
      change M_lr J ν * ‖z‖ ^ (-(J : ℝ)) = M_lr J ν * (‖z‖ ^ J)⁻¹
      rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
    have h1 := (hrem upper q₀ R₀ qArg z z_slow [] J ν hq₀ hR₀ le_rfl hJ1 hJz hwork).trans_eq hrhs
    have hsingle : M_lr J ν * fpow ≤ K_lr ^ (J + 1) * (J.factorial : ℝ) :=
      ((hM_sum J).le_tsum ν fun μ _ =>
        mul_nonneg (hM_nn J μ) (pow_nonneg A.formal.fastRadius_positive.le _)).trans (hM_tsum J)
    have hK_le : K_lr ^ (J + 1) ≤ K_e ^ (J + 1) :=
      pow_le_pow_left₀ hK_lr.le (le_max_right 1 K_lr) (J + 1)
    have hmul := mul_le_mul_of_nonneg_left
      (hsingle.trans (mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)))
      (inv_nonneg.mpr hfpow.le)
    have hlhs : fpow⁻¹ * (M_lr J ν * fpow) = M_lr J ν := by
      rw [mul_comm (M_lr J ν) fpow, ← mul_assoc, inv_mul_cancel₀ hfpow.ne', one_mul]
    rw [hlhs] at hmul
    calc _ ≤ M_lr J ν * (‖z‖ ^ J)⁻¹ := h1
      _ ≤ (fpow⁻¹ * (K_e ^ (J + 1) * (J.factorial : ℝ))) * (‖z‖ ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (fpow⁻¹ * K_e) * K_e ^ J * (J.factorial : ℝ) * (‖z‖ ^ J)⁻¹ := by
          rw [pow_succ']; ring
  let C_e : Fin L → ℝ := fun e => Classical.choose (hlb_ex e)
  let K_e : Fin L → ℝ := fun e => Classical.choose (hlr_ex e)
  let c_e : Fin L → ℝ := fun e => Classical.choose (Classical.choose_spec (hlr_ex e))
  let F_e : Fin L → ℝ := fun e =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hlr_ex e)))
  have hC_sp := fun e => Classical.choose_spec (hlb_ex e)
  have hF_sp := fun e =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlr_ex e)))
  let C_lb : ℝ := 1 + ∑ e : Fin L, C_e e
  let c_all : ℝ := (1 + ∑ e : Fin L, (c_e e)⁻¹)⁻¹
  let K_tot : ℝ := max 1 (max (A.formal.constant L (wordEntries w_word)) B.constant) +
    ∑ e : Fin L, K_e e
  let F_max : ℝ := 1 + ∑ e : Fin L, F_e e
  have hC1 : 1 ≤ C_lb := by
    have hs : 0 ≤ ∑ e : Fin L, C_e e := Finset.sum_nonneg fun e _ => (hC_sp e).1.le
    linarith only [hs]
  have hc_pos : 0 < c_all := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun e _ => inv_nonneg.mpr (hF_sp e).2.1.le))
  have hK1 : 1 ≤ K_tot := by
    have hs : 0 ≤ ∑ e : Fin L, K_e e := Finset.sum_nonneg fun e _ => zero_le_one.trans (hF_sp e).1
    have hm := le_max_left 1 (max (A.formal.constant L (wordEntries w_word)) B.constant)
    linarith only [hs, hm]
  have hF1 : 1 ≤ F_max := by
    have hs : 0 ≤ ∑ e : Fin L, F_e e := Finset.sum_nonneg fun e _ => (hF_sp e).2.2.1.le
    linarith only [hs]
  let cA := A.formal.constant L (wordEntries w_word)
  have hKA : cA ≤ K_tot := by
    have hs : 0 ≤ ∑ e : Fin L, K_e e := Finset.sum_nonneg fun e _ => zero_le_one.trans (hF_sp e).1
    have hm : cA ≤ max 1 (max cA B.constant) :=
      (le_max_left cA B.constant).trans (le_max_right 1 (max cA B.constant))
    dsimp [K_tot, cA] at hm ⊢
    linarith only [hs, hm]
  have hKB : B.constant ≤ K_tot := by
    have hs : 0 ≤ ∑ e : Fin L, K_e e := Finset.sum_nonneg fun e _ => zero_le_one.trans (hF_sp e).1
    have hm : B.constant ≤ max 1 (max cA B.constant) :=
      (le_max_right cA B.constant).trans (le_max_right 1 (max cA B.constant))
    dsimp [K_tot, cA] at hm ⊢
    linarith only [hs, hm]
  refine ⟨C_lb, c_all, K_tot, F_max, hC1, hc_pos, hK1, hF1, hKA, hKB, ?_, ?_⟩
  · intro e q₀ R₀ qArg z z_slow hq₀ hR₀ hwork
    have hs := Finset.single_le_sum (f := C_e) (fun e' _ => (hC_sp e').1.le) (Finset.mem_univ e)
    exact ((hC_sp e).2 q₀ R₀ qArg z z_slow hq₀ hR₀ hwork).trans (by dsimp [C_lb]; linarith only [hs])
  · intro e q₀ R₀ qArg z z_slow J hq₀ hR₀ hJ1 hJz hwork
    have hc_le : c_all ≤ c_e e := by
      have hden_pos : 0 < 1 + ∑ e' : Fin L, (c_e e')⁻¹ :=
        add_pos_of_pos_of_nonneg one_pos
          (Finset.sum_nonneg fun e' _ => inv_nonneg.mpr (hF_sp e').2.1.le)
      have hs := Finset.single_le_sum (f := fun e' : Fin L => (c_e e')⁻¹)
        (fun e' _ => inv_nonneg.mpr (hF_sp e').2.1.le) (Finset.mem_univ e)
      exact (inv_le_comm₀ hden_pos (hF_sp e).2.1).mpr (by linarith only [hs])
    have hJz' : (J : ℝ) ≤ c_e e * ‖z‖ :=
      hJz.trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg z))
    have h1 := (hF_sp e).2.2.2 q₀ R₀ qArg z z_slow J hq₀ hR₀ hJ1 hJz' hwork
    have hF_le : F_e e ≤ F_max := by
      have hs := Finset.single_le_sum (f := F_e) (fun e' _ => (hF_sp e').2.2.1.le) (Finset.mem_univ e)
      dsimp [F_max]; linarith only [hs]
    have hK_le : K_e e ^ J ≤ K_tot ^ J := by
      have hs := Finset.single_le_sum (f := K_e)
        (fun e' _ => zero_le_one.trans (hF_sp e').1) (Finset.mem_univ e)
      have hm := le_max_left 1 (max (A.formal.constant L (wordEntries w_word)) B.constant)
      exact pow_le_pow_left₀ (zero_le_one.trans (hF_sp e).1) (by dsimp [K_tot]; linarith only [hs, hm]) J
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hF_le hK_le (pow_nonneg (zero_le_one.trans (hF_sp e).1) J) (zero_le_one.trans hF1))
      (Nat.cast_nonneg _)) (by positivity))

/-- Unified geometry, logarithm, formal-argument, and working-point facts at any point `ζ` on the
radial segment `[min R ‖q‖, max R ‖q‖]` or the arc chord `[‖q‖, q]`. -/
theorem innerContour_point_facts
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool)
    {R : ℝ} {q z ζ : ℂ} {w : ComplexSpace a} {u : ℂ}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 2 * R)
    (hcap_R0 : ‖z‖ ^ additiveBDenominator S * residualOuterModulus (additiveBChargeTheta0 Pc) R ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    (hζ : (∃ s : ℝ, ‖q‖ < 2 * s ∧ s ≤ 2 * R ∧ ζ = (s : ℂ)) ∨
          (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) :
    let θ₀ := additiveBChargeTheta0 Pc
    let q₀ := residualInnerModulus T θ₀ q R
    let R₀ := residualOuterModulus θ₀ R
    let y := additiveBComplexBounded C w
    (0 < R ∧ 3 < ‖q‖ ∧ T.geometry.threshold < q₀ ∧ 4 * q₀ < R₀) ∧
    (3 / 2 ≤ ‖ζ‖ ∧ ‖q‖ / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * R ∧ ‖ζ‖ ≤ R₀) ∧
    ζ ∈ passagePrincipalPolygon T.geometry upper q₀ R₀ ∧
    Metric.ball ζ (T.geometry.padding / 2 * ‖ζ‖) ⊆
      additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
        T.geometry.tilt q₀ R₀ upper ∧
    T.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ ∧
    additiveBFormalArguments T.geometry S upper q₀ R₀
      ((q / 2, ζ, residualInnerAmplitudes S q z y), u) =
      innerFormalArgsAt S q z y u ζ ∧
    additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
      upper q₀ R₀ (q / 2) ζ (residualInnerSlowArguments S q z y u) ∧
    (‖fun i : Fin (S.slow.count + 1) =>
        innerFormalArgsAt S q z y u ζ (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
        P.profileRadius ∧
      ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        innerFormalArgsAt S q z y u ζ (Fin.natAdd (S.slow.count + 1) i)) -
          additiveBSlowCenter S‖ < P.ordinaryRadius) ∧
    1 + ‖Complex.log ζ - Complex.log q‖ ≤ 7 * ‖ζ‖ := by
  intro θ₀ q₀ R₀ y
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hR_pos : 0 < R := by linarith only [hq3, hqR]
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq hqR
  rcases hadm with ⟨hq_th, hq4_lt, hq0_lt, h4qR⟩
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq_th
  have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, h4qR]
  have hR0_2R : 2 * R ≤ R₀ := le_max_left (2 * R) (4 * θ₀)
  have hgeom : ‖q‖ / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * R ∧
      ζ ∈ passagePrincipalPolygon T.geometry upper q₀ R₀ ∧
      Metric.ball ζ (T.geometry.padding / 2 * ‖ζ‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q₀ R₀ upper ∧
      1 + ‖Complex.log ζ - Complex.log q‖ ≤ 7 * ‖ζ‖ := by
    rcases hζ with ⟨s, hqs, hs_2R, rfl⟩ | ⟨t, ht, rfl⟩
    · have hs_pos : 0 < s := by linarith only [hq_pos, hqs]
      have hs_norm : ‖(s : ℂ)‖ = s := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hq0_2s : q₀ ≤ 2 * s := by linarith only [hq0_lt, hqs]
      have hs_2R0 : s ≤ 2 * R₀ := by linarith only [hs_2R, hR0_2R, hR0_pos]
      obtain ⟨hmem, hball⟩ := inner_radial_ball_polygon T.geometry upper hq_th h4qR hs_pos
        hq0_2s hs_2R0
      have hlog5 := inner_one_add_norm_log_sub_le hs_pos hq3.le hqs
      rw [hs_norm]
      exact ⟨by linarith only [hqs], hs_2R, hmem, by rwa [hs_norm] at hball,
        by linarith only [hlog5, hs_pos]⟩
    · obtain ⟨_, hz_lo, hz_hi, hmem, hball⟩ :=
        inner_arc_segment_geometry T.geometry upper hθ3 hα_tilt hq hq_th hq4_lt.le hq0_lt.le h4qR t ht
      let z := (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ))
      have hz_pos : 0 < ‖z‖ := by linarith only [hz_lo, hq3]
      have hre_diff : (Complex.log z - Complex.log q).re = Real.log ‖z‖ - Real.log ‖q‖ := by
        simp [Complex.log_re]
      have hl1 : Real.log ‖z‖ - Real.log ‖q‖ ≤ 1 := by
        have h := Real.log_le_log hz_pos hz_hi
        linarith only [h]
      have hl2 : Real.log ‖q‖ - Real.log ‖z‖ ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hq_pos hz_pos)
        rw [Real.log_div hq_pos.ne' hz_pos.ne'] at h
        have hdiv : ‖q‖ / ‖z‖ ≤ 2 := (div_le_iff₀ hz_pos).mpr (by linarith only [hz_lo])
        linarith only [h, hdiv]
      have habs_re : |(Complex.log z - Complex.log q).re| ≤ 1 := by
        rw [hre_diff]; exact abs_le.mpr ⟨by linarith only [hl2], hl1⟩
      have habs_im : |(Complex.log z - Complex.log q).im| ≤ 8 := by
        have him : (Complex.log z - Complex.log q).im = z.arg - q.arg := by simp [Complex.log_im]
        rw [him]
        have h1 := (Complex.abs_arg_le_pi z).trans Real.pi_le_four
        have h2 := (Complex.abs_arg_le_pi q).trans Real.pi_le_four
        have htri := abs_sub z.arg q.arg
        linarith only [h1, h2, htri]
      have hnorm_log : ‖Complex.log z - Complex.log q‖ ≤ 9 := by
        have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z - Complex.log q)
        linarith only [h, habs_re, habs_im]
      exact ⟨hz_lo, hz_hi.trans hqR.le, hmem, hball,
        by linarith only [hnorm_log, hz_lo, hq3]⟩
  rcases hgeom with ⟨hz_lo, hz_2R, hmem, hball, hlog7⟩
  have hz_R0 : ‖ζ‖ ≤ R₀ := hz_2R.trans hR0_2R
  have hz_32 : 3 / 2 ≤ ‖ζ‖ := by linarith only [hz_lo, hq3]
  have hlogζ := passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th h4qR hmem
  have hadm' : ResidualInnerAdmissible T q q₀ R₀ := ⟨hq_th, hq4_lt, hq0_lt, h4qR⟩
  obtain ⟨hq2_in, hq2_poly⟩ := innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq hadm'
  have hf_eq := innerFormalArgsAt_eq_formal T upper hq_th h4qR (z := z) hq_ne y u hq2_poly hmem
  obtain ⟨hprof_A, hord_A, hbox_T, hu_st⟩ :=
    residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0_pos hcap_R0 hw hu
  have hdom : additiveBSlowPoint S (q / 2) ζ (residualInnerSlowArguments S q z y u) ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper q₀ R₀ := by
    rw [additiveBSlowPoint_residualInnerSlowArguments]
    exact ⟨hq2_in, Or.inl (Or.inl hmem.1), hbox_T, hu_st⟩
  have hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
      upper q₀ R₀ (q / 2) ζ (residualInnerSlowArguments S q z y u) :=
    ⟨hdom, ⟨hprof_A, hord_A⟩, hball⟩
  have hcap_ζ : ‖z‖ ^ additiveBDenominator S * ‖ζ‖ ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖ :=
    (mul_le_mul_of_nonneg_left hz_R0 (pow_nonneg (norm_nonneg z) _)).trans hcap_R0
  have hf_box := innerFormalArgsAt_box_bounds P hc' hcc C hq_pos hz_lo hcap_ζ hw hu
  exact ⟨⟨hR_pos, hq3, hq_th, h4qR⟩, ⟨hz_32, hz_lo, hz_2R, hz_R0⟩, hmem, hball, hlogζ,
    hf_eq, hwork, hf_box, hlog7⟩

/-- Analyticity of `innerLetterKernel` on `passagePrincipalPolygon` at any admissible `(q₀, R₀)`. -/
theorem innerLetterKernel_analytic_on_polygon
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (upper : Bool) {θ₀ α₀ q₀ R₀ : ℝ} (hθ3 : 3 ≤ θ₀) (hα_tilt : α₀ ≤ T.geometry.tilt / 64)
    {q z : ℂ} {w : ComplexSpace a} {u : ℂ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper)
    (hadm : ResidualInnerAdmissible T q q₀ R₀)
    (hcap_R0 : ‖z‖ ^ additiveBDenominator S * R₀ ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    {n : ℕ} (e : DriftLetter S n) :
    AnalyticOnNhd ℂ (innerLetterKernel T upper q₀ R₀ q z (additiveBComplexBounded C w) u e)
      (passagePrincipalPolygon T.geometry upper q₀ R₀) := by
  let y := additiveBComplexBounded C w
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  have hq_pos : 0 < ‖q‖ := lt_trans hq0_pos hadm.2.2.1
  have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, hadm.2.2.2]
  obtain ⟨hU_open, _, _, _, hU_slit⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
  obtain ⟨_, _, hbox_T, hu_st⟩ :=
    residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0_pos hcap_R0 hw hu
  let Ω : Set (ℂ × ℂ) := passagePrincipalPolygon T.geometry upper q₀ R₀ ×ˢ
    Metric.ball (S.stateCenter : ℂ) T.stateRadius
  have hΩ_open : IsOpen Ω := hU_open.prod Metric.isOpen_ball
  have hmap : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ =>
      ((q / 2, pv.1, residualInnerAmplitudes S q z y), pv.2)) Ω :=
    fun _ _ => (analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd
  have hdr : AnalyticOnNhd ℂ (fun pv : ℂ × ℂ =>
      T.driftCoefficient upper q₀ R₀ (letterIndex e)
        ((q / 2, pv.1, residualInnerAmplitudes S q z y), pv.2)) Ω := by
    intro pv hpv
    have hv' : ‖pv.2 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hpv.2
    have hdom : ((q / 2, pv.1, residualInnerAmplitudes S q z y), pv.2) ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q₀ R₀ :=
      ⟨(innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq hadm).1,
        Or.inl (Or.inl hpv.1.1), hbox_T, hv'⟩
    exact (T.drift_analytic upper q₀ R₀ (letterIndex e) hadm.1 hadm.2.2.2 _ hdom).comp
      (f := fun pv : ℂ × ℂ => ((q / 2, pv.1, residualInnerAmplitudes S q z y), pv.2))
      (hmap pv hpv)
  have hen := analyticOnNhd_iteratedDeriv_snd hΩ_open (letterL e).val hdr
  intro ζ hζ
  have hu_mem : u ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hu_st
  have h1 := (hen (ζ, u) ⟨hζ, hu_mem⟩).comp (f := fun z' : ℂ => (z', u))
    (analyticAt_id.prod analyticAt_const)
  have h2 : AnalyticAt ℂ
      (fun z' : ℂ => Complex.exp (((letterFastPower S e : ℚ) : ℂ) * Complex.log z')) ζ :=
    (analyticAt_const.mul (analyticAt_id.clog (hU_slit hζ))).cexp
  exact h1.mul h2

/-- Anchor tail discrepancy at `ζ = (R : ℂ)` between `innerAnchorMatrix` (order `max 1 ⌊ε * R⌋₊`)
and `B.truncation` at order `J`, with radial power `R ^ (wordDecayExp w_word a m)`. -/
theorem innerAnchor_truncation_diff_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (a m : Fin (L + 1)) (ham : a ≤ m)
    {K_tot p_cut δ_step ε R : ℝ} {q z : ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ} {J : ℕ}
    (hK1 : 1 ≤ K_tot)
    (hKB : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ K_tot)
    (hp_pos : 0 < p_cut) (hpK : p_cut * K_tot ≤ 1 / 8)
    (hR1 : 1 ≤ R) (hlog7 : 1 + ‖Complex.log (R : ℂ) - Complex.log q‖ ≤ 7 * R)
    (hprof : ‖fun i : Fin (S.slow.count + 1) =>
      innerFormalArgsAt S q z y u (R : ℂ) (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
      P.profileRadius)
    (hord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      innerFormalArgsAt S q z y u (R : ℂ) (Fin.natAdd (S.slow.count + 1) i)) -
        additiveBSlowCenter S‖ < P.ordinaryRadius)
    (hJ0_min : wordBaseOrder w_word ≤ min (max 1 ⌊ε * R⌋₊) J)
    (hmax_R : ((max (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ) ≤ p_cut * R)
    (hδ : (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J) ≤ δ_step) :
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let N_1 := wordBaseShift w_word + L + 1
    let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
    ‖innerAnchorMatrix P w_word R q z y u ε a m -
      B.truncation a.val m.val J (innerFormalArgsAt S q z y u (R : ℂ))
        (Complex.log (R : ℂ)) (Complex.log q)‖ ≤
      M_anc * δ_step * R ^ (wordDecayExp w_word a m) := by
  intro B N_1 M_anc
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_norm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hδ_nn : 0 ≤ δ_step := le_trans (by positivity) hδ
  have hM_nn : 0 ≤ M_anc := by dsimp [M_anc]; positivity
  by_cases ha_eq : a = m
  · subst ha_eq
    have h1 : innerAnchorMatrix P w_word R q z y u ε a a = 1 :=
      (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1 a
    have hJ1 : 1 ≤ J := by
      have h0 : 1 ≤ wordBaseOrder w_word := by unfold wordBaseOrder; omega
      exact h0.trans (hJ0_min.trans (min_le_right _ _))
    have h2 : B.truncation a.val a.val J (innerFormalArgsAt S q z y u (R : ℂ))
        (Complex.log (R : ℂ)) (Complex.log q) = 1 :=
      truncation_diag_eq_one B (Nat.le_of_lt_succ a.isLt) hJ1 _ _ _
    rw [h1, h2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hM_nn hδ_nn) (Real.rpow_nonneg hR_pos.le _)
  · have ham_lt : a < m := lt_of_le_of_ne ham ha_eq
    have hnot_lt : ¬ (m < a) := not_lt.mpr ham
    let J_anc := max 1 ⌊ε * R⌋₊
    let X_R := innerFormalArgsAt S q z y u (R : ℂ)
    have hprof_B : ‖fun i : Fin (S.slow.count + 1) =>
        X_R (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < B.profileRadius :=
      hprof.trans_le ((by linarith [P.profileRadius_positive] :
        P.profileRadius ≤ 8 * P.profileRadius).trans
        (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
    have hord_B : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        X_R (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < B.parameterRadius :=
      hord.trans_le ((by linarith [P.ordinaryRadius_positive] :
        P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
        (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
    have hanc_eq : innerAnchorMatrix P w_word R q z y u ε a m =
        B.truncation a.val m.val J_anc X_R (Complex.log (R : ℂ)) (Complex.log q) := by
      dsimp only [innerAnchorMatrix, B, J_anc, X_R]
      simp [ha_eq, hnot_lt]
    rw [hanc_eq]
    unfold FormalSlowPrimitives.truncation
    rw [← mul_sub, norm_mul]
    have hexp_deg : ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) *
        Complex.log (R : ℂ))‖ =
        R ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) := by
      have h := norm_exp_rat_mul_log_eq_rpow (slowWordDegree (wordDegrees w_word) a.val m.val)
        (by rw [hR_norm]; exact hR_pos)
      rwa [hR_norm] at h
    let J_min := min J_anc J
    let J_max := max J_anc J
    let f_term : ℕ → ℂ := fun j =>
      Complex.exp (-Complex.log (R : ℂ)) ^ j *
        (B.polynomial a.val m.val j X_R).eval (Complex.log (R : ℂ) - Complex.log q)
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hterm_bd : ∀ j ∈ Finset.Ico J_min J_max,
        ‖f_term j‖ ≤ K_tot * (7 : ℝ) ^ L *
          (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1) *
          R ^ ((L : ℝ) - (N_1 : ℝ)) * δ_step := by
      intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj_ge, hj_lt⟩
      have hexp_n : ‖Complex.exp (-Complex.log (R : ℂ)) ^ j‖ = (R ^ j)⁻¹ := by
        rw [norm_pow, Complex.exp_neg, Complex.exp_log hR_ne, norm_inv, hR_norm, inv_pow]
      have hdeg := B.log_degree a.val m.val j X_R ham_lt.le (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
      have hev := eval_norm_le_sum_coeff_mul_pow (B.polynomial a.val m.val j X_R)
        (m.val - a.val) hdeg (Complex.log (R : ℂ) - Complex.log q)
      have hgev := B.gevrey a.val m.val j X_R ham_lt.le (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
      have hpl : (1 + ‖Complex.log (R : ℂ) - Complex.log q‖) ^ (m.val - a.val) ≤
          (7 : ℝ) ^ L * R ^ (L : ℝ) := by
        calc (1 + ‖Complex.log (R : ℂ) - Complex.log q‖) ^ (m.val - a.val)
            ≤ (7 * R) ^ (m.val - a.val) := pow_le_pow_left₀ (by positivity) hlog7 _
          _ ≤ (7 * R) ^ L := pow_le_pow_right₀ (by linarith only [hR1]) (by omega)
          _ = (7 : ℝ) ^ L * R ^ L := mul_pow 7 R L
          _ = (7 : ℝ) ^ L * R ^ (L : ℝ) := by rw [Real.rpow_natCast]
      have hKB_j : B.constant ^ (j + 1) ≤ K_tot * K_tot ^ j := by
        rw [pow_succ']
        exact mul_le_mul hKB (pow_le_pow_left₀ B.constant_positive.le hKB j)
          (pow_nonneg B.constant_positive.le j) (zero_le_one.trans hK1)
      have hj_p : (j : ℝ) ≤ p_cut * R :=
        (by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (J_max : ℝ)).trans hmax_R
      have hN1_j : N_1 ≤ j := (by unfold wordBaseOrder; dsimp [N_1]; omega : N_1 ≤ wordBaseOrder w_word).trans
        (hJ0_min.trans hj_ge)
      have hsplit := gevrey_split_J0_le hR_pos hK1 hp_pos hpK hj_p hN1_j
      have h8_δ : (1 / 8 : ℝ) ^ j ≤ δ_step :=
        ((pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) j).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_ge)).trans hδ
      dsimp only [f_term]
      rw [norm_mul, hexp_n]
      calc (R ^ j)⁻¹ * ‖(B.polynomial a.val m.val j X_R).eval (Complex.log (R : ℂ) - Complex.log q)‖
          ≤ (R ^ j)⁻¹ * ((K_tot * K_tot ^ j * (j.factorial : ℝ)) *
              ((7 : ℝ) ^ L * R ^ (L : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (hev.trans (mul_le_mul
              (hgev.trans (mul_le_mul_of_nonneg_right hKB_j (Nat.cast_nonneg _))) hpl
              (by positivity) (by positivity))) (by positivity)
        _ = K_tot * (7 : ℝ) ^ L * R ^ (L : ℝ) *
              (K_tot ^ j * (j.factorial : ℝ) * (R ^ j)⁻¹) := by ring
        _ ≤ K_tot * (7 : ℝ) ^ L * R ^ (L : ℝ) *
              ((K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1) *
                R ^ (-(N_1 : ℝ)) * δ_step) :=
            mul_le_mul_of_nonneg_left
              (hsplit.trans (mul_le_mul_of_nonneg_left h8_δ (by positivity))) (by positivity)
        _ = K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1) *
              (R ^ (L : ℝ) * R ^ (-(N_1 : ℝ))) * δ_step := by ring
        _ = K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1) *
              R ^ ((L : ℝ) - (N_1 : ℝ)) * δ_step := by
            rw [← Real.rpow_add hR_pos, sub_eq_add_neg]
    have hp_le1 : p_cut ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
      linarith only [hm, hpK]
    have hcard_R : ((Finset.Ico J_min J_max).card : ℝ) ≤ R ^ (1 : ℝ) := by
      rw [Nat.card_Ico, Real.rpow_one]
      have h1 : ((J_max - J_min : ℕ) : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast Nat.sub_le J_max J_min
      have h2 : p_cut * R ≤ 1 * R := mul_le_mul_of_nonneg_right hp_le1 hR_pos.le
      linarith only [h1, hmax_R, h2]
    have hico := (norm_sum_range_sub_le_Ico f_term J_anc J).trans
      (Finset.sum_le_card_nsmul (Finset.Ico J_min J_max) _ _ hterm_bd)
    rw [nsmul_eq_mul] at hico
    have hsum_bd := hico.trans (mul_le_mul_of_nonneg_right hcard_R (by positivity))
    change ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) *
        Complex.log (R : ℂ))‖ * ‖(∑ j ∈ Finset.range J_anc, f_term j) -
        ∑ j ∈ Finset.range J, f_term j‖ ≤ _
    rw [hexp_deg]
    calc R ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) *
          ‖(∑ j ∈ Finset.range J_anc, f_term j) - ∑ j ∈ Finset.range J, f_term j‖
        ≤ R ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) *
          (R ^ (1 : ℝ) * (M_anc * R ^ ((L : ℝ) - (N_1 : ℝ)) * δ_step)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = M_anc * δ_step *
          (R ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) *
            (R ^ (1 : ℝ) * R ^ ((L : ℝ) - (N_1 : ℝ)))) := by ring
      _ = M_anc * δ_step * R ^ (wordDecayExp w_word a m) := by
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          congr 2
          unfold wordDecayExp
          dsimp [N_1]
          push_cast; ring

/-- Pointwise derivative bound for `Y(z) a m - T_J(a, m, z)` at any contour point `ζ` with exact
power exponent `‖ζ‖ ^ (wordDecayExp w_word a m - 1)`. -/
theorem inner_truncation_deriv_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    (upper : Bool) {n L : ℕ} (w_word : Fin L → DriftLetter S n)
    (a m : Fin (L + 1)) (ham_lt : a < m)
    {C_lb c_all K_tot F_max p_cut M_next δ_step q₀ R₀ : ℝ}
    {q z ζ : ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ} {J : ℕ}
    {Y : ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hC1 : 1 ≤ C_lb) (hK1 : 1 ≤ K_tot) (hF1 : 1 ≤ F_max)
    (hKA : A.formal.constant L (wordEntries w_word) ≤ K_tot)
    (hKB : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ K_tot)
    (hp_pos : 0 < p_cut) (hp_c : p_cut ≤ c_all) (hpK : 2 * p_cut * K_tot ≤ 1 / 8)
    (_hM_nn : 0 ≤ M_next) (hδ : (1 / 2 : ℝ) ^ J ≤ δ_step)
    (hq_th : T.geometry.threshold < q₀) (h4qR : 4 * q₀ < R₀)
    (hζ1 : 1 ≤ ‖ζ‖) (hlog7 : 1 + ‖Complex.log ζ - Complex.log q‖ ≤ 7 * ‖ζ‖)
    (hlogζ : T.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ)
    (hζ_dom : ζ ∈ T.geometry.domain upper q₀ R₀)
    (_hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
      upper q₀ R₀ (q / 2) ζ (residualInnerSlowArguments S q z y u))
    (hprof : ‖fun i : Fin (S.slow.count + 1) =>
      additiveBFormalArguments T.geometry S upper q₀ R₀
        ((q / 2, ζ, residualInnerAmplitudes S q z y), u)
        (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius)
    (hord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      additiveBFormalArguments T.geometry S upper q₀ R₀
        ((q / 2, ζ, residualInnerAmplitudes S q z y), u)
        (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < P.ordinaryRadius)
    (hlb : ∀ e : Fin L,
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀
        (additiveBSlowPoint S (q / 2) ζ (residualInnerSlowArguments S q z y u))‖ ≤ C_lb)
    (hlr : ∀ e : Fin L, 1 ≤ J → (J : ℝ) ≤ c_all * ‖ζ‖ →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀
          (additiveBSlowPoint S (q / 2) ζ (residualInnerSlowArguments S q z y u)) -
        additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
          upper q₀ R₀ (additiveBSlowPoint S (q / 2) ζ (residualInnerSlowArguments S q z y u))‖ ≤
        F_max * K_tot ^ J * (J.factorial : ℝ) * (‖ζ‖ ^ J)⁻¹)
    (hJ0 : wordBaseOrder w_word ≤ J) (hJζ : (J : ℝ) ≤ p_cut * ‖ζ‖)
    (hY_der : HasDerivAt (fun w' => Y w' a m)
      ((superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx)) ζ *
        Y ζ) a m) ζ)
    (hnext : ‖Y ζ ⟨a.val + 1, by omega⟩ m -
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation (a.val + 1) m.val J
        (additiveBFormalArguments T.geometry S upper q₀ R₀
          ((q / 2, ζ, residualInnerAmplitudes S q z y), u))
        (T.geometry.logarithm upper q₀ R₀ ζ) (Complex.log q)‖ ≤
      M_next * δ_step * ‖ζ‖ ^ (wordDecayExp w_word ⟨a.val + 1, by omega⟩ m)) :
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let N_L := wordBaseShift w_word + L
    let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
    let M_der := C_lb * M_next + F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) +
      K_tot ^ 2 * (7 : ℝ) ^ L * C_split
    ∃ d' : ℂ,
      HasDerivAt (fun w' => Y w' a m -
        B.truncation a.val m.val J
          (additiveBFormalArguments T.geometry S upper q₀ R₀
            ((q / 2, w', residualInnerAmplitudes S q z y), u))
          (T.geometry.logarithm upper q₀ R₀ w') (Complex.log q)) d' ζ ∧
      ‖d'‖ ≤ M_der * δ_step * ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
  intro B N_L C_split M_der
  have ham_val : a.val < m.val := ham_lt
  let e : Fin L := ⟨a.val, by omega⟩
  let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
  have he_val : e.val = a.val := rfl
  have ha'_val : a'.val = a.val + 1 := rfl
  have ha'_le_m : a'.val ≤ m.val := by omega
  have he1_le_m : e.val + 1 ≤ m.val := by omega
  have hδ_nn : 0 ≤ δ_step := le_trans (by positivity) hδ
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ1
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hJ1 : 1 ≤ J := (by unfold wordBaseOrder; omega : 1 ≤ wordBaseOrder w_word).trans hJ0
  have hprof_B := hprof.trans_le ((by linarith [P.profileRadius_positive] :
    P.profileRadius ≤ 8 * P.profileRadius).trans
    (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
  have hord_B := hord.trans_le ((by linarith [P.ordinaryRadius_positive] :
    P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
    (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
  have hT_der := wordTruncation_hasDerivAt P w_word upper hq_th h4qR (q / 2) ζ
    (residualInnerAmplitudes S q z y) u (Complex.log q) hζ_dom hprof_B hord_B e ham_lt
    (Nat.le_of_lt_succ m.isLt) J
  have hY_der' := hY_der.congr_deriv (superdiagMatrix_mul_apply_of_lt
    (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx)) ζ (Y ζ) ham_lt)
  refine ⟨_, hY_der'.sub hT_der, ?_⟩
  let X_ζ := additiveBFormalArguments T.geometry S upper q₀ R₀
    ((q / 2, ζ, residualInnerAmplitudes S q z y), u)
  let P_pow : ℂ := Complex.exp (((letterFastPower S (w_word e) : ℚ) : ℂ) * Complex.log ζ)
  let A_act : ℂ := T.entry (letterEntry (w_word e)) upper q₀ R₀
    ((q / 2, ζ, residualInnerAmplitudes S q z y), u)
  let A_part : ℂ := additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J
    upper q₀ R₀ ((q / 2, ζ, residualInnerAmplitudes S q z y), u)
  let T_next : ℂ := B.truncation a'.val m.val J X_ζ (T.geometry.logarithm upper q₀ R₀ ζ)
    (Complex.log q)
  let E_next : ℂ := Y ζ a' m - T_next
  let S_ab := (Finset.range J ×ˢ Finset.range J).filter (fun ab => J ≤ ab.1 + ab.2)
  let R_conv : ℂ := ζ⁻¹ *
    Complex.exp ((slowWordDegree (wordDegrees w_word) e.val m.val : ℂ) *
      T.geometry.logarithm upper q₀ R₀ ζ) *
    ∑ ab ∈ S_ab, Complex.exp (-T.geometry.logarithm upper q₀ R₀ ζ) ^ (ab.1 + ab.2) *
      additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 X_ζ *
      (B.polynomial (e.val + 1) m.val ab.2 X_ζ).eval
        (T.geometry.logarithm upper q₀ R₀ ζ - Complex.log q)
  have hPpow_eq : ζ⁻¹ * Complex.exp ((wordDegrees w_word e : ℂ) *
      T.geometry.logarithm upper q₀ R₀ ζ) = P_pow := by
    rw [hlogζ]; dsimp only [P_pow]; unfold wordDegrees letterDegree
    push_cast; rw [add_mul, one_mul, Complex.exp_add, Complex.exp_log hζ_ne]; field_simp
  have hdecomp : innerLetterKernel T upper q₀ R₀ q z y u (w_word e) ζ * Y ζ a' m -
      (ζ⁻¹ * Complex.exp ((wordDegrees w_word e : ℂ) * T.geometry.logarithm upper q₀ R₀ ζ) *
        A_part * T_next - R_conv) =
      (A_act * P_pow) * E_next + P_pow * (A_act - A_part) * T_next + R_conv := by
    dsimp only [E_next, T_next, A_act, A_part, P_pow, a']
    rw [hPpow_eq]; unfold innerLetterKernel; ring
  rw [hdecomp]
  obtain ⟨_, _, hstep_fn⟩ := wordDecayExp_facts w_word a m
  obtain ⟨hdeg_step, hexp_step⟩ := hstep_fn e a' rfl rfl ham_lt
  have hPpow_n : ‖P_pow‖ = ‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) :=
    norm_exp_rat_mul_log_eq_rpow _ hζ_pos
  have hAact_n : ‖A_act‖ ≤ C_lb := by
    have h := hlb e; rwa [additiveBSlowPoint_residualInnerSlowArguments] at h
  -- Term 1: homogeneous term
  have hterm1 : ‖(A_act * P_pow) * E_next‖ ≤
      (C_lb * M_next) * δ_step * ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
    rw [norm_mul, norm_mul, hPpow_n]
    calc ‖A_act‖ * ‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) * ‖E_next‖
        ≤ C_lb * ‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) *
            (M_next * δ_step * ‖ζ‖ ^ (wordDecayExp w_word a' m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAact_n (by positivity))
            hnext (norm_nonneg _) (by positivity)
      _ = (C_lb * M_next) * δ_step *
            (‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) *
              ‖ζ‖ ^ (wordDecayExp w_word a' m)) := by ring
      _ = (C_lb * M_next) * δ_step * ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
          rw [← Real.rpow_add hζ_pos, hexp_step]
  -- Term 2: lateral remainder * T_next
  have hNL_J : N_L ≤ J := (by unfold wordBaseOrder; dsimp [N_L]; omega : N_L ≤ wordBaseOrder w_word).trans hJ0
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
    linarith only [hpK, hm]
  have h8_δ : (1 / 8 : ℝ) ^ J ≤ δ_step :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) J).trans hδ
  have hArem_n : ‖A_act - A_part‖ ≤ F_max * C_split * δ_step * ‖ζ‖ ^ (-(N_L : ℝ)) := by
    have h1 := hlr e hJ1 (hJζ.trans (mul_le_mul_of_nonneg_right hp_c hζ_pos.le))
    rw [additiveBSlowPoint_residualInnerSlowArguments] at h1
    have hsp := gevrey_split_J0_le hζ_pos hK1 hp_pos hpK1 hJζ hNL_J
    calc ‖A_act - A_part‖ ≤ F_max * (K_tot ^ J * (J.factorial : ℝ) * (‖ζ‖ ^ J)⁻¹) :=
          h1.trans_eq (by ring)
      _ ≤ F_max * (C_split * ‖ζ‖ ^ (-(N_L : ℝ)) * δ_step) :=
          mul_le_mul_of_nonneg_left
            (hsp.trans (mul_le_mul_of_nonneg_left h8_δ (by positivity))) (zero_le_one.trans hF1)
      _ = F_max * C_split * δ_step * ‖ζ‖ ^ (-(N_L : ℝ)) := by ring
  have hTnext_n : ‖T_next‖ ≤ (2 * K_tot * (7 : ℝ) ^ L) *
      ‖ζ‖ ^ (((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) + (L : ℝ)) := by
    dsimp only [T_next]; rw [hlogζ]; unfold FormalSlowPrimitives.truncation; rw [norm_mul]
    have hexp_d := norm_exp_rat_mul_log_eq_rpow
      (slowWordDegree (wordDegrees w_word) a'.val m.val) hζ_pos
    have hsum_j : ‖∑ j ∈ Finset.range J, Complex.exp (-Complex.log ζ) ^ j *
        (B.polynomial a'.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
        2 * K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ j ∈ Finset.range J,
          ‖Complex.exp (-Complex.log ζ) ^ j *
            (B.polynomial a'.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
          K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) * (1 / 2 : ℝ) ^ j := by
        intro j hj
        have hj_lt : j < J := Finset.mem_range.mp hj
        have hexp_n : ‖Complex.exp (-Complex.log ζ) ^ j‖ = (‖ζ‖ ^ j)⁻¹ := by
          rw [norm_pow, Complex.exp_neg, Complex.exp_log hζ_ne, norm_inv, inv_pow]
        have hdeg := B.log_degree a'.val m.val j X_ζ ha'_le_m
          (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
        have hev := eval_norm_le_sum_coeff_mul_pow (B.polynomial a'.val m.val j X_ζ)
          (m.val - a'.val) hdeg (Complex.log ζ - Complex.log q)
        have hgev := B.gevrey a'.val m.val j X_ζ ha'_le_m
          (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
        have hpl : (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - a'.val) ≤
            (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by
          calc (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - a'.val)
              ≤ (7 * ‖ζ‖) ^ (m.val - a'.val) := pow_le_pow_left₀ (by positivity) hlog7 _
            _ ≤ (7 * ‖ζ‖) ^ L := pow_le_pow_right₀ (by linarith only [hζ1]) (by omega)
            _ = (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by rw [mul_pow, Real.rpow_natCast]
        have hKB_j : B.constant ^ (j + 1) ≤ K_tot * K_tot ^ j := by
          rw [pow_succ']
          exact mul_le_mul hKB (pow_le_pow_left₀ B.constant_positive.le hKB j)
            (pow_nonneg B.constant_positive.le j) (zero_le_one.trans hK1)
        have hj_fac : K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
          have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
          have h1 : K_tot * ((j : ℝ) / ‖ζ‖) ≤ 1 / 2 := by
            have hjz : (j : ℝ) / ‖ζ‖ ≤ p_cut := (div_le_iff₀ hζ_pos).mpr
              ((by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (J : ℝ)).trans hJζ)
            have hm := mul_le_mul_of_nonneg_left hjz (zero_le_one.trans hK1)
            linarith only [hm, hpK1]
          calc K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹
              ≤ K_tot ^ j * (j : ℝ) ^ j * (‖ζ‖ ^ j)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hK1) j))
                  (by positivity)
            _ = (K_tot * ((j : ℝ) / ‖ζ‖)) ^ j := by rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
            _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h1 j
        rw [norm_mul, hexp_n]
        calc (‖ζ‖ ^ j)⁻¹ * ‖(B.polynomial a'.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖
            ≤ (‖ζ‖ ^ j)⁻¹ * ((K_tot * K_tot ^ j * (j.factorial : ℝ)) *
                ((7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ))) :=
              mul_le_mul_of_nonneg_left (hev.trans (mul_le_mul
                (hgev.trans (mul_le_mul_of_nonneg_right hKB_j (Nat.cast_nonneg _))) hpl
                (by positivity) (by positivity))) (by positivity)
          _ = K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) *
                (K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹) := by ring
          _ ≤ K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) * (1 / 2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left hj_fac (by positivity)
      calc _ ≤ ∑ j ∈ Finset.range J,
              K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) * (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum hterm_j
        _ = K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (geom_sum_half_le_two_inner J) (by positivity)
        _ = 2 * K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by ring
    change ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℂ) *
        Complex.log ζ)‖ * _ ≤ _
    rw [hexp_d]
    calc ‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) * _
        ≤ ‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) *
            (2 * K_tot * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_j (by positivity)
      _ = (2 * K_tot * (7 : ℝ) ^ L) *
            (‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) *
              ‖ζ‖ ^ (L : ℝ)) := by ring
      _ = (2 * K_tot * (7 : ℝ) ^ L) *
            ‖ζ‖ ^ (((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) + (L : ℝ)) := by
          rw [← Real.rpow_add hζ_pos]
  have hterm2 : ‖P_pow * (A_act - A_part) * T_next‖ ≤
      (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L)) * δ_step *
        ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
    rw [norm_mul, norm_mul, hPpow_n]
    calc ‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) * ‖A_act - A_part‖ * ‖T_next‖
        ≤ ‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) *
            (F_max * C_split * δ_step * ‖ζ‖ ^ (-(N_L : ℝ))) *
            ((2 * K_tot * (7 : ℝ) ^ L) *
              ‖ζ‖ ^ (((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) + (L : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hArem_n (by positivity)) hTnext_n
            (norm_nonneg _) (by positivity)
      _ = (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L)) * δ_step *
            (‖ζ‖ ^ ((letterFastPower S (w_word e) : ℚ) : ℝ) *
              (‖ζ‖ ^ (-(N_L : ℝ)) *
                ‖ζ‖ ^ (((slowWordDegree (wordDegrees w_word) a'.val m.val : ℚ) : ℝ) + (L : ℝ)))) := by
          ring
      _ = (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L)) * δ_step *
            ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
          rw [← Real.rpow_add hζ_pos, ← Real.rpow_add hζ_pos]
          congr 2; unfold wordDecayExp; dsimp [N_L]; push_cast; linarith only [hdeg_step]
  -- Term 3: convolution remainder R_conv
  have hterm3 : ‖R_conv‖ ≤ (K_tot ^ 2 * (7 : ℝ) ^ L * C_split) * δ_step *
      ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
    dsimp only [R_conv]; rw [hlogζ, norm_mul, norm_mul, norm_inv]
    have hinv_rp : ‖ζ‖⁻¹ = ‖ζ‖ ^ (-1 : ℝ) := (Real.rpow_neg_one ‖ζ‖).symm
    obtain ⟨ho_f, _, hp_f, _, _, _, _⟩ := commonRadii_bounds P
    have hx_box : X_ζ ∈
        additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) :=
      ⟨hprof.trans (by linarith [hp_f, P.profileRadius_positive]),
       hord.trans (by linarith [ho_f, P.ordinaryRadius_positive])⟩
    have hab_bd : ∀ ab ∈ S_ab,
        ‖Complex.exp (-Complex.log ζ) ^ (ab.1 + ab.2) *
          additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 X_ζ *
          (B.polynomial (e.val + 1) m.val ab.2 X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
        K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) *
          (1 / 8 : ℝ) ^ J := by
      intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hprod_ab, hJ_ab⟩
      rcases Finset.mem_product.mp hprod_ab with ⟨ha_lt, hb_lt⟩
      have haJ : ab.1 < J := Finset.mem_range.mp ha_lt
      have hbJ : ab.2 < J := Finset.mem_range.mp hb_lt
      have hexp_n : ‖Complex.exp (-Complex.log ζ) ^ (ab.1 + ab.2)‖ = (‖ζ‖ ^ (ab.1 + ab.2))⁻¹ := by
        rw [norm_pow, Complex.exp_neg, Complex.exp_log hζ_ne, norm_inv, inv_pow]
      have hA_gev := A.formal.gevrey L (wordEntries w_word) e ab.1 X_ζ hx_box
      have hdeg := B.log_degree (e.val + 1) m.val ab.2 X_ζ he1_le_m
        (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
      have hev := eval_norm_le_sum_coeff_mul_pow
        (B.polynomial (e.val + 1) m.val ab.2 X_ζ) (m.val - (e.val + 1)) hdeg
        (Complex.log ζ - Complex.log q)
      have hgev := B.gevrey (e.val + 1) m.val ab.2 X_ζ he1_le_m
        (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
      have hpl : (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - (e.val + 1)) ≤
          (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by
        calc (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - (e.val + 1))
            ≤ (7 * ‖ζ‖) ^ (m.val - (e.val + 1)) := pow_le_pow_left₀ (by positivity) hlog7 _
          _ ≤ (7 * ‖ζ‖) ^ L := pow_le_pow_right₀ (by linarith only [hζ1]) (by omega)
          _ = (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      have hKA_pow : A.formal.constant L (wordEntries w_word) ^ (ab.1 + 1) ≤
          K_tot * K_tot ^ ab.1 := by
        rw [pow_succ']
        exact mul_le_mul hKA (pow_le_pow_left₀ (A.formal.constant_positive L _).le hKA ab.1)
          (pow_nonneg (A.formal.constant_positive L _).le ab.1) (zero_le_one.trans hK1)
      have hKB_pow : B.constant ^ (ab.2 + 1) ≤ K_tot * K_tot ^ ab.2 := by
        rw [pow_succ']
        exact mul_le_mul hKB (pow_le_pow_left₀ B.constant_positive.le hKB ab.2)
          (pow_nonneg B.constant_positive.le ab.2) (zero_le_one.trans hK1)
      have hab_2p : ((ab.1 + ab.2 : ℕ) : ℝ) ≤ (2 * p_cut) * ‖ζ‖ := by
        have h1 : ((ab.1 + ab.2 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (by omega : ab.1 + ab.2 ≤ 2 * J)
        linarith only [h1, hJζ]
      have hsp := gevrey_split_J0_le hζ_pos hK1 (by positivity : 0 < 2 * p_cut) hpK
        hab_2p (hNL_J.trans hJ_ab)
      have h8_ab : (1 / 8 : ℝ) ^ (ab.1 + ab.2) ≤ (1 / 8 : ℝ) ^ J :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ_ab
      have hfac_ab := factorial_mul_le_factorial_add ab.1 ab.2
      rw [norm_mul, norm_mul, hexp_n]
      calc (‖ζ‖ ^ (ab.1 + ab.2))⁻¹ *
            ‖additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 X_ζ‖ *
            ‖(B.polynomial (e.val + 1) m.val ab.2 X_ζ).eval (Complex.log ζ - Complex.log q)‖
          ≤ (‖ζ‖ ^ (ab.1 + ab.2))⁻¹ * ((K_tot * K_tot ^ ab.1) * (ab.1.factorial : ℝ)) *
              (((K_tot * K_tot ^ ab.2) * (ab.2.factorial : ℝ)) * ((7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (hA_gev.trans (mul_le_mul_of_nonneg_right hKA_pow (Nat.cast_nonneg _))) (by positivity))
              (hev.trans (mul_le_mul (hgev.trans (mul_le_mul_of_nonneg_right hKB_pow (Nat.cast_nonneg _)))
                hpl (by positivity) (by positivity))) (norm_nonneg _) (by positivity)
        _ = K_tot ^ 2 * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) *
              (K_tot ^ (ab.1 + ab.2) * ((ab.1.factorial : ℝ) * (ab.2.factorial : ℝ)) *
                (‖ζ‖ ^ (ab.1 + ab.2))⁻¹) := by rw [pow_add]; ring
        _ ≤ K_tot ^ 2 * (7 : ℝ) ^ L * ‖ζ‖ ^ (L : ℝ) *
              (C_split * ‖ζ‖ ^ (-(N_L : ℝ)) * (1 / 8 : ℝ) ^ J) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_ab (by positivity)) (by positivity)).trans
              (hsp.trans (mul_le_mul_of_nonneg_left h8_ab (by positivity)))
        _ = K_tot ^ 2 * (7 : ℝ) ^ L * C_split *
              (‖ζ‖ ^ (L : ℝ) * ‖ζ‖ ^ (-(N_L : ℝ))) * (1 / 8 : ℝ) ^ J := by ring
        _ = K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) *
              (1 / 8 : ℝ) ^ J := by
            have hexp_eq : (L : ℝ) + -(N_L : ℝ) = -(wordBaseShift w_word : ℝ) := by
              dsimp [N_L]; push_cast; ring
            rw [← Real.rpow_add hζ_pos, hexp_eq]
    have hcard : ((S_ab.card : ℝ)) ≤ (J : ℝ) * (J : ℝ) := by
      have h1 : S_ab.card ≤ (Finset.range J ×ˢ Finset.range J).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Finset.card_range] at h1
      exact_mod_cast h1
    have hsum_ab : ‖∑ ab ∈ S_ab,
        Complex.exp (-Complex.log ζ) ^ (ab.1 + ab.2) *
          additiveBFormalEntry A.formal.coefficient (letterEntry (w_word e)) ab.1 X_ζ *
          (B.polynomial (e.val + 1) m.val ab.2 X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
        K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) * δ_step := by
      have h1 := ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul S_ab _ _ hab_bd))
      rw [nsmul_eq_mul] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
      calc _ ≤ (J : ℝ) * (J : ℝ) *
              (K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) *
                (1 / 8 : ℝ) ^ J) := h2
        _ = K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) *
              ((J : ℝ) * (J : ℝ) * (1 / 8 : ℝ) ^ J) := by ring
        _ ≤ K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) * δ_step :=
            mul_le_mul_of_nonneg_left ((sq_mul_inv_eight_pow_le_half_pow J).trans hδ) (by positivity)
    rw [hinv_rp]
    change ‖ζ‖ ^ (-1 : ℝ) *
        ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) * Complex.log ζ)‖ * _ ≤ _
    rw [norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
    calc ‖ζ‖ ^ (-1 : ℝ) *
          ‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) * _
        ≤ ‖ζ‖ ^ (-1 : ℝ) *
          ‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) *
          (K_tot ^ 2 * (7 : ℝ) ^ L * C_split * ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)) * δ_step) :=
          mul_le_mul_of_nonneg_left hsum_ab (by positivity)
      _ = (K_tot ^ 2 * (7 : ℝ) ^ L * C_split) * δ_step *
          (‖ζ‖ ^ (-1 : ℝ) *
            (‖ζ‖ ^ ((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℝ) *
              ‖ζ‖ ^ (-(wordBaseShift w_word : ℝ)))) := by ring
      _ = (K_tot ^ 2 * (7 : ℝ) ^ L * C_split) * δ_step *
          ‖ζ‖ ^ (wordDecayExp w_word a m - 1) := by
          rw [← Real.rpow_add hζ_pos, ← Real.rpow_add hζ_pos]
          congr 2; unfold wordDecayExp; ring
  have htri1 := norm_add_le ((A_act * P_pow) * E_next + P_pow * (A_act - A_part) * T_next) R_conv
  have htri2 := norm_add_le ((A_act * P_pow) * E_next) (P_pow * (A_act - A_part) * T_next)
  dsimp only [M_der]
  linarith only [htri1, htri2, hterm1, hterm2, hterm3]

/-! ### 4. Two-segment ODE stability, `SlowChargeInnerParam` fields, wide-room link, and `isAtomic_wordFundamental_inner` -/

private lemma rpow_le_pow_of_one_le {x B p : ℝ} {D : ℕ}
    (hx1 : 1 ≤ x) (hxB : x ≤ B) (hp : |p| ≤ (D : ℝ)) :
    x ^ p ≤ B ^ D := by
  have hB1 : 1 ≤ B := hx1.trans hxB
  by_cases hp0 : p ≤ 0
  · calc x ^ p ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hp0
      _ = 1 := Real.rpow_zero x
      _ ≤ B ^ D := one_le_pow₀ hB1
  · have hpD : p ≤ (D : ℝ) := (abs_le.mp hp).2
    calc x ^ p ≤ x ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hpD
      _ = x ^ D := Real.rpow_natCast x D
      _ ≤ B ^ D := pow_le_pow_left₀ (zero_le_one.trans hx1) hxB D

private lemma rpow_antitone_of_nonpos {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 : x ^ (-p) ≤ y ^ (-p) := Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hp)
  have hx_pos : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx (-p)
  calc y ^ p = (y ^ (-p))⁻¹ := by rw [Real.rpow_neg hy.le, inv_inv]
    _ ≤ (x ^ (-p))⁻¹ := inv_anti₀ hx_pos h1
    _ = x ^ p := by rw [Real.rpow_neg hx.le, inv_inv]

private lemma abs_letterFastPower_le_wordAbsDegreeBound {S : AdditiveBSpec} {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (e : Fin L) :
    |((letterFastPower S (w_word e) : ℚ) : ℝ)| ≤ (wordAbsDegreeBound w_word : ℝ) := by
  have hdeg : ((letterFastPower S (w_word e) : ℚ) : ℝ) =
      ((wordDegrees w_word e : ℚ) : ℝ) - 1 := by
    unfold wordDegrees letterDegree; push_cast; ring
  have h1 := abs_sub ((wordDegrees w_word e : ℚ) : ℝ) (1 : ℝ)
  rw [abs_one] at h1
  have h2 := Nat.le_ceil |((wordDegrees w_word e : ℚ) : ℝ)|
  have h3 : (⌈|((wordDegrees w_word e : ℚ) : ℝ)|⌉₊ + 1 : ℕ) ≤ wordAbsDegreeBound w_word :=
    Finset.single_le_sum (f := fun r_idx : Fin L => ⌈|((wordDegrees w_word r_idx : ℚ) : ℝ)|⌉₊ + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have h3' : ((⌈|((wordDegrees w_word e : ℚ) : ℝ)|⌉₊ + 1 : ℕ) : ℝ) ≤
      (wordAbsDegreeBound w_word : ℝ) := by exact_mod_cast h3
  rw [hdeg]
  push_cast at h3'
  linarith only [h1, h2, h3']

private lemma twoSeg_mem_contour {s₀ R : ℝ} {q ζ : ℂ}
    (hq_pos : 0 < ‖q‖) (hqR : ‖q‖ < 2 * R) (hs0_q : ‖q‖ < 2 * s₀) (hs0_2R : s₀ ≤ 2 * R)
    (hζ : (∃ t ∈ Icc (0 : ℝ) 1, ζ = (s₀ : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (s₀ : ℂ))) ∨
          (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) :
    (∃ s : ℝ, ‖q‖ < 2 * s ∧ s ≤ 2 * R ∧ ζ = (s : ℂ)) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ))) := by
  rcases hζ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · left
    let s : ℝ := (1 - t) * s₀ + t * ‖q‖
    have hs_eq : (s₀ : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (s₀ : ℂ)) = (s : ℂ) := by
      dsimp only [s]; push_cast; ring
    have hqs : ‖q‖ < 2 * s := by
      dsimp only [s]
      by_cases ht0 : t = 0
      · rw [ht0]; linarith only [hs0_q]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ (1 - t) * (2 * s₀ - ‖q‖) :=
          mul_nonneg (sub_nonneg.mpr ht.2) (by linarith only [hs0_q])
        have h2 : 0 < t * ‖q‖ := mul_pos ht_pos hq_pos
        linarith only [h1, h2, show 2 * ((1 - t) * s₀ + t * ‖q‖) - ‖q‖ =
          (1 - t) * (2 * s₀ - ‖q‖) + t * ‖q‖ by ring]
    have hs_2R : s ≤ 2 * R := by
      dsimp only [s]
      have h1 : (1 - t) * s₀ ≤ (1 - t) * (2 * R) :=
        mul_le_mul_of_nonneg_left hs0_2R (sub_nonneg.mpr ht.2)
      have h2 : t * ‖q‖ ≤ t * (2 * R) := mul_le_mul_of_nonneg_left hqR.le ht.1
      linarith only [h1, h2]
    exact ⟨s, hqs, hs_2R, hs_eq⟩
  · exact Or.inr ⟨t, ht, rfl⟩

/-- Stability of two superdiagonal ODE solutions along a two-segment path `[z₀, z₁] ∪ [z₁, z₂]`. -/
theorem superdiag_two_segment_bound {L : ℕ} {z₀ z₁ z₂ : ℂ}
    {K₁ K₂ : Fin L → ℂ → ℂ} {Y₁ Y₂ : ℂ → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    {Λ M_K M_Y δ₀ δ_K : ℝ}
    (hΛ : 1 ≤ Λ) (hMK : 1 ≤ M_K) (hMY : 0 ≤ M_Y) (hδ0 : 0 ≤ δ₀) (hδK : 0 ≤ δ_K)
    (hseg1 : ‖z₁ - z₀‖ ≤ Λ) (hseg2 : ‖z₂ - z₁‖ ≤ Λ)
    (hY1_der : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ a m, HasDerivAt (fun w' => Y₁ w' a m) ((superdiagMatrix K₁ ζ * Y₁ ζ) a m) ζ)
    (hY2_der : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ a m, HasDerivAt (fun w' => Y₂ w' a m) ((superdiagMatrix K₂ ζ * Y₂ ζ) a m) ζ)
    (hdiag : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ a, ‖Y₁ ζ a a - Y₂ ζ a a‖ ≤ δ₀)
    (hinit : ∀ a m, a ≤ m → ‖Y₁ z₀ a m - Y₂ z₀ a m‖ ≤ δ₀)
    (hK1_bd : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ e, ‖K₁ e ζ‖ ≤ M_K)
    (hK_diff : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ e, ‖K₁ e ζ - K₂ e ζ‖ ≤ δ_K)
    (hY2_bd : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ a m, a ≤ m → ‖Y₂ ζ a m‖ ≤ M_Y) :
    ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))) →
      ∀ a m : Fin (L + 1), a ≤ m →
        ‖Y₁ ζ a m - Y₂ ζ a m‖ ≤ (3 * Λ * M_K) ^ (m.val - a.val) * (δ₀ + 2 * Λ * δ_K * M_Y) := by
  let Seg : Set ℂ := {ζ | (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₀ + (t : ℂ) * (z₁ - z₀)) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, ζ = z₁ + (t : ℂ) * (z₂ - z₁))}
  let Δ : ℝ := δ₀ + 2 * Λ * δ_K * M_Y
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hstep : ∀ k_dist : ℕ, ∀ a m : Fin (L + 1), a ≤ m → m.val - a.val = k_dist →
      ∀ ζ ∈ Seg, ‖Y₁ ζ a m - Y₂ ζ a m‖ ≤ (3 * Λ * M_K) ^ k_dist * Δ := by
    intro k_dist
    induction k_dist with
    | zero =>
        intro a m ham hdist ζ hζ
        have haeq : a = m := Fin.ext (by omega)
        subst haeq
        rw [pow_zero, one_mul]
        have h1 := hdiag ζ hζ a
        have h2 : 0 ≤ 2 * Λ * δ_K * M_Y := by positivity
        dsimp only [Δ]
        linarith only [h1, h2]
    | succ k_dist ih =>
        intro a m _ hdist ζ hζ
        have ham_lt : a < m := by change a.val < m.val; omega
        let e : Fin L := ⟨a.val, by omega⟩
        let a' : Fin (L + 1) := ⟨a.val + 1, by omega⟩
        have ha'_le : a' ≤ m := by change a.val + 1 ≤ m.val; omega
        have ha'_dist : m.val - a'.val = k_dist := by change m.val - (a.val + 1) = k_dist; omega
        let E : ℂ → ℂ := fun w' => Y₁ w' a m - Y₂ w' a m
        let E' : ℂ → ℂ := fun w' => K₁ e w' * Y₁ w' a' m - K₂ e w' * Y₂ w' a' m
        let M_der : ℝ := M_K * ((3 * Λ * M_K) ^ k_dist * Δ) + δ_K * M_Y
        have hMder_nn : 0 ≤ M_der := by dsimp [M_der]; positivity
        have hE_der : ∀ w' ∈ Seg, HasDerivAt E (E' w') w' := by
          intro w' hw'
          have hd1 := (hY1_der w' hw' a m).congr_deriv
            (superdiagMatrix_mul_apply_of_lt K₁ w' (Y₁ w') ham_lt)
          have hd2 := (hY2_der w' hw' a m).congr_deriv
            (superdiagMatrix_mul_apply_of_lt K₂ w' (Y₂ w') ham_lt)
          exact hd1.sub hd2
        have hE'_bd : ∀ w' ∈ Seg, ‖E' w'‖ ≤ M_der := by
          intro w' hw'
          have hrew : E' w' = K₁ e w' * (Y₁ w' a' m - Y₂ w' a' m) +
              (K₁ e w' - K₂ e w') * Y₂ w' a' m := by dsimp [E']; ring
          rw [hrew]
          have ht1 : ‖K₁ e w' * (Y₁ w' a' m - Y₂ w' a' m)‖ ≤
              M_K * ((3 * Λ * M_K) ^ k_dist * Δ) := by
            rw [norm_mul]
            exact mul_le_mul (hK1_bd w' hw' e) (ih a' m ha'_le ha'_dist w' hw')
              (norm_nonneg _) (zero_le_one.trans hMK)
          have ht2 : ‖(K₁ e w' - K₂ e w') * Y₂ w' a' m‖ ≤ δ_K * M_Y := by
            rw [norm_mul]
            exact mul_le_mul (hK_diff w' hw' e) (hY2_bd w' hw' a' m ha'_le)
              (norm_nonneg _) hδK
          exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
        have hseg1_all : ∀ s ∈ Icc (0 : ℝ) 1,
            ‖E (z₀ + (s : ℂ) * (z₁ - z₀))‖ ≤ δ₀ + Λ * M_der := by
          intro s hs
          have hq := segment_quadrature_bound_on_segment hMder_nn
            (fun t ht => hE_der _ (Or.inl ⟨t, ht, rfl⟩))
            (fun t ht => hE'_bd _ (Or.inl ⟨t, ht, rfl⟩)) s hs
          have h0 := hinit a m ham_lt.le
          have hm : M_der * ‖z₁ - z₀‖ ≤ Λ * M_der := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hseg1 hMder_nn
          linarith only [hq, h0, hm]
        have hz1_bd : ‖E z₁‖ ≤ δ₀ + Λ * M_der := by
          have h1 := hseg1_all 1 ⟨zero_le_one, le_rfl⟩
          simpa [E] using h1
        have htot_bd : ‖E ζ‖ ≤ δ₀ + 2 * Λ * M_der := by
          rcases hζ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · have h1 := hseg1_all t ht
            have h2 : 0 ≤ Λ * M_der := mul_nonneg (zero_le_one.trans hΛ) hMder_nn
            linarith only [h1, h2]
          · have hq := segment_quadrature_bound_on_segment hMder_nn
              (fun s hs => hE_der _ (Or.inr ⟨s, hs, rfl⟩))
              (fun s hs => hE'_bd _ (Or.inr ⟨s, hs, rfl⟩)) t ht
            have hm : M_der * ‖z₂ - z₁‖ ≤ Λ * M_der := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hseg2 hMder_nn
            linarith only [hq, hz1_bd, hm]
        have h1_le_LM : 1 ≤ Λ * M_K := one_le_mul_of_one_le_of_one_le hΛ hMK
        have h1_le_pow : 1 ≤ (3 * Λ * M_K) ^ k_dist :=
          one_le_pow₀ (by linarith only [h1_le_LM])
        have hΔ_le : Δ ≤ (Λ * M_K) * ((3 * Λ * M_K) ^ k_dist * Δ) := by
          have hm : 1 ≤ (Λ * M_K) * (3 * Λ * M_K) ^ k_dist :=
            one_le_mul_of_one_le_of_one_le h1_le_LM h1_le_pow
          calc Δ = 1 * Δ := (one_mul Δ).symm
            _ ≤ ((Λ * M_K) * (3 * Λ * M_K) ^ k_dist) * Δ :=
                mul_le_mul_of_nonneg_right hm hΔ_nn
            _ = (Λ * M_K) * ((3 * Λ * M_K) ^ k_dist * Δ) := by ring
        calc ‖E ζ‖ ≤ δ₀ + 2 * Λ * M_der := htot_bd
          _ = Δ + (2 * Λ * M_K) * ((3 * Λ * M_K) ^ k_dist * Δ) := by
              dsimp only [Δ, M_der]; ring
          _ ≤ (Λ * M_K) * ((3 * Λ * M_K) ^ k_dist * Δ) +
                (2 * Λ * M_K) * ((3 * Λ * M_K) ^ k_dist * Δ) :=
              add_le_add hΔ_le le_rfl
          _ = (3 * Λ * M_K) ^ (k_dist + 1) * Δ := by rw [pow_succ']; ring
  intro ζ hζ a m ham
  exact hstep (m.val - a.val) a m ham rfl ζ hζ

private lemma truncation_poly_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (a m : Fin (L + 1)) (ham : a ≤ m)
    {K_tot p_cut B_ζ : ℝ} {q ζ : ℂ} {X_ζ : AdditiveBSlowArguments S} {J_ord : ℕ}
    (hK1 : 1 ≤ K_tot)
    (hKB : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ K_tot)
    (hpK : p_cut * K_tot ≤ 1 / 8)
    (hζ1 : 1 ≤ ‖ζ‖) (hζB : ‖ζ‖ ≤ B_ζ)
    (hlog7 : 1 + ‖Complex.log ζ - Complex.log q‖ ≤ 7 * ‖ζ‖)
    (hprof : ‖fun i : Fin (S.slow.count + 1) =>
      X_ζ (Fin.castAdd (1 + S.ordinaryDimension) i)‖ < P.profileRadius)
    (hord : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      X_ζ (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S‖ < P.ordinaryRadius)
    (hJ_le : ∀ j : ℕ, 1 ≤ j → j < J_ord → (j : ℝ) ≤ p_cut * ‖ζ‖) :
    ‖(P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a.val m.val J_ord
        X_ζ (Complex.log ζ) (Complex.log q)‖ ≤
      (2 * K_tot * (7 : ℝ) ^ L) * B_ζ ^ (wordAbsDegreeBound w_word + L) := by
  let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
  let D_abs := wordAbsDegreeBound w_word
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ1
  have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hB1 : 1 ≤ B_ζ := hζ1.trans hζB
  have hprof_B := hprof.trans_le ((by linarith [P.profileRadius_positive] :
    P.profileRadius ≤ 8 * P.profileRadius).trans
    (P.formal_profile L (wordEntries w_word) (wordDegrees w_word)))
  have hord_B := hord.trans_le ((by linarith [P.ordinaryRadius_positive] :
    P.ordinaryRadius ≤ 8 * P.ordinaryRadius).trans
    (P.formal_ordinary L (wordEntries w_word) (wordDegrees w_word)))
  unfold FormalSlowPrimitives.truncation
  rw [norm_mul]
  have hexp_d : ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) *
      Complex.log ζ)‖ ≤ B_ζ ^ D_abs := by
    rw [norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
    exact rpow_le_pow_of_one_le hζ1 hζB (wordDecayExp_facts w_word a m).1
  have hterm : ∀ j ∈ Finset.range J_ord,
      ‖Complex.exp (-Complex.log ζ) ^ j *
        (B.polynomial a.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
      K_tot * (7 : ℝ) ^ L * B_ζ ^ L * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hj_lt : j < J_ord := Finset.mem_range.mp hj
    have hexp_n : ‖Complex.exp (-Complex.log ζ) ^ j‖ = (‖ζ‖ ^ j)⁻¹ := by
      rw [norm_pow, Complex.exp_neg, Complex.exp_log hζ_ne, norm_inv, inv_pow]
    have hdeg := B.log_degree a.val m.val j X_ζ ham (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
    have hev := eval_norm_le_sum_coeff_mul_pow (B.polynomial a.val m.val j X_ζ)
      (m.val - a.val) hdeg (Complex.log ζ - Complex.log q)
    have hgev := B.gevrey a.val m.val j X_ζ ham (Nat.le_of_lt_succ m.isLt) hprof_B hord_B
    have hpl : (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - a.val) ≤
        (7 : ℝ) ^ L * B_ζ ^ L := by
      calc (1 + ‖Complex.log ζ - Complex.log q‖) ^ (m.val - a.val)
          ≤ (7 * ‖ζ‖) ^ (m.val - a.val) := pow_le_pow_left₀ (by positivity) hlog7 _
        _ ≤ (7 * B_ζ) ^ (m.val - a.val) := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hζB (by norm_num)) _
        _ ≤ (7 * B_ζ) ^ L := pow_le_pow_right₀ (by linarith only [hB1]) (by omega)
        _ = (7 : ℝ) ^ L * B_ζ ^ L := mul_pow 7 B_ζ L
    have hKB_j : B.constant ^ (j + 1) ≤ K_tot * K_tot ^ j := by
      rw [pow_succ']
      exact mul_le_mul hKB (pow_le_pow_left₀ B.constant_positive.le hKB j)
        (pow_nonneg B.constant_positive.le j) (zero_le_one.trans hK1)
    have hj_fac : K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
        have hjz : (j : ℝ) / ‖ζ‖ ≤ p_cut := (div_le_iff₀ hζ_pos).mpr (hJ_le j hj1 hj_lt)
        have hm := mul_le_mul_of_nonneg_left hjz (zero_le_one.trans hK1)
        have h1 : K_tot * ((j : ℝ) / ‖ζ‖) ≤ 1 / 2 := by linarith only [hm, hpK]
        calc K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹
            ≤ K_tot ^ j * (j : ℝ) ^ j * (‖ζ‖ ^ j)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hK1) j))
                (by positivity)
          _ = (K_tot * ((j : ℝ) / ‖ζ‖)) ^ j := by rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
          _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h1 j
    rw [norm_mul, hexp_n]
    calc (‖ζ‖ ^ j)⁻¹ * ‖(B.polynomial a.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖
        ≤ (‖ζ‖ ^ j)⁻¹ * ((K_tot * K_tot ^ j * (j.factorial : ℝ)) * ((7 : ℝ) ^ L * B_ζ ^ L)) :=
          mul_le_mul_of_nonneg_left (hev.trans (mul_le_mul
            (hgev.trans (mul_le_mul_of_nonneg_right hKB_j (Nat.cast_nonneg _))) hpl
            (by positivity) (by positivity))) (by positivity)
      _ = K_tot * (7 : ℝ) ^ L * B_ζ ^ L * (K_tot ^ j * (j.factorial : ℝ) * (‖ζ‖ ^ j)⁻¹) := by ring
      _ ≤ K_tot * (7 : ℝ) ^ L * B_ζ ^ L * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hj_fac (by positivity)
  have hsum : ‖∑ j ∈ Finset.range J_ord, Complex.exp (-Complex.log ζ) ^ j *
      (B.polynomial a.val m.val j X_ζ).eval (Complex.log ζ - Complex.log q)‖ ≤
      2 * K_tot * (7 : ℝ) ^ L * B_ζ ^ L := by
    calc _ ≤ ∑ j ∈ Finset.range J_ord, K_tot * (7 : ℝ) ^ L * B_ζ ^ L * (1 / 2 : ℝ) ^ j :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = K_tot * (7 : ℝ) ^ L * B_ζ ^ L * ∑ j ∈ Finset.range J_ord, (1 / 2 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ K_tot * (7 : ℝ) ^ L * B_ζ ^ L * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_half_le_two_inner J_ord) (by positivity)
      _ = 2 * K_tot * (7 : ℝ) ^ L * B_ζ ^ L := by ring
  change ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) *
      Complex.log ζ)‖ * _ ≤ _
  calc ‖Complex.exp (((slowWordDegree (wordDegrees w_word) a.val m.val : ℚ) : ℂ) *
          Complex.log ζ)‖ * _
      ≤ B_ζ ^ D_abs * (2 * K_tot * (7 : ℝ) ^ L * B_ζ ^ L) :=
        mul_le_mul hexp_d hsum (norm_nonneg _) (by positivity)
    _ = (2 * K_tot * (7 : ℝ) ^ L) * (B_ζ ^ D_abs * B_ζ ^ L) := by ring
    _ = (2 * K_tot * (7 : ℝ) ^ L) * B_ζ ^ (D_abs + L) := by rw [← pow_add]

/-- Polynomial bound for `innerWordMatrix` along `[(s₀ : ℂ), (‖q‖ : ℂ)] ∪ [(‖q‖ : ℂ), q]` from an
initial bound `δ₀ ≥ 1` at `(s₀ : ℂ)`. -/
theorem innerWordMatrix_twoSeg_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n)
    {C_lb ε R s₀ δ₀ : ℝ} {q z : ℂ} {w : ComplexSpace a} {u : ℂ}
    (hC1 : 1 ≤ C_lb)
    (hlb : ∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg ζ : ℂ) (z_slow : AdditiveBSlowArguments S),
      T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
        upper q₀ R₀ qArg ζ z_slow →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow)‖ ≤ C_lb)
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 2 * R)
    (hcap_R0 : ‖z‖ ^ additiveBDenominator S * residualOuterModulus (additiveBChargeTheta0 Pc) R ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    (hs0_q : ‖q‖ < 2 * s₀) (hs0_2R : s₀ ≤ 2 * R) (hδ0_1 : 1 ≤ δ₀)
    (hinit : ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
      ‖innerWordMatrix P (additiveBChargeTheta0 Pc) upper w_word ε R q z
          (additiveBComplexBounded C w) u (s₀ : ℂ) a_i m_i‖ ≤ δ₀) :
    let θ₀ := additiveBChargeTheta0 Pc
    let y := additiveBComplexBounded C w
    let B_seg := 2 * max s₀ ‖q‖ + 1
    let M_K := C_lb * B_seg ^ wordAbsDegreeBound w_word
    ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (s₀ : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (s₀ : ℂ))) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
      ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
        ‖innerWordMatrix P θ₀ upper w_word ε R q z y u ζ a_i m_i‖ ≤
          (3 * B_seg * M_K) ^ L * δ₀ := by
  intro θ₀ y B_seg M_K ζ hζ a_i m_i ham
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hs0_pos : 0 < s₀ := by linarith only [hq_pos, hs0_q]
  have hR_pos : 0 < R := by linarith only [hq_pos, hqR]
  let q₀ := residualInnerModulus T θ₀ q R
  let R₀ := residualOuterModulus θ₀ R
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq hqR
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  obtain ⟨hU_open, hs_U, hstar_U, _, _⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
  have hR_mem : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper q₀ R₀ :=
    (innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
      (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)).2.2.1
  have ha_ker : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
      (innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (passagePrincipalPolygon T.geometry upper q₀ R₀) :=
    fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq hadm
      hcap_R0 hw hu (w_word r_idx)
  let Y := innerWordMatrix P θ₀ upper w_word ε R q z y u
  have hY_eq : ∀ w', Y w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀ R₀)
      (lateralApex upper * (q₀ : ℂ)) (R : ℂ)
      (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (innerAnchorMatrix P w_word R q z y u ε) w' :=
    fun w' => by dsimp only [Y, q₀, R₀]; unfold innerWordMatrix; simp [hR_pos]
  have hB1 : 1 ≤ B_seg := by
    have hm : ‖q‖ ≤ max s₀ ‖q‖ := le_max_right s₀ ‖q‖
    dsimp [B_seg]; linarith only [hq3, hm]
  have hMK1 : 1 ≤ M_K := one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hB1)
  have hseg1 : ‖(‖q‖ : ℂ) - (s₀ : ℂ)‖ ≤ B_seg := by
    have h1 : ‖(‖q‖ : ℂ) - (s₀ : ℂ)‖ ≤ ‖(‖q‖ : ℂ)‖ + ‖(s₀ : ℂ)‖ := norm_sub_le _ _
    have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    have hsn : ‖(s₀ : ℂ)‖ = s₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0_pos]
    have hm1 := le_max_left s₀ ‖q‖
    have hm2 := le_max_right s₀ ‖q‖
    rw [hqn, hsn] at h1; dsimp [B_seg]; linarith only [h1, hm1, hm2]
  have hseg2 : ‖q - (‖q‖ : ℂ)‖ ≤ B_seg := by
    have h1 : ‖q - (‖q‖ : ℂ)‖ ≤ ‖q‖ + ‖(‖q‖ : ℂ)‖ := norm_sub_le _ _
    have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    have hm2 := le_max_right s₀ ‖q‖
    rw [hqn] at h1; dsimp [B_seg]; linarith only [h1, hm2]
  have hζ_norm_B : ∀ w', ((∃ t ∈ Icc (0 : ℝ) 1, w' = (s₀ : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (s₀ : ℂ))) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, w' = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) → ‖w'‖ ≤ B_seg := by
    intro w' hw'
    rcases hw' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hrew : (s₀ : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (s₀ : ℂ)) =
          (((1 - t) * s₀ + t * ‖q‖ : ℝ) : ℂ) := by push_cast; ring
      have hnn : 0 ≤ (1 - t) * s₀ + t * ‖q‖ :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs0_pos.le) (mul_nonneg ht.1 hq_pos.le)
      rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : (1 - t) * s₀ ≤ (1 - t) * max s₀ ‖q‖ :=
        mul_le_mul_of_nonneg_left (le_max_left s₀ ‖q‖) (sub_nonneg.mpr ht.2)
      have h2 : t * ‖q‖ ≤ t * max s₀ ‖q‖ :=
        mul_le_mul_of_nonneg_left (le_max_right s₀ ‖q‖) ht.1
      have hm : 0 ≤ max s₀ ‖q‖ := hq_pos.le.trans (le_max_right s₀ ‖q‖)
      dsimp [B_seg]; linarith only [h1, h2, hm]
    · have hrew : (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)) =
          ((1 - t : ℝ) : ℂ) * (‖q‖ : ℂ) + (t : ℂ) * q := by push_cast; ring
      rw [hrew]
      have htri := norm_add_le (((1 - t : ℝ) : ℂ) * (‖q‖ : ℂ)) ((t : ℂ) * q)
      have h1t : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have ht_n : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
      rw [norm_mul, norm_mul, h1t, ht_n, hqn] at htri
      have hm := le_max_right s₀ ‖q‖
      have hmnn : 0 ≤ max s₀ ‖q‖ := hq_pos.le.trans hm
      dsimp [B_seg]; linarith only [htri, hm, hmnn]
  let K₁ : Fin L → ℂ → ℂ := fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx)
  have htwo := superdiag_two_segment_bound (Y₁ := Y) (Y₂ := fun _ => 0) (K₁ := K₁) (K₂ := K₁)
    (Λ := B_seg) (M_K := M_K) (M_Y := 0) (δ₀ := δ₀) (δ_K := 0)
    hB1 hMK1 le_rfl (zero_le_one.trans hδ0_1) le_rfl hseg1 hseg2
    (fun w' hw' b_i c_i => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
        (twoSeg_mem_contour hq_pos hqR hs0_q hs0_2R hw')
      have hd := superdiagODESolve_hasDerivAt hU_open hs_U hstar_U hR_mem ha_ker
        (innerAnchorMatrix P w_word R q z y u ε) hf.2.2.1 b_i c_i
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY_eq])).congr_deriv
        (by rw [hY_eq]))
    (fun w' _ b_i c_i => by simpa using hasDerivAt_const w' (0 : ℂ))
    (fun w' hw' b_i => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
        (twoSeg_mem_contour hq_pos hqR hs0_q hs0_2R hw')
      have hu_tri := superdiagODESolve_unitUpperTriangular hU_open hs_U hstar_U hR_mem ha_ker
        (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1
        (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).2 hf.2.2.1
      rw [hY_eq, hu_tri.1 b_i]; simpa using hδ0_1)
    (fun b_i c_i hbc => by simpa using hinit b_i c_i hbc)
    (fun w' hw' e => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
        (twoSeg_mem_contour hq_pos hqR hs0_q hs0_2R hw')
      have hζ1 : 1 ≤ ‖w'‖ := by linarith only [hf.2.1.1]
      have hζ_pos : 0 < ‖w'‖ := lt_of_lt_of_le zero_lt_one hζ1
      have hE_bd := hlb e q₀ R₀ (q / 2) w' (residualInnerSlowArguments S q z y u)
        hf.1.2.2.1 hf.1.2.2.2 hf.2.2.2.2.2.2.1
      rw [additiveBSlowPoint_residualInnerSlowArguments] at hE_bd
      dsimp only [K₁, innerLetterKernel]
      rw [norm_mul, norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
      exact mul_le_mul hE_bd (rpow_le_pow_of_one_le hζ1 (hζ_norm_B w' hw')
        (abs_letterFastPower_le_wordAbsDegreeBound w_word e)) (by positivity)
        (zero_le_one.trans hC1))
    (fun _ _ _ => by simp)
    (fun _ _ _ _ _ => by simp)
    ζ hζ a_i m_i ham
  have hpow_le : (3 * B_seg * M_K) ^ (m_i.val - a_i.val) ≤ (3 * B_seg * M_K) ^ L :=
    pow_le_pow_right₀ (by nlinarith only [hB1, hMK1]) (by omega)
  simpa using htwo.trans (mul_le_mul_of_nonneg_right hpow_le (by linarith only [hδ0_1]))

/-- Backward induction along `[min R s₁, max R s₁]` bounding `Y(s₁) - B.truncation_J(s₁)` by
`M_rad * δ_step * s₁ ^ (wordDecayExp w_word a m)`. -/
theorem inner_truncation_radial_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n)
    {C_lb c_all K_tot F_max p_cut δ_step ε R s₁ : ℝ}
    {q z : ℂ} {w : ComplexSpace a} {u : ℂ} {J : ℕ}
    (hC1 : 1 ≤ C_lb) (hK1 : 1 ≤ K_tot) (hF1 : 1 ≤ F_max)
    (hKA : A.formal.constant L (wordEntries w_word) ≤ K_tot)
    (hKB : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ K_tot)
    (hp_pos : 0 < p_cut) (hp_c : p_cut ≤ c_all) (hpK : 2 * p_cut * K_tot ≤ 1 / 8)
    (hlb : ∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg ζ : ℂ) (z_slow : AdditiveBSlowArguments S),
      T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
        upper q₀ R₀ qArg ζ z_slow →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow)‖ ≤ C_lb)
    (hlr : ∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg ζ : ℂ) (z_slow : AdditiveBSlowArguments S) (J' : ℕ),
      T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J' → (J' : ℝ) ≤ c_all * ‖ζ‖ →
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
        upper q₀ R₀ qArg ζ z_slow →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow) -
        additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J'
          upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow)‖ ≤
        F_max * K_tot ^ J' * (J'.factorial : ℝ) * (‖ζ‖ ^ J')⁻¹)
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 2 * R)
    (hcap_R0 : ‖z‖ ^ additiveBDenominator S * residualOuterModulus (additiveBChargeTheta0 Pc) R ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    (hs1_q : ‖q‖ < 2 * s₁) (hs1_2R : s₁ < 2 * R)
    (hJ0_min : wordBaseOrder w_word ≤ min (max 1 ⌊ε * R⌋₊) J)
    (hmax_R : ((max (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ) ≤ p_cut * R)
    (hJ_s1 : (J : ℝ) ≤ p_cut * s₁)
    (hδ_anc : (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J) ≤ δ_step)
    (hδ_J : (1 / 2 : ℝ) ^ J ≤ δ_step) :
    let θ₀ := additiveBChargeTheta0 Pc
    let y := additiveBComplexBounded C w
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let N_1 := wordBaseShift w_word + L + 1
    let N_L := wordBaseShift w_word + L
    let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
    let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
    let Pow_2 := (2 : ℝ) ^ (wordBaseShift w_word + wordAbsDegreeBound w_word)
    let A_rad := 1 + Pow_2 * C_lb
    let B_rad := Pow_2 * M_anc + Pow_2 *
      (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
    ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
      ‖innerWordMatrix P θ₀ upper w_word ε R q z y u (s₁ : ℂ) a_i m_i -
        B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u (s₁ : ℂ))
          (Complex.log (s₁ : ℂ)) (Complex.log q)‖ ≤
        (A_rad ^ (m_i.val - a_i.val) * (M_anc + ((m_i.val - a_i.val : ℕ) : ℝ) * B_rad)) *
          δ_step * s₁ ^ (wordDecayExp w_word a_i m_i) := by
  intro θ₀ y B N_1 N_L M_anc C_split Pow_2 A_rad B_rad
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hR1 : 1 ≤ R := by linarith only [hq3, hqR]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
    linarith only [hpK, hm]
  have hδ_nn : 0 ≤ δ_step := le_trans (by positivity) hδ_J
  have hJ0 : wordBaseOrder w_word ≤ J := hJ0_min.trans (min_le_right _ _)
  let q₀ := residualInnerModulus T θ₀ q R
  let R₀ := residualOuterModulus θ₀ R
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq hqR
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  obtain ⟨hU_open, hs_U, hstar_U, _, _⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
  have ha_ker : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
      (innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (passagePrincipalPolygon T.geometry upper q₀ R₀) :=
    fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq hadm
      hcap_R0 hw hu (w_word r_idx)
  have hR_facts := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
    (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)
  let Y := innerWordMatrix P θ₀ upper w_word ε R q z y u
  have hY_eq : ∀ w', Y w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀ R₀)
      (lateralApex upper * (q₀ : ℂ)) (R : ℂ)
      (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (innerAnchorMatrix P w_word R q z y u ε) w' :=
    fun w' => by dsimp only [Y, q₀, R₀]; unfold innerWordMatrix; simp [hR_pos]
  have hY_base : Y (R : ℂ) = innerAnchorMatrix P w_word R q z y u ε := by
    rw [hY_eq]; exact superdiagODESolve_eval_base _ _ _ _ _
  have hstep : ∀ k_dist : ℕ, ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i → m_i.val - a_i.val = k_dist →
      ∀ s : ℝ, ‖q‖ < 2 * s → s < 2 * R → (J : ℝ) ≤ p_cut * s →
        ‖Y (s : ℂ) a_i m_i -
          B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u (s : ℂ))
            (Complex.log (s : ℂ)) (Complex.log q)‖ ≤
          (A_rad ^ k_dist * (M_anc + (k_dist : ℝ) * B_rad)) *
            δ_step * s ^ (wordDecayExp w_word a_i m_i) := by
    intro k_dist
    induction k_dist with
    | zero =>
        intro a_i m_i _ hdist s hqs hs_2R _
        have haeq : a_i = m_i := Fin.ext (by omega)
        subst haeq
        have hs_pos : 0 < s := by linarith only [hq_pos, hqs]
        have hs_facts := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
          (Or.inl ⟨s, hqs, hs_2R.le, rfl⟩)
        have hu_tri := superdiagODESolve_unitUpperTriangular hU_open hs_U hstar_U hR_facts.2.2.1
          ha_ker (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1
          (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).2 hs_facts.2.2.1
        have hJ1 : 1 ≤ J := (by unfold wordBaseOrder; omega : 1 ≤ wordBaseOrder w_word).trans hJ0
        rw [hY_eq, hu_tri.1 a_i,
          truncation_diag_eq_one B (Nat.le_of_lt_succ a_i.isLt) hJ1 _ _ _, sub_self, norm_zero]
        have hM_nn : 0 ≤ M_anc := by dsimp [M_anc]; positivity
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
        exact mul_nonneg (mul_nonneg hM_nn hδ_nn) (Real.rpow_nonneg hs_pos.le _)
    | succ k_dist ih =>
        intro a_i m_i _ hdist s hqs hs_2R hJ_s
        have ham_lt : a_i < m_i := by change a_i.val < m_i.val; omega
        let a' : Fin (L + 1) := ⟨a_i.val + 1, by omega⟩
        have ha'_le : a' ≤ m_i := by change a_i.val + 1 ≤ m_i.val; omega
        have ha'_dist : m_i.val - a'.val = k_dist := by
          change m_i.val - (a_i.val + 1) = k_dist; omega
        have hs_pos : 0 < s := by linarith only [hq_pos, hqs]
        let M_prev : ℝ := A_rad ^ k_dist * (M_anc + (k_dist : ℝ) * B_rad)
        have hMprev_nn : 0 ≤ M_prev := by dsimp [M_prev, A_rad, B_rad, M_anc, Pow_2, C_split]; positivity
        let E : ℂ → ℂ := fun w' => Y w' a_i m_i -
          B.truncation a_i.val m_i.val J
            (additiveBFormalArguments T.geometry S upper q₀ R₀
              ((q / 2, w', residualInnerAmplitudes S q z y), u))
            (T.geometry.logarithm upper q₀ R₀ w') (Complex.log q)
        let M_der : ℝ := C_lb * M_prev + F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) +
          K_tot ^ 2 * (7 : ℝ) ^ L * C_split
        have hMder_nn : 0 ≤ M_der := by dsimp [M_der, C_split]; positivity
        have ht_der_bd : ∀ t ∈ Icc (min R s) (max R s),
            HasDerivAt E (deriv E (t : ℂ)) (t : ℂ) ∧
            ‖deriv E (t : ℂ)‖ ≤ (M_der * δ_step) * t ^ (wordDecayExp w_word a_i m_i - 1) := by
          intro t ht
          have hqt : ‖q‖ < 2 * t := by
            have hm : ‖q‖ < 2 * min R s := by
              rcases min_choice R s with hms | hms <;> rw [hms]
              · exact hqR
              · exact hqs
            linarith only [hm, ht.1]
          have ht_2R : t < 2 * R := by
            have hm : max R s < 2 * R := max_lt (by linarith only [hR_pos]) hs_2R
            exact lt_of_le_of_lt ht.2 hm
          have ht_pos : 0 < t := by linarith only [hq_pos, hqt]
          have ht_norm : ‖(t : ℂ)‖ = t := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          have hJt : (J : ℝ) ≤ p_cut * t := by
            have hJR : (J : ℝ) ≤ p_cut * R :=
              (by exact_mod_cast (le_max_right (max 1 ⌊ε * R⌋₊) J) :
                (J : ℝ) ≤ ((max (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ)).trans hmax_R
            have hmin : (J : ℝ) ≤ p_cut * min R s := by
              rcases min_choice R s with hm | hm <;> rw [hm]
              · exact hJR
              · exact hJ_s
            exact hmin.trans (mul_le_mul_of_nonneg_left ht.1 hp_pos.le)
          have htf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
            (Or.inl ⟨t, hqt, ht_2R.le, rfl⟩)
          have hY_t : HasDerivAt (fun w' => Y w' a_i m_i)
              ((superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
                (t : ℂ) * Y (t : ℂ)) a_i m_i) (t : ℂ) := by
            have hd := superdiagODESolve_hasDerivAt hU_open hs_U hstar_U hR_facts.2.2.1 ha_ker
              (innerAnchorMatrix P w_word R q z y u ε) htf.2.2.1 a_i m_i
            exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY_eq])).congr_deriv
              (by rw [hY_eq])
          have hnext_t : ‖Y (t : ℂ) a' m_i -
              B.truncation a'.val m_i.val J
                (additiveBFormalArguments T.geometry S upper q₀ R₀
                  ((q / 2, (t : ℂ), residualInnerAmplitudes S q z y), u))
                (T.geometry.logarithm upper q₀ R₀ (t : ℂ)) (Complex.log q)‖ ≤
              M_prev * δ_step * ‖(t : ℂ)‖ ^ (wordDecayExp w_word a' m_i) := by
            rw [htf.2.2.2.2.1, htf.2.2.2.2.2.1, ht_norm]
            exact ih a' m_i ha'_le ha'_dist t hqt ht_2R hJt
          obtain ⟨d', hd'_der, hd'_bd⟩ := inner_truncation_deriv_bound P upper w_word a_i m_i ham_lt
            hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hMprev_nn hδ_J
            htf.1.2.2.1 htf.1.2.2.2 (by linarith only [htf.2.1.1]) htf.2.2.2.2.2.2.2.2
            htf.2.2.2.2.1 (Or.inl (Or.inl htf.2.2.1.1)) htf.2.2.2.2.2.2.1
            (by rw [htf.2.2.2.2.2.1]; exact htf.2.2.2.2.2.2.2.1.1)
            (by rw [htf.2.2.2.2.2.1]; exact htf.2.2.2.2.2.2.2.1.2)
            (fun e => hlb e q₀ R₀ (q / 2) (t : ℂ) (residualInnerSlowArguments S q z y u)
              htf.1.2.2.1 htf.1.2.2.2 htf.2.2.2.2.2.2.1)
            (fun e hJ1 hJc => hlr e q₀ R₀ (q / 2) (t : ℂ) (residualInnerSlowArguments S q z y u) J
              htf.1.2.2.1 htf.1.2.2.2 hJ1 hJc htf.2.2.2.2.2.2.1)
            hJ0 (by rwa [ht_norm]) hY_t hnext_t
          rw [ht_norm] at hd'_bd
          have hdeq : deriv E (t : ℂ) = d' := hd'_der.deriv
          exact ⟨by rwa [hdeq], by rwa [hdeq]⟩
        obtain ⟨habs_deg, hp_le4, _⟩ := wordDecayExp_facts w_word a_i m_i
        let p_am : ℝ := wordDecayExp w_word a_i m_i
        have h2pow_le : (2 : ℝ) ^ (-p_am) ≤ Pow_2 := by
          have hexp_le : -p_am ≤ ((wordBaseShift w_word + wordAbsDegreeBound w_word : ℕ) : ℝ) := by
            dsimp [p_am]; unfold wordDecayExp
            have hlo := (abs_le.mp habs_deg).1
            push_cast; linarith only [hlo]
          calc (2 : ℝ) ^ (-p_am)
              ≤ (2 : ℝ) ^ ((wordBaseShift w_word + wordAbsDegreeBound w_word : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = Pow_2 := Real.rpow_natCast 2 _
        have hquad := radial_rpow_quadrature_symm hR_pos hs_pos hs_2R
          (by dsimp [p_am]; linarith only [hp_le4] : p_am ≤ -2)
          (mul_nonneg hMder_nn hδ_nn)
          (fun t ht => (ht_der_bd t ht).1) (fun t ht => (ht_der_bd t ht).2)
        have hRp_le : R ^ p_am ≤ Pow_2 * s ^ p_am := by
          have h1 := rpow_antitone_of_nonpos (x := s / 2) (y := R) (p := p_am) (half_pos hs_pos)
            (by linarith only [hs_2R]) (by dsimp [p_am]; linarith only [hp_le4])
          have h2 : (s / 2) ^ p_am = (2 : ℝ) ^ (-p_am) * s ^ p_am := by
            rw [Real.div_rpow hs_pos.le zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, mul_comm]
          exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h2pow_le (Real.rpow_nonneg hs_pos.le _))
        have hER : ‖E (R : ℂ)‖ ≤ (Pow_2 * M_anc) * δ_step * s ^ p_am := by
          have h1 : ‖E (R : ℂ)‖ ≤ M_anc * δ_step * R ^ p_am := by
            dsimp only [E, p_am]
            rw [hY_base, hR_facts.2.2.2.2.1, hR_facts.2.2.2.2.2.1]
            have hR_norm : ‖(R : ℂ)‖ = R := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
            have hlogR := hR_facts.2.2.2.2.2.2.2.2
            rw [hR_norm] at hlogR
            exact innerAnchor_truncation_diff_bound P w_word a_i m_i ham_lt.le hK1 hKB hp_pos hpK1
              hR1 hlogR hR_facts.2.2.2.2.2.2.2.1.1 hR_facts.2.2.2.2.2.2.2.1.2
              hJ0_min hmax_R hδ_anc
          calc ‖E (R : ℂ)‖ ≤ (M_anc * δ_step) * (Pow_2 * s ^ p_am) :=
                h1.trans (mul_le_mul_of_nonneg_left hRp_le
                  (mul_nonneg (by dsimp [M_anc]; positivity) hδ_nn))
            _ = (Pow_2 * M_anc) * δ_step * s ^ p_am := by ring
        have hquad' : ‖E (s : ℂ) - E (R : ℂ)‖ ≤ (Pow_2 * M_der) * δ_step * s ^ p_am := by
          calc ‖E (s : ℂ) - E (R : ℂ)‖
              ≤ (M_der * δ_step * (2 : ℝ) ^ (-p_am)) * s ^ p_am := hquad
            _ ≤ (M_der * δ_step * Pow_2) * s ^ p_am :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2pow_le (mul_nonneg hMder_nn hδ_nn))
                  (Real.rpow_nonneg hs_pos.le _)
            _ = (Pow_2 * M_der) * δ_step * s ^ p_am := by ring
        have hs_facts := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
          (Or.inl ⟨s, hqs, hs_2R.le, rfl⟩)
        have hEs_eq : ‖Y (s : ℂ) a_i m_i -
            B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u (s : ℂ))
              (Complex.log (s : ℂ)) (Complex.log q)‖ = ‖E (s : ℂ)‖ := by
          dsimp only [E]
          rw [hs_facts.2.2.2.2.1, hs_facts.2.2.2.2.2.1]
        rw [hEs_eq]
        have htri : ‖E (s : ℂ)‖ ≤ ‖E (R : ℂ)‖ + ‖E (s : ℂ) - E (R : ℂ)‖ := by
          calc ‖E (s : ℂ)‖ = ‖E (R : ℂ) + (E (s : ℂ) - E (R : ℂ))‖ := by congr 1; ring
            _ ≤ ‖E (R : ℂ)‖ + ‖E (s : ℂ) - E (R : ℂ)‖ := norm_add_le _ _
        have hA1 : 1 ≤ A_rad := by
          have hnn : 0 ≤ Pow_2 * C_lb := by dsimp [Pow_2]; positivity
          dsimp [A_rad]; linarith only [hnn]
        have hArad_pow : 1 ≤ A_rad ^ (k_dist + 1) := one_le_pow₀ hA1
        have hBrad_nn : 0 ≤ B_rad := by dsimp [B_rad, Pow_2, M_anc, C_split]; positivity
        have hcoef_le : Pow_2 * M_anc + Pow_2 * M_der ≤
            A_rad ^ (k_dist + 1) * (M_anc + ((k_dist + 1 : ℕ) : ℝ) * B_rad) := by
          have h1 : Pow_2 * M_anc + Pow_2 * M_der = (Pow_2 * C_lb) * M_prev + B_rad := by
            dsimp only [M_der, B_rad]; ring
          have h2 : (Pow_2 * C_lb) * M_prev ≤ A_rad * M_prev :=
            mul_le_mul_of_nonneg_right (by dsimp [A_rad]; linarith) hMprev_nn
          have h3 : B_rad ≤ A_rad ^ (k_dist + 1) * B_rad :=
            le_mul_of_one_le_left hBrad_nn hArad_pow
          have h4 : A_rad * M_prev + A_rad ^ (k_dist + 1) * B_rad =
              A_rad ^ (k_dist + 1) * (M_anc + ((k_dist + 1 : ℕ) : ℝ) * B_rad) := by
            dsimp only [M_prev]; rw [pow_succ']; push_cast; ring
          linarith only [h1, h2, h3, h4]
        calc ‖E (s : ℂ)‖
            ≤ (Pow_2 * M_anc + Pow_2 * M_der) * δ_step * s ^ p_am := by
              linarith only [htri, hER, hquad', show (Pow_2 * M_anc) * δ_step * s ^ p_am +
                (Pow_2 * M_der) * δ_step * s ^ p_am =
                (Pow_2 * M_anc + Pow_2 * M_der) * δ_step * s ^ p_am by ring]
          _ ≤ (A_rad ^ (k_dist + 1) * (M_anc + ((k_dist + 1 : ℕ) : ℝ) * B_rad)) *
                δ_step * s ^ p_am :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoef_le hδ_nn)
                (Real.rpow_nonneg hs_pos.le _)
  intro a_i m_i ham
  exact hstep (m_i.val - a_i.val) a_i m_i ham rfl s₁ hs1_q hs1_2R hJ_s1

/-- Full radial + arc-chord truncation comparison at `ζ = q`: bounds
`‖Y(q) - B.truncation_J(q)‖ ≤ M_q * δ_step * ‖q‖ ^ (wordDecayExp w_word a m)`. -/
theorem inner_truncation_at_q_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n)
    {C_lb c_all K_tot F_max p_cut δ_step ε R : ℝ}
    {q z : ℂ} {w : ComplexSpace a} {u : ℂ} {J : ℕ}
    (hC1 : 1 ≤ C_lb) (hK1 : 1 ≤ K_tot) (hF1 : 1 ≤ F_max)
    (hKA : A.formal.constant L (wordEntries w_word) ≤ K_tot)
    (hKB : (P.formal L (wordEntries w_word) (wordDegrees w_word)).constant ≤ K_tot)
    (hp_pos : 0 < p_cut) (hp_c : p_cut ≤ c_all) (hpK : 2 * p_cut * K_tot ≤ 1 / 8)
    (hlb : ∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg ζ : ℂ) (z_slow : AdditiveBSlowArguments S),
      T.geometry.threshold < q₀ → 4 * q₀ < R₀ →
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
        upper q₀ R₀ qArg ζ z_slow →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow)‖ ≤ C_lb)
    (hlr : ∀ (e : Fin L) (q₀ R₀ : ℝ) (qArg ζ : ℂ) (z_slow : AdditiveBSlowArguments S) (J' : ℕ),
      T.geometry.threshold < q₀ → 4 * q₀ < R₀ → 1 ≤ J' → (J' : ℝ) ≤ c_all * ‖ζ‖ →
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius
        upper q₀ R₀ qArg ζ z_slow →
      ‖T.entry (letterEntry (w_word e)) upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow) -
        additiveBSlowPartial T A.formal.coefficient (letterEntry (w_word e)) J'
          upper q₀ R₀ (additiveBSlowPoint S qArg ζ z_slow)‖ ≤
        F_max * K_tot ^ J' * (J'.factorial : ℝ) * (‖ζ‖ ^ J')⁻¹)
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 2 * R)
    (hcap_R0 : ‖z‖ ^ additiveBDenominator S * residualOuterModulus (additiveBChargeTheta0 Pc) R ≤
      (128 * (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) * ‖q‖)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2)
    (hJ0_min : wordBaseOrder w_word ≤ min (max 1 ⌊ε * R⌋₊) J)
    (hmax_R : ((max (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ) ≤ p_cut * R)
    (hJ_q : (J : ℝ) ≤ (p_cut / 2) * ‖q‖)
    (hδ_anc : (1 / 2 : ℝ) ^ (min (max 1 ⌊ε * R⌋₊) J) ≤ δ_step)
    (hδ_J : (1 / 2 : ℝ) ^ J ≤ δ_step) :
    let θ₀ := additiveBChargeTheta0 Pc
    let y := additiveBComplexBounded C w
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    let N_1 := wordBaseShift w_word + L + 1
    let N_L := wordBaseShift w_word + L
    let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
    let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
    let Pow_2 := (2 : ℝ) ^ (wordBaseShift w_word + wordAbsDegreeBound w_word)
    let A_rad := 1 + Pow_2 * C_lb
    let B_rad := Pow_2 * M_anc + Pow_2 *
      (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
    let M_rad_top := A_rad ^ L * (M_anc + (L : ℝ) * B_rad)
    let Pow_2c := (2 : ℝ) ^ (wordBaseShift w_word + wordAbsDegreeBound w_word + 2)
    let A_ch := 1 + Pow_2c * C_lb
    let B_ch := M_rad_top + Pow_2c *
      (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
    ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
      ‖innerWordMatrix P θ₀ upper w_word ε R q z y u q a_i m_i -
        B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u q)
          (Complex.log q) (Complex.log q)‖ ≤
        (A_ch ^ L * (M_rad_top + (L : ℝ) * B_ch)) *
          δ_step * ‖q‖ ^ (wordDecayExp w_word a_i m_i) := by
  intro θ₀ y B N_1 N_L M_anc C_split Pow_2 A_rad B_rad M_rad_top Pow_2c A_ch B_ch
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hR_pos : 0 < R := by linarith only [hq3, hqR]
  have hδ_nn : 0 ≤ δ_step := le_trans (by positivity) hδ_J
  have hJ0 : wordBaseOrder w_word ≤ J := hJ0_min.trans (min_le_right _ _)
  have hrad := inner_truncation_radial_bound P hc' hcc Pc C upper w_word
    hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hlb hlr hq hqR hcap_R0 hw hu
    (by linarith only [hq_pos]) hqR hJ0_min hmax_R
    (hJ_q.trans (mul_le_mul_of_nonneg_right (by linarith only [hp_pos]) hq_pos.le))
    hδ_anc hδ_J
  let q₀ := residualInnerModulus T θ₀ q R
  let R₀ := residualOuterModulus θ₀ R
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq hqR
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  obtain ⟨hU_open, hs_U, hstar_U, _, _⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
  have ha_ker : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
      (innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (passagePrincipalPolygon T.geometry upper q₀ R₀) :=
    fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq hadm
      hcap_R0 hw hu (w_word r_idx)
  have hR_facts := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
    (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)
  let Y := innerWordMatrix P θ₀ upper w_word ε R q z y u
  have hY_eq : ∀ w', Y w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀ R₀)
      (lateralApex upper * (q₀ : ℂ)) (R : ℂ)
      (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
      (innerAnchorMatrix P w_word R q z y u ε) w' :=
    fun w' => by dsimp only [Y, q₀, R₀]; unfold innerWordMatrix; simp [hR_pos]
  let ζ_ch : ℝ → ℂ := fun t => (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ))
  have hstep : ∀ k_dist : ℕ, ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i → m_i.val - a_i.val = k_dist →
      ∀ s ∈ Icc (0 : ℝ) 1,
        ‖Y (ζ_ch s) a_i m_i -
          B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u (ζ_ch s))
            (Complex.log (ζ_ch s)) (Complex.log q)‖ ≤
          (A_ch ^ k_dist * (M_rad_top + (k_dist : ℝ) * B_ch)) *
            δ_step * ‖ζ_ch s‖ ^ (wordDecayExp w_word a_i m_i) := by
    intro k_dist
    induction k_dist with
    | zero =>
        intro a_i m_i _ hdist s hs
        have haeq : a_i = m_i := Fin.ext (by omega)
        subst haeq
        have hsf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
          (Or.inr ⟨s, hs, rfl⟩)
        have hu_tri := superdiagODESolve_unitUpperTriangular hU_open hs_U hstar_U hR_facts.2.2.1
          ha_ker (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1
          (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).2 hsf.2.2.1
        have hJ1 : 1 ≤ J := (by unfold wordBaseOrder; omega : 1 ≤ wordBaseOrder w_word).trans hJ0
        rw [hY_eq, hu_tri.1 a_i,
          truncation_diag_eq_one B (Nat.le_of_lt_succ a_i.isLt) hJ1 _ _ _, sub_self, norm_zero]
        have hM_nn : 0 ≤ M_rad_top := by
          dsimp [M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
        exact mul_nonneg (mul_nonneg hM_nn hδ_nn) (Real.rpow_nonneg (norm_nonneg _) _)
    | succ k_dist ih =>
        intro a_i m_i _ hdist s hs
        have ham_lt : a_i < m_i := by change a_i.val < m_i.val; omega
        let a' : Fin (L + 1) := ⟨a_i.val + 1, by omega⟩
        have ha'_le : a' ≤ m_i := by change a_i.val + 1 ≤ m_i.val; omega
        have ha'_dist : m_i.val - a'.val = k_dist := by
          change m_i.val - (a_i.val + 1) = k_dist; omega
        let M_prev : ℝ := A_ch ^ k_dist * (M_rad_top + (k_dist : ℝ) * B_ch)
        have hMprev_nn : 0 ≤ M_prev := by
          dsimp [M_prev, A_ch, B_ch, Pow_2c, M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]
          positivity
        let E : ℂ → ℂ := fun w' => Y w' a_i m_i -
          B.truncation a_i.val m_i.val J
            (additiveBFormalArguments T.geometry S upper q₀ R₀
              ((q / 2, w', residualInnerAmplitudes S q z y), u))
            (T.geometry.logarithm upper q₀ R₀ w') (Complex.log q)
        let M_der : ℝ := C_lb * M_prev + F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) +
          K_tot ^ 2 * (7 : ℝ) ^ L * C_split
        have hMder_nn : 0 ≤ M_der := by dsimp [M_der, C_split]; positivity
        obtain ⟨habs_deg, hp_le4, _⟩ := wordDecayExp_facts w_word a_i m_i
        let p_am : ℝ := wordDecayExp w_word a_i m_i
        have h2pow_c : (2 : ℝ) ^ (2 - p_am) ≤ Pow_2c := by
          have hexp_le : 2 - p_am ≤
              ((wordBaseShift w_word + wordAbsDegreeBound w_word + 2 : ℕ) : ℝ) := by
            dsimp [p_am]; unfold wordDecayExp
            have hlo := (abs_le.mp habs_deg).1
            push_cast; linarith only [hlo]
          calc (2 : ℝ) ^ (2 - p_am)
              ≤ (2 : ℝ) ^ ((wordBaseShift w_word + wordAbsDegreeBound w_word + 2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = Pow_2c := Real.rpow_natCast 2 _
        have ht_der_bd : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivAt E (deriv E (ζ_ch t)) (ζ_ch t) ∧
            ‖deriv E (ζ_ch t)‖ ≤
              (M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1) := by
          intro t ht
          have htf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
            (Or.inr ⟨t, ht, rfl⟩)
          have hJζ : (J : ℝ) ≤ p_cut * ‖ζ_ch t‖ :=
            hJ_q.trans (by
              have hm := mul_le_mul_of_nonneg_left htf.2.1.2.1 hp_pos.le
              linarith only [hm])
          have hY_t : HasDerivAt (fun w' => Y w' a_i m_i)
              ((superdiagMatrix (fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx))
                (ζ_ch t) * Y (ζ_ch t)) a_i m_i) (ζ_ch t) := by
            have hd := superdiagODESolve_hasDerivAt hU_open hs_U hstar_U hR_facts.2.2.1 ha_ker
              (innerAnchorMatrix P w_word R q z y u ε) htf.2.2.1 a_i m_i
            exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY_eq])).congr_deriv
              (by rw [hY_eq])
          have hnext_t : ‖Y (ζ_ch t) a' m_i -
              B.truncation a'.val m_i.val J
                (additiveBFormalArguments T.geometry S upper q₀ R₀
                  ((q / 2, ζ_ch t, residualInnerAmplitudes S q z y), u))
                (T.geometry.logarithm upper q₀ R₀ (ζ_ch t)) (Complex.log q)‖ ≤
              M_prev * δ_step * ‖ζ_ch t‖ ^ (wordDecayExp w_word a' m_i) := by
            rw [htf.2.2.2.2.1, htf.2.2.2.2.2.1]
            exact ih a' m_i ha'_le ha'_dist t ht
          obtain ⟨d', hd'_der, hd'_bd⟩ := inner_truncation_deriv_bound P upper w_word a_i m_i ham_lt
            hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hMprev_nn hδ_J
            htf.1.2.2.1 htf.1.2.2.2 (by linarith only [htf.2.1.1]) htf.2.2.2.2.2.2.2.2
            htf.2.2.2.2.1 (Or.inl (Or.inl htf.2.2.1.1)) htf.2.2.2.2.2.2.1
            (by rw [htf.2.2.2.2.2.1]; exact htf.2.2.2.2.2.2.2.1.1)
            (by rw [htf.2.2.2.2.2.1]; exact htf.2.2.2.2.2.2.2.1.2)
            (fun e => hlb e q₀ R₀ (q / 2) (ζ_ch t) (residualInnerSlowArguments S q z y u)
              htf.1.2.2.1 htf.1.2.2.2 htf.2.2.2.2.2.2.1)
            (fun e hJ1 hJc => hlr e q₀ R₀ (q / 2) (ζ_ch t) (residualInnerSlowArguments S q z y u) J
              htf.1.2.2.1 htf.1.2.2.2 hJ1 hJc htf.2.2.2.2.2.2.1)
            hJ0 hJζ hY_t hnext_t
          have hrp_le : ‖ζ_ch t‖ ^ (p_am - 1) ≤ (2 : ℝ) ^ (1 - p_am) * ‖q‖ ^ (p_am - 1) := by
            have h1 := rpow_antitone_of_nonpos (p := p_am - 1) (half_pos hq_pos) htf.2.1.2.1
              (by dsimp [p_am]; linarith only [hp_le4])
            have h2 : (‖q‖ / 2) ^ (p_am - 1) = (2 : ℝ) ^ (1 - p_am) * ‖q‖ ^ (p_am - 1) := by
              rw [Real.div_rpow hq_pos.le zero_le_two, div_eq_mul_inv,
                ← Real.rpow_neg zero_le_two, show -(p_am - 1) = 1 - p_am by ring, mul_comm]
            exact h1.trans_eq h2
          have hd_le : ‖d'‖ ≤ (M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1) := by
            calc ‖d'‖ ≤ (M_der * δ_step) * ((2 : ℝ) ^ (1 - p_am) * ‖q‖ ^ (p_am - 1)) :=
                  hd'_bd.trans (mul_le_mul_of_nonneg_left hrp_le (mul_nonneg hMder_nn hδ_nn))
              _ = (M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1) := by ring
          have hdeq : deriv E (ζ_ch t) = d' := hd'_der.deriv
          exact ⟨by rwa [hdeq], by rwa [hdeq]⟩
        have hE0 : ‖E (‖q‖ : ℂ)‖ ≤ M_rad_top * δ_step * ‖q‖ ^ p_am := by
          have hf0 := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
            (Or.inl ⟨‖q‖, by linarith only [hq_pos], hqR.le, rfl⟩)
          dsimp only [E]
          rw [hf0.2.2.2.2.1, hf0.2.2.2.2.2.1]
          have h1 := hrad a_i m_i ham_lt.le
          have hArad_1 : 1 ≤ A_rad := by
            have hnn : 0 ≤ Pow_2 * C_lb := by dsimp [Pow_2]; positivity
            dsimp [A_rad]; linarith only [hnn]
          have hBrad_nn : 0 ≤ B_rad := by dsimp [B_rad, Pow_2, M_anc, C_split]; positivity
          have hcoef : A_rad ^ (m_i.val - a_i.val) *
              (M_anc + ((m_i.val - a_i.val : ℕ) : ℝ) * B_rad) ≤ M_rad_top := by
            have hleL : ((m_i.val - a_i.val : ℕ) : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast (by omega : m_i.val - a_i.val ≤ L)
            dsimp only [M_rad_top]
            exact mul_le_mul (pow_le_pow_right₀ hArad_1 (by omega))
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hleL hBrad_nn))
              (add_nonneg (by dsimp [M_anc, C_split]; positivity)
                (mul_nonneg (Nat.cast_nonneg _) hBrad_nn))
              (one_le_pow₀ hArad_1 |> le_trans zero_le_one)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef hδ_nn) (Real.rpow_nonneg hq_pos.le _))
        have hseg_q := segment_quadrature_bound_on_segment (z₀ := (‖q‖ : ℂ)) (z₁ := q)
          (E := E) (E' := deriv E)
          (by positivity : 0 ≤ (M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1))
          (fun t ht => (ht_der_bd t ht).1) (fun t ht => (ht_der_bd t ht).2) s hs
        have hlen : ‖q - (‖q‖ : ℂ)‖ ≤ 2 * ‖q‖ := by
          have h1 := norm_sub_le q (‖q‖ : ℂ)
          have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
          linarith only [h1, hqn]
        have hstep_len : ((M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1)) *
            ‖q - (‖q‖ : ℂ)‖ ≤ (Pow_2c * M_der) * δ_step * ‖q‖ ^ p_am := by
          have h2_comb : (2 : ℝ) ^ (1 - p_am) * 2 = (2 : ℝ) ^ (2 - p_am) := by
            calc (2 : ℝ) ^ (1 - p_am) * 2
                = (2 : ℝ) ^ (1 - p_am) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (1 - p_am + 1) := (Real.rpow_add two_pos _ _).symm
              _ = (2 : ℝ) ^ (2 - p_am) := by congr 1; ring
          have hq_comb : ‖q‖ ^ (p_am - 1) * ‖q‖ = ‖q‖ ^ p_am := by
            calc ‖q‖ ^ (p_am - 1) * ‖q‖
                = ‖q‖ ^ (p_am - 1) * ‖q‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = ‖q‖ ^ (p_am - 1 + 1) := (Real.rpow_add hq_pos _ _).symm
              _ = ‖q‖ ^ p_am := by congr 1; ring
          calc ((M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1)) * ‖q - (‖q‖ : ℂ)‖
              ≤ ((M_der * δ_step * (2 : ℝ) ^ (1 - p_am)) * ‖q‖ ^ (p_am - 1)) * (2 * ‖q‖) :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = M_der * δ_step * ((2 : ℝ) ^ (1 - p_am) * 2) * (‖q‖ ^ (p_am - 1) * ‖q‖) := by ring
            _ = M_der * δ_step * (2 : ℝ) ^ (2 - p_am) * ‖q‖ ^ p_am := by rw [h2_comb, hq_comb]
            _ ≤ M_der * δ_step * Pow_2c * ‖q‖ ^ p_am :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2pow_c (mul_nonneg hMder_nn hδ_nn))
                  (Real.rpow_nonneg hq_pos.le _)
            _ = (Pow_2c * M_der) * δ_step * ‖q‖ ^ p_am := by ring
        have hsf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu
          (Or.inr ⟨s, hs, rfl⟩)
        have harc := inner_arc_segment_geometry T.geometry upper hθ3 hα_tilt hq
          hadm.1 hadm.2.1.le hadm.2.2.1.le hadm.2.2.2 s hs
        have hζs_pos : 0 < ‖ζ_ch s‖ := by linarith only [hsf.2.1.1]
        have hqp_le_ζp : ‖q‖ ^ p_am ≤ ‖ζ_ch s‖ ^ p_am :=
          rpow_antitone_of_nonpos hζs_pos harc.2.2.1 (by dsimp [p_am]; linarith only [hp_le4])
        have hEs_eq : ‖Y (ζ_ch s) a_i m_i -
            B.truncation a_i.val m_i.val J (innerFormalArgsAt S q z y u (ζ_ch s))
              (Complex.log (ζ_ch s)) (Complex.log q)‖ = ‖E (ζ_ch s)‖ := by
          dsimp only [E]
          rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1]
        rw [hEs_eq]
        have hAch_1 : 1 ≤ A_ch := by
          have hnn : 0 ≤ Pow_2c * C_lb := by dsimp [Pow_2c]; positivity
          dsimp [A_ch]; linarith only [hnn]
        have hBch_nn : 0 ≤ B_ch := by
          dsimp [B_ch, Pow_2c, M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity
        have hcoef_le : M_rad_top + Pow_2c * M_der ≤
            A_ch ^ (k_dist + 1) * (M_rad_top + ((k_dist + 1 : ℕ) : ℝ) * B_ch) := by
          have h1 : M_rad_top + Pow_2c * M_der = (Pow_2c * C_lb) * M_prev + B_ch := by
            dsimp only [M_der, B_ch]; ring
          have h2 : (Pow_2c * C_lb) * M_prev ≤ A_ch * M_prev :=
            mul_le_mul_of_nonneg_right (by dsimp [A_ch]; linarith) hMprev_nn
          have h3 : B_ch ≤ A_ch ^ (k_dist + 1) * B_ch :=
            le_mul_of_one_le_left hBch_nn (one_le_pow₀ hAch_1)
          have h4 : A_ch * M_prev + A_ch ^ (k_dist + 1) * B_ch =
              A_ch ^ (k_dist + 1) * (M_rad_top + ((k_dist + 1 : ℕ) : ℝ) * B_ch) := by
            dsimp only [M_prev]; rw [pow_succ']; push_cast; ring
          linarith only [h1, h2, h3, h4]
        calc ‖E (ζ_ch s)‖
            ≤ (M_rad_top + Pow_2c * M_der) * δ_step * ‖q‖ ^ p_am := by
              linarith only [hseg_q, hE0, hstep_len, show M_rad_top * δ_step * ‖q‖ ^ p_am +
                (Pow_2c * M_der) * δ_step * ‖q‖ ^ p_am =
                (M_rad_top + Pow_2c * M_der) * δ_step * ‖q‖ ^ p_am by ring]
          _ ≤ (A_ch ^ (k_dist + 1) * (M_rad_top + ((k_dist + 1 : ℕ) : ℝ) * B_ch)) *
                δ_step * ‖ζ_ch s‖ ^ p_am :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le hδ_nn) hqp_le_ζp
                (Real.rpow_nonneg hq_pos.le _) (by positivity)
  intro a_i m_i ham
  have h1 := hstep (m_i.val - a_i.val) a_i m_i ham rfl 1 ⟨zero_le_one, le_rfl⟩
  have hζ1 : ζ_ch 1 = q := by dsimp [ζ_ch]; ring
  rw [hζ1] at h1
  have hAch_1 : 1 ≤ A_ch := by
    have hnn : 0 ≤ Pow_2c * C_lb := by dsimp [Pow_2c]; positivity
    dsimp [A_ch]; linarith only [hnn]
  have hBch_nn : 0 ≤ B_ch := by
    dsimp [B_ch, Pow_2c, M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity
  have hMrad_nn : 0 ≤ M_rad_top := by
    dsimp [M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity
  have hcoef : A_ch ^ (m_i.val - a_i.val) * (M_rad_top + ((m_i.val - a_i.val : ℕ) : ℝ) * B_ch) ≤
      A_ch ^ L * (M_rad_top + (L : ℝ) * B_ch) := by
    have hleL : ((m_i.val - a_i.val : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by omega : m_i.val - a_i.val ≤ L)
    exact mul_le_mul (pow_le_pow_right₀ hAch_1 (by omega))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hleL hBch_nn))
      (add_nonneg hMrad_nn (mul_nonneg (Nat.cast_nonneg _) hBch_nn))
      (zero_le_one.trans (one_le_pow₀ hAch_1))
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ_nn)
    (Real.rpow_nonneg hq_pos.le _))

private lemma rescaled_truncation_at_q_eq_formal_sum
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    {n L : ℕ} (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1))
    {q z : ℂ} (hq_ne : q ≠ 0) (w : ComplexSpace a) (u : ℂ) (J : ℕ) :
    Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q) *
      (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation i.val m.val J
        (innerFormalArgsAt S q z (additiveBComplexBounded C w) u q)
        (Complex.log q) (Complex.log q) =
      ∑ k ∈ Finset.range J, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k := by
  have heval0 : ∀ p : Polynomial ℂ, p.eval 0 = p.coeff 0 := fun p => by
    rw [Polynomial.eval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_self _),
      Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _)]
  unfold FormalSlowPrimitives.truncation wordInnerFormal
  have hdeg_eq : (A.formal.series (wordEntries w_word) (wordDegrees w_word)).degree =
      wordDegrees w_word := rfl
  have hexp0 : -((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q +
      ((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q = 0 := by ring
  rw [hdeg_eq, ← mul_assoc, ← Complex.exp_add, hexp0, Complex.exp_zero, one_mul,
    sub_self, innerFormalArgsAt_self]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.exp_neg, Complex.exp_log hq_ne, heval0, mul_comm]

theorem wordInner_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤
      let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
      let K_tot := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
      min (c_all / 2) (1 / (16 * K_tot))) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    let B := P.formal L (wordEntries w_word) (wordDegrees w_word)
    ∃ G_gev : ℝ, 1 ≤ G_gev ∧ B.constant ≤ G_gev ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
        InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        u ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2) →
          ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u‖ ≤ G_gev := by
  intro d r θ₀ α₀ room B
  let C_lb := Classical.choose (exists_wordLateralBounds P upper w_word)
  let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
  let K_tot := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
  let F_max := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  have hlat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  rcases hlat with ⟨hC1, hc_pos, hK1, hF1, hKA, hKB, hlb, hlr⟩
  let p_cut : ℝ := min (c_all / 2) (1 / (16 * K_tot))
  have hp_pos : 0 < p_cut := lt_min (half_pos hc_pos) (by positivity)
  have hp_c : p_cut ≤ c_all := (min_le_left _ _).trans (half_le_self hc_pos.le)
  have hpK : 2 * p_cut * K_tot ≤ 1 / 8 := by
    have h1 : p_cut ≤ 1 / (16 * K_tot) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hK1)
    have hK_ne : K_tot ≠ 0 := (lt_of_lt_of_le zero_lt_one hK1).ne'
    have hdiv : 1 / (16 * K_tot) * K_tot = 1 / 16 := by field_simp [hK_ne]
    linarith only [hm, hdiv]
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
    linarith only [hpK, hm]
  have hε_p : ε ≤ p_cut := hε_le
  let D_abs := wordAbsDegreeBound w_word
  let J₀ := wordBaseOrder w_word
  let S_0 : ℝ := 2 * (J₀ : ℝ) / p_cut + 4
  let R_cut : ℝ := max ((J₀ : ℝ) / ε + 2) (S_0 + 2)
  have hS0_ge4 : 4 ≤ S_0 := by
    have hnn : 0 ≤ 2 * (J₀ : ℝ) / p_cut := by positivity
    dsimp [S_0]; linarith only [hnn]
  have hRcut_ge4 : 4 ≤ R_cut := (by linarith only [hS0_ge4] : 4 ≤ S_0 + 2).trans (le_max_right _ _)
  let N_1 := wordBaseShift w_word + L + 1
  let N_L := wordBaseShift w_word + L
  let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
  let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
  let Pow_2 := (2 : ℝ) ^ (wordBaseShift w_word + D_abs)
  let A_rad := 1 + Pow_2 * C_lb
  let B_rad := Pow_2 * M_anc + Pow_2 *
    (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
  let M_rad_top := A_rad ^ L * (M_anc + (L : ℝ) * B_rad)
  let Pow_2c := (2 : ℝ) ^ (wordBaseShift w_word + D_abs + 2)
  let A_ch := 1 + Pow_2c * C_lb
  let B_ch := M_rad_top + Pow_2c *
    (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
  let M_q_top := A_ch ^ L * (M_rad_top + (L : ℝ) * B_ch)
  let δ₀_A : ℝ := max 1 ((2 * K_tot * (7 : ℝ) ^ L) * (1 + R_cut) ^ (D_abs + L))
  let B_seg_A : ℝ := 2 * (2 * R_cut) + 1
  let G_A : ℝ := (2 * R_cut + 1) ^ D_abs *
    ((3 * B_seg_A * (C_lb * B_seg_A ^ D_abs)) ^ L * δ₀_A)
  let G_B : ℝ := M_q_top + 2 * K_tot
  let δ₀_C : ℝ := max 1 (M_rad_top + (2 * K_tot * (7 : ℝ) ^ L) * S_0 ^ (D_abs + L))
  let B_seg_C : ℝ := 2 * S_0 + 1
  let G_C : ℝ := S_0 ^ D_abs * ((3 * B_seg_C * (C_lb * B_seg_C ^ D_abs)) ^ L * δ₀_C)
  let G_gev : ℝ := max K_tot (max G_A (max G_B G_C))
  have hK_G : K_tot ≤ G_gev := le_max_left _ _
  refine ⟨G_gev, hK1.trans hK_G, hKB.trans hK_G, ?_⟩
  intro R q z w u hv hw hu
  rcases hv with ⟨hq, hqR, hz, hcap⟩
  have hcap_R0 := domR_cap_R0 S hq hz hcap
  have hu' : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq1 : 1 ≤ ‖q‖ := by linarith only [hq3]
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hR1 : 1 ≤ R := by linarith only [hq3, hqR]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let y := additiveBComplexBounded C w
  have hexp_neg_deg : ‖Complex.exp
      (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q)‖ =
      ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) := by
    have h := norm_exp_rat_mul_log_eq_rpow
      (-(slowWordDegree (wordDegrees w_word) i.val m.val)) hq_pos
    simpa only [Rat.cast_neg, neg_mul] using h
  have habs_neg_deg : |-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)| ≤
      (D_abs : ℝ) := by
    rw [abs_neg]; exact (wordDecayExp_facts w_word i m).1
  have hJanc_p : ∀ j : ℕ, 1 ≤ j → j < max 1 ⌊ε * R⌋₊ → (j : ℝ) ≤ p_cut * ‖(R : ℂ)‖ := by
    intro j hj1 hj_lt
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    rw [hR_norm]
    rcases max_choice 1 ⌊ε * R⌋₊ with hm | hm
    · rw [hm] at hj_lt; omega
    · rw [hm] at hj_lt
      calc (j : ℝ) ≤ (⌊ε * R⌋₊ : ℝ) := by exact_mod_cast hj_lt.le
        _ ≤ ε * R := Nat.floor_le (by positivity)
        _ ≤ p_cut * R := mul_le_mul_of_nonneg_right hε_p hR_pos.le
  by_cases hR_le : R ≤ R_cut
  · -- Subcase A: R ≤ R_cut
    have hRf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
      (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hinit_A : ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
        ‖innerWordMatrix P θ₀ upper w_word ε R q z y u (R : ℂ) a_i m_i‖ ≤ δ₀_A := by
      intro a_i m_i ham
      have hbase : innerWordMatrix P θ₀ upper w_word ε R q z y u (R : ℂ) a_i m_i =
          innerAnchorMatrix P w_word R q z y u ε a_i m_i := by
        unfold innerWordMatrix; simp [hR_pos, superdiagODESolve_eval_base]
      rw [hbase]
      by_cases haeq : a_i = m_i
      · subst haeq; rw [(innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1 a_i, norm_one]
        exact le_max_left 1 _
      · have ham_lt : a_i < m_i := lt_of_le_of_ne ham haeq
        have hnlt : ¬ (m_i < a_i) := not_lt.mpr ham
        have hanc_eq : innerAnchorMatrix P w_word R q z y u ε a_i m_i =
            B.truncation a_i.val m_i.val (max 1 ⌊ε * R⌋₊) (innerFormalArgsAt S q z y u (R : ℂ))
              (Complex.log (R : ℂ)) (Complex.log q) := by
          unfold innerAnchorMatrix; simp [haeq, hnlt, B]
        rw [hanc_eq]
        exact (truncation_poly_bound P w_word a_i m_i ham hK1 hKB hpK1
          (by rw [hR_norm]; exact hR1) (by rw [hR_norm]; linarith only [hR_le])
          hRf.2.2.2.2.2.2.2.2 hRf.2.2.2.2.2.2.2.1.1 hRf.2.2.2.2.2.2.2.1.2 hJanc_p).trans
          (le_max_right 1 _)
    have hYq := innerWordMatrix_twoSeg_bound P hc' hcc Pc C upper w_word hC1 hlb hq hqR hcap_R0
      hw hu' hqR (by linarith only [hR_pos]) (le_max_left 1 _) hinit_A
      q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩) i m him.le
    have hBseg_le : 2 * max R ‖q‖ + 1 ≤ B_seg_A := by
      have hm : max R ‖q‖ ≤ 2 * R_cut := max_le (by linarith only [hR_le, hRcut_ge4])
        (by linarith only [hqR, hR_le])
      dsimp [B_seg_A]; linarith only [hm]
    have hYq' : ‖innerWordMatrix P θ₀ upper w_word ε R q z y u q i m‖ ≤
        (3 * B_seg_A * (C_lb * B_seg_A ^ D_abs)) ^ L * δ₀_A := by
      refine hYq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ L)
        (zero_le_one.trans (le_max_left 1 _)))
      have hm1 : C_lb * (2 * max R ‖q‖ + 1) ^ D_abs ≤ C_lb * B_seg_A ^ D_abs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBseg_le D_abs)
          (zero_le_one.trans hC1)
      exact mul_le_mul (by linarith only [hBseg_le]) hm1 (by positivity) (by positivity)
    have hqn_le : ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) ≤
        (2 * R_cut + 1) ^ D_abs :=
      rpow_le_pow_of_one_le hq1 (by linarith only [hqR, hR_le]) habs_neg_deg
    unfold wordInnerVal
    rw [norm_mul, hexp_neg_deg]
    exact (mul_le_mul hqn_le hYq' (norm_nonneg _) (by positivity)).trans
      ((le_max_left G_A _).trans (le_max_right K_tot _))
  · -- R > R_cut: common J₀ vs ε * R facts
    have hR_gt : R_cut < R := not_le.mp hR_le
    have hJ0_1 : 1 ≤ J₀ := by unfold J₀ wordBaseOrder; omega
    have hJ0_εR : (J₀ : ℝ) ≤ ε * R := by
      have h1 : (J₀ : ℝ) / ε < R := lt_of_lt_of_le (by linarith : (J₀ : ℝ) / ε < (J₀ : ℝ) / ε + 2)
        ((le_max_left _ _).trans hR_gt.le)
      have h2 := ((div_lt_iff₀ hε_pos).mp h1).le
      linarith only [h2]
    have hJ0_fl : J₀ ≤ ⌊ε * R⌋₊ := Nat.le_floor hJ0_εR
    have hJ0_anc : J₀ ≤ max 1 ⌊ε * R⌋₊ := hJ0_fl.trans (le_max_right 1 _)
    have hmin_eq : min (max 1 ⌊ε * R⌋₊) J₀ = J₀ := min_eq_right hJ0_anc
    have hmax_R : ((max (max 1 ⌊ε * R⌋₊) J₀ : ℕ) : ℝ) ≤ p_cut * R := by
      rw [max_eq_left hJ0_anc, max_eq_right (hJ0_1.trans hJ0_fl)]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
    by_cases hq_big : S_0 ≤ ‖q‖
    · -- Subcase B: R > R_cut ∧ S_0 ≤ ‖q‖
      have hJ0_q : (J₀ : ℝ) ≤ (p_cut / 2) * ‖q‖ := by
        have h1 : 2 * (J₀ : ℝ) / p_cut ≤ S_0 := by dsimp [S_0]; linarith
        have h2 := (div_le_iff₀ hp_pos).mp (h1.trans hq_big)
        linarith only [h2]
      have hatq := inner_truncation_at_q_bound P hc' hcc Pc C upper w_word
        hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hlb hlr hq hqR hcap_R0 hw hu'
        (by rw [hmin_eq]) hmax_R hJ0_q
        (pow_le_one₀ (by norm_num) (by norm_num)) (pow_le_one₀ (by norm_num) (by norm_num))
        i m him.le
      have hdiff : ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
          ∑ k ∈ Finset.range J₀, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤ M_q_top := by
        rw [← rescaled_truncation_at_q_eq_formal_sum P C w_word i m hq_ne w u J₀]
        unfold wordInnerVal
        rw [← mul_sub, norm_mul, hexp_neg_deg]
        calc ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) * _
            ≤ ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) *
                (M_q_top * 1 * ‖q‖ ^ (wordDecayExp w_word i m)) :=
              mul_le_mul_of_nonneg_left hatq (by positivity)
          _ = M_q_top * (‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) *
                ‖q‖ ^ (wordDecayExp w_word i m)) := by ring
          _ = M_q_top * ‖q‖ ^ (-(wordBaseShift w_word : ℝ)) := by
              rw [← Real.rpow_add hq_pos]
              congr 2; unfold wordDecayExp; ring
          _ ≤ M_q_top * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by
                dsimp [M_q_top, A_ch, B_ch, Pow_2c, M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]
                positivity)
              calc ‖q‖ ^ (-(wordBaseShift w_word : ℝ))
                  ≤ ‖q‖ ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hq1 (neg_nonpos.mpr (Nat.cast_nonneg _))
                _ = 1 := Real.rpow_zero _
          _ = M_q_top := mul_one _
      have hz_8r : ‖z‖ < 8 * r :=
        hz.trans_le (by linarith [additiveBChargeRadius_ge_sixteen d])
      have hsum_bd : ‖∑ k ∈ Finset.range J₀, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤
          2 * K_tot := by
        have hterm : ∀ k ∈ Finset.range J₀,
            ‖wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤ K_tot * (1 / 2 : ℝ) ^ k := by
          intro k hk
          have hk_lt : k < J₀ := Finset.mem_range.mp hk
          have hfb := wordInnerFormal_bound P hc' hcc C w_word i m him hKB k hz_8r hw hu
          have hk_fac : K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
            have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
            have hkq : (k : ℝ) / ‖q‖ ≤ p_cut := (div_le_iff₀ hq_pos).mpr
              (((by exact_mod_cast hk_lt.le : (k : ℝ) ≤ (J₀ : ℝ)).trans hJ0_q).trans
                (mul_le_mul_of_nonneg_right (by linarith only [hp_pos]) hq_pos.le))
            have hm := mul_le_mul_of_nonneg_left hkq (zero_le_one.trans hK1)
            have h1 : K_tot * ((k : ℝ) / ‖q‖) ≤ 1 / 2 := by linarith only [hm, hpK1]
            calc K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹
                ≤ K_tot ^ k * (k : ℝ) ^ k * (‖q‖ ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hK1) k))
                    (by positivity)
              _ = (K_tot * ((k : ℝ) / ‖q‖)) ^ k := by
                  rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
              _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          rw [pow_succ'] at hfb
          rw [norm_mul, norm_pow, norm_inv, inv_pow]
          calc ‖wordInnerFormal P C w_word i m k z w u‖ * (‖q‖ ^ k)⁻¹
              ≤ (K_tot * K_tot ^ k * (k.factorial : ℝ)) * (‖q‖ ^ k)⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith only [hfb]) (by positivity)
            _ = K_tot * (K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹) := by ring
            _ ≤ K_tot * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hk_fac (zero_le_one.trans hK1)
        calc _ ≤ ∑ k ∈ Finset.range J₀, K_tot * (1 / 2 : ℝ) ^ k :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = K_tot * ∑ k ∈ Finset.range J₀, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ K_tot * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two_inner J₀)
              (zero_le_one.trans hK1)
          _ = 2 * K_tot := by ring
      have htri : ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u‖ ≤ G_B := by
        have h1 := norm_add_le
          (wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
            ∑ k ∈ Finset.range J₀, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k)
          (∑ k ∈ Finset.range J₀, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k)
        rw [sub_add_cancel] at h1
        dsimp [G_B]; linarith only [h1, hdiff, hsum_bd]
      exact htri.trans (((le_max_left G_B G_C).trans (le_max_right G_A _)).trans
        (le_max_right K_tot _))
    · -- Subcase C: R > R_cut ∧ ‖q‖ < S_0
      have hq_S0 : ‖q‖ < S_0 := not_le.mp hq_big
      have hS0_R : S_0 < R := lt_of_lt_of_le (by linarith : S_0 < S_0 + 2)
        ((le_max_right _ _).trans hR_gt.le)
      have hJ0_S0 : (J₀ : ℝ) ≤ p_cut * S_0 := by
        have h1 : (J₀ : ℝ) / p_cut ≤ S_0 := by
          have hnn : 0 ≤ (J₀ : ℝ) / p_cut := by positivity
          dsimp [S_0]; rw [mul_div_assoc]; linarith only [hnn]
        have h2 := (div_le_iff₀ hp_pos).mp h1
        linarith only [h2]
      have hrad_S0 := inner_truncation_radial_bound P hc' hcc Pc C upper w_word
        hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hlb hlr hq hqR hcap_R0 hw hu'
        (by linarith only [hq_S0, hS0_ge4]) (by linarith only [hS0_R, hR_pos])
        (by rw [hmin_eq]) hmax_R hJ0_S0
        (pow_le_one₀ (by norm_num) (by norm_num)) (pow_le_one₀ (by norm_num) (by norm_num))
      have hS0f := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
        (Or.inl ⟨S_0, by linarith only [hq_S0, hS0_ge4], by linarith only [hS0_R, hR_pos], rfl⟩)
      have hS0_norm : ‖(S_0 : ℂ)‖ = S_0 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hS0_ge4])]
      have hinit_C : ∀ a_i m_i : Fin (L + 1), a_i ≤ m_i →
          ‖innerWordMatrix P θ₀ upper w_word ε R q z y u (S_0 : ℂ) a_i m_i‖ ≤ δ₀_C := by
        intro a_i m_i ham
        have h1 := hrad_S0 a_i m_i ham
        have hArad_1 : 1 ≤ A_rad := by
          have hnn : 0 ≤ Pow_2 * C_lb := by dsimp [Pow_2]; positivity
          dsimp [A_rad]; linarith only [hnn]
        have hBrad_nn : 0 ≤ B_rad := by dsimp [B_rad, Pow_2, M_anc, C_split]; positivity
        have hcoef : A_rad ^ (m_i.val - a_i.val) *
            (M_anc + ((m_i.val - a_i.val : ℕ) : ℝ) * B_rad) ≤ M_rad_top := by
          have hleL : ((m_i.val - a_i.val : ℕ) : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast (by omega : m_i.val - a_i.val ≤ L)
          exact mul_le_mul (pow_le_pow_right₀ hArad_1 (by omega))
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hleL hBrad_nn))
            (add_nonneg (by dsimp [M_anc, C_split]; positivity)
              (mul_nonneg (Nat.cast_nonneg _) hBrad_nn))
            (zero_le_one.trans (one_le_pow₀ hArad_1))
        have hS0_rp : S_0 ^ (wordDecayExp w_word a_i m_i) ≤ 1 := by
          calc S_0 ^ (wordDecayExp w_word a_i m_i)
              ≤ S_0 ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hS0_ge4])
                  (by linarith only [(wordDecayExp_facts w_word a_i m_i).2.1])
            _ = 1 := Real.rpow_zero _
        have hdiff_S0 : ‖innerWordMatrix P θ₀ upper w_word ε R q z y u (S_0 : ℂ) a_i m_i -
            B.truncation a_i.val m_i.val J₀ (innerFormalArgsAt S q z y u (S_0 : ℂ))
              (Complex.log (S_0 : ℂ)) (Complex.log q)‖ ≤ M_rad_top := by
          calc _ ≤ M_rad_top * 1 * 1 :=
                h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcoef zero_le_one) hS0_rp
                  (Real.rpow_nonneg (by linarith only [hS0_ge4]) _)
                  (by dsimp [M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity))
            _ = M_rad_top := by ring
        have hT_S0 := truncation_poly_bound P w_word a_i m_i ham hK1 hKB hpK1
          (by rw [hS0_norm]; linarith only [hS0_ge4]) (by rw [hS0_norm])
          hS0f.2.2.2.2.2.2.2.2 hS0f.2.2.2.2.2.2.2.1.1 hS0f.2.2.2.2.2.2.2.1.2
          (fun j _ hj_lt => by
            rw [hS0_norm]
            exact (by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (J₀ : ℝ)).trans hJ0_S0)
        have htri := norm_add_le
          (innerWordMatrix P θ₀ upper w_word ε R q z y u (S_0 : ℂ) a_i m_i -
            B.truncation a_i.val m_i.val J₀ (innerFormalArgsAt S q z y u (S_0 : ℂ))
              (Complex.log (S_0 : ℂ)) (Complex.log q))
          (B.truncation a_i.val m_i.val J₀ (innerFormalArgsAt S q z y u (S_0 : ℂ))
            (Complex.log (S_0 : ℂ)) (Complex.log q))
        rw [sub_add_cancel] at htri
        exact (htri.trans (add_le_add hdiff_S0 hT_S0)).trans (le_max_right 1 _)
      have hYq := innerWordMatrix_twoSeg_bound P hc' hcc Pc C upper w_word hC1 hlb hq hqR hcap_R0
        hw hu' (by linarith only [hq_S0, hS0_ge4]) (by linarith only [hS0_R, hR_pos])
        (le_max_left 1 _) hinit_C q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩) i m him.le
      have hmax_S0 : max S_0 ‖q‖ = S_0 := max_eq_left hq_S0.le
      rw [hmax_S0] at hYq
      have hqn_le : ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) ≤
          S_0 ^ D_abs :=
        rpow_le_pow_of_one_le hq1 hq_S0.le habs_neg_deg
      unfold wordInnerVal
      rw [norm_mul, hexp_neg_deg]
      exact (mul_le_mul hqn_le hYq (norm_nonneg _) (by positivity)).trans
        (((le_max_right G_B G_C).trans (le_max_right G_A _)).trans (le_max_right K_tot _))

theorem wordInner_formal
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤
      let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
      let K_tot := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
      min (c_all / 2) (1 / (16 * K_tot))) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
        InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        u ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2) →
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
            ∑ k ∈ Finset.range J, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  intro d r θ₀ α₀ room
  let C_lb := Classical.choose (exists_wordLateralBounds P upper w_word)
  let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
  let K_tot := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
  let F_max := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  have hlat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  rcases hlat with ⟨hC1, hc_pos, hK1, hF1, hKA, hKB, hlb, hlr⟩
  let p_cut : ℝ := min (c_all / 2) (1 / (16 * K_tot))
  have hp_pos : 0 < p_cut := lt_min (half_pos hc_pos) (by positivity)
  have hp_c : p_cut ≤ c_all := (min_le_left _ _).trans (half_le_self hc_pos.le)
  have hpK : 2 * p_cut * K_tot ≤ 1 / 8 := by
    have h1 : p_cut ≤ 1 / (16 * K_tot) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hK1)
    have hK_ne : K_tot ≠ 0 := (lt_of_lt_of_le zero_lt_one hK1).ne'
    have hdiv : 1 / (16 * K_tot) * K_tot = 1 / 16 := by field_simp [hK_ne]
    linarith only [hm, hdiv]
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
    linarith only [hpK, hm]
  have hε_p : ε ≤ p_cut := hε_le
  obtain ⟨G_gev, hG1, _, hG_bd⟩ := wordInner_bound P hc' hcc Pc C upper w_word i m him hε_pos hε_le
  let proportion₀ : ℝ := min (ε / 4) (p_cut / 4)
  refine ⟨proportion₀, lt_min (by positivity) (by positivity), ?_⟩
  intro proportion hprop_pos hprop_le
  have hprop_ε : proportion ≤ ε / 4 := hprop_le.trans (min_le_left _ _)
  have hprop_p : proportion ≤ p_cut / 4 := hprop_le.trans (min_le_right _ _)
  let J₀ := wordBaseOrder w_word
  let Q_cut : ℝ := max (4 * (J₀ : ℝ) / proportion) 4
  have hQcut_pos : 0 < Q_cut := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let decay : ℝ := proportion * Real.log 2 / 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdec_pos : 0 < decay := by dsimp [decay]; positivity
  let D_abs := wordAbsDegreeBound w_word
  let N_1 := wordBaseShift w_word + L + 1
  let N_L := wordBaseShift w_word + L
  let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
  let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
  let Pow_2 := (2 : ℝ) ^ (wordBaseShift w_word + D_abs)
  let A_rad := 1 + Pow_2 * C_lb
  let B_rad := Pow_2 * M_anc + Pow_2 *
    (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
  let M_rad_top := A_rad ^ L * (M_anc + (L : ℝ) * B_rad)
  let Pow_2c := (2 : ℝ) ^ (wordBaseShift w_word + D_abs + 2)
  let A_ch := 1 + Pow_2c * C_lb
  let B_ch := M_rad_top + Pow_2c *
    (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
  let M_q_top := A_ch ^ L * (M_rad_top + (L : ℝ) * B_ch)
  let C_sm : ℝ := (G_gev + 2 * K_tot) * Real.exp (decay * Q_cut)
  let C_tot : ℝ := max 1 (max M_q_top C_sm)
  refine ⟨decay, C_tot, hdec_pos, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
  intro R q z w u hv hw hu J hJ_lo hJ_hi
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hv.1.1).trans_le (Complex.re_le_norm q)
  have hq1 : 1 ≤ ‖q‖ := by linarith only [hq3]
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hR_pos : 0 < R := by linarith only [hq3, hv.2.1]
  have hJ_pq : (J : ℝ) ≤ (p_cut / 2) * ‖q‖ :=
    hJ_hi.trans (mul_le_mul_of_nonneg_right (by linarith only [hprop_p, hp_pos]) hq_pos.le)
  by_cases hq_le : ‖q‖ ≤ Q_cut
  · -- Small ‖q‖ ≤ Q_cut: triangle inequality using wordInner_bound + wordInnerFormal_bound
    have hval_bd := hG_bd R q z w u hv hw hu
    have hz_8r : ‖z‖ < 8 * r :=
      hv.2.2.1.trans_le (by linarith [additiveBChargeRadius_ge_sixteen d])
    have hsum_bd : ‖∑ k ∈ Finset.range J, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤
        2 * K_tot := by
      have hterm : ∀ k ∈ Finset.range J,
          ‖wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖ ≤ K_tot * (1 / 2 : ℝ) ^ k := by
        intro k hk
        have hk_lt : k < J := Finset.mem_range.mp hk
        have hfb := wordInnerFormal_bound P hc' hcc C w_word i m him hKB k hz_8r hw hu
        have hk_fac : K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
          have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
          have hkq : (k : ℝ) / ‖q‖ ≤ p_cut := (div_le_iff₀ hq_pos).mpr
            (((by exact_mod_cast hk_lt.le : (k : ℝ) ≤ (J : ℝ)).trans hJ_pq).trans
              (mul_le_mul_of_nonneg_right (by linarith only [hp_pos]) hq_pos.le))
          have hm := mul_le_mul_of_nonneg_left hkq (zero_le_one.trans hK1)
          have h1 : K_tot * ((k : ℝ) / ‖q‖) ≤ 1 / 2 := by linarith only [hm, hpK1]
          calc K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹
              ≤ K_tot ^ k * (k : ℝ) ^ k * (‖q‖ ^ k)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hfac (pow_nonneg (zero_le_one.trans hK1) k))
                  (by positivity)
            _ = (K_tot * ((k : ℝ) / ‖q‖)) ^ k := by
                rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]; ring
            _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        rw [pow_succ'] at hfb
        rw [norm_mul, norm_pow, norm_inv, inv_pow]
        calc ‖wordInnerFormal P C w_word i m k z w u‖ * (‖q‖ ^ k)⁻¹
            ≤ (K_tot * K_tot ^ k * (k.factorial : ℝ)) * (‖q‖ ^ k)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith only [hfb]) (by positivity)
          _ = K_tot * (K_tot ^ k * (k.factorial : ℝ) * (‖q‖ ^ k)⁻¹) := by ring
          _ ≤ K_tot * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hk_fac (zero_le_one.trans hK1)
      calc _ ≤ ∑ k ∈ Finset.range J, K_tot * (1 / 2 : ℝ) ^ k :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = K_tot * ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ K_tot * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two_inner J)
            (zero_le_one.trans hK1)
        _ = 2 * K_tot := by ring
    have hexp_1 : 1 ≤ Real.exp (decay * Q_cut) * Real.exp (-(decay * ‖q‖)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have hm := mul_le_mul_of_nonneg_left hq_le hdec_pos.le
        linarith only [hm])
    calc ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
          ∑ k ∈ Finset.range J, wordInnerFormal P C w_word i m k z w u * q⁻¹ ^ k‖
        ≤ G_gev + 2 * K_tot := (norm_sub_le _ _).trans (add_le_add hval_bd hsum_bd)
      _ ≤ (G_gev + 2 * K_tot) * (Real.exp (decay * Q_cut) * Real.exp (-(decay * ‖q‖))) :=
          le_mul_of_one_le_right (by positivity) hexp_1
      _ = C_sm * Real.exp (-(decay * ‖q‖)) := by dsimp [C_sm]; ring
      _ ≤ C_tot * Real.exp (-(decay * ‖q‖)) :=
          mul_le_mul_of_nonneg_right
            ((le_max_right M_q_top C_sm).trans (le_max_right 1 _)) (Real.exp_pos _).le
  · -- Large ‖q‖ > Q_cut: inner_truncation_at_q_bound with δ_step = (1 / 2) ^ J uniformly in R
    have hq_gt : Q_cut < ‖q‖ := not_le.mp hq_le
    have hJ0_J : J₀ ≤ J := by
      have h1 : 4 * (J₀ : ℝ) / proportion < ‖q‖ :=
        lt_of_le_of_lt (le_max_left _ _) hq_gt
      have h2 := (div_lt_iff₀ hprop_pos).mp h1
      have hnn : (0 : ℝ) ≤ J₀ := by positivity
      have h3 : (J₀ : ℝ) ≤ (J : ℝ) := by linarith only [h2, hJ_lo, hnn]
      exact_mod_cast h3
    have hJ1 : 1 ≤ J := (by unfold J₀ wordBaseOrder; omega : 1 ≤ J₀).trans hJ0_J
    have hJ_εR : (J : ℝ) ≤ ε * R := by
      have hεR_pos : 0 < ε * R := mul_pos hε_pos hR_pos
      calc (J : ℝ) ≤ proportion * ‖q‖ := hJ_hi
        _ ≤ (ε / 4) * (2 * R) :=
            mul_le_mul hprop_ε hv.2.1.le hq_pos.le (by positivity)
        _ ≤ ε * R := by linarith only [hεR_pos]
    have hJ_fl : J ≤ ⌊ε * R⌋₊ := Nat.le_floor hJ_εR
    have hJ_anc : J ≤ max 1 ⌊ε * R⌋₊ := hJ_fl.trans (le_max_right 1 _)
    have hmin_eq : min (max 1 ⌊ε * R⌋₊) J = J := min_eq_right hJ_anc
    have hmax_R : ((max (max 1 ⌊ε * R⌋₊) J : ℕ) : ℝ) ≤ p_cut * R := by
      rw [max_eq_left hJ_anc, max_eq_right (hJ1.trans hJ_fl)]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
    have hu' : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hatq := inner_truncation_at_q_bound P hc' hcc Pc C upper w_word
      hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hlb hlr hv.1 hv.2.1
      (domR_cap_R0 S hv.1 hv.2.2.1 hv.2.2.2) hw hu'
      (by rw [hmin_eq]; exact hJ0_J) hmax_R hJ_pq (by rw [hmin_eq]) le_rfl i m him.le
    have hexp_neg_deg : ‖Complex.exp
        (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q)‖ =
        ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) := by
      have h := norm_exp_rat_mul_log_eq_rpow
        (-(slowWordDegree (wordDegrees w_word) i.val m.val)) hq_pos
      simpa only [Rat.cast_neg, neg_mul] using h
    have hhalf_exp : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(decay * ‖q‖)) := by
      have h1 : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
        have h2 : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast 2 J, Real.rpow_def_of_pos two_pos, mul_comm]
        rw [one_div, inv_pow, h2, ← Real.exp_neg]
      rw [h1]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_right hJ_lo hlog2.le
      dsimp [decay]; linarith only [hm]
    rw [← rescaled_truncation_at_q_eq_formal_sum P C w_word i m hq_ne w u J]
    unfold wordInnerVal
    rw [← mul_sub, norm_mul, hexp_neg_deg]
    calc ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) * _
        ≤ ‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) *
            (M_q_top * (1 / 2 : ℝ) ^ J * ‖q‖ ^ (wordDecayExp w_word i m)) :=
          mul_le_mul_of_nonneg_left hatq (by positivity)
      _ = M_q_top * (1 / 2 : ℝ) ^ J *
            (‖q‖ ^ (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℝ)) *
              ‖q‖ ^ (wordDecayExp w_word i m)) := by ring
      _ = M_q_top * (1 / 2 : ℝ) ^ J * ‖q‖ ^ (-(wordBaseShift w_word : ℝ)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2; unfold wordDecayExp; ring
      _ ≤ M_q_top * (1 / 2 : ℝ) ^ J * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by
            dsimp [M_q_top, A_ch, B_ch, Pow_2c, M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]
            positivity)
          calc ‖q‖ ^ (-(wordBaseShift w_word : ℝ))
              ≤ ‖q‖ ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hq1 (neg_nonpos.mpr (Nat.cast_nonneg _))
            _ = 1 := Real.rpow_zero _
      _ = M_q_top * (1 / 2 : ℝ) ^ J := mul_one _
      _ ≤ C_tot * Real.exp (-(decay * ‖q‖)) :=
          mul_le_mul ((le_max_left M_q_top C_sm).trans (le_max_right 1 _)) hhalf_exp
            (by positivity) (zero_le_one.trans (le_max_left 1 _))

/-- Uniform outer-modulus comparison constants `(c_w, C_w)` over all letters of `w_word`. -/
theorem exists_wordAnchorWideBounds {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) {n L : ℕ} (w_word : Fin L → DriftLetter S n) :
    ∃ c_w C_w : ℝ, 0 < c_w ∧ 1 ≤ C_w ∧
      ∀ (e : Fin L) (upper : Bool) (q₀ R₁ R₂ : ℝ) (z₁ ζ : ℂ)
        (a₁ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (u : ℂ),
        T.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ →
        z₁ ∈ T.geometry.innerRoom upper q₀ R₁ →
        z₁ ∈ T.geometry.innerRoom upper q₀ R₂ →
        ζ ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
          T.geometry.tilt q₀ R₁ upper →
        ‖ζ‖ ≤ R₁ →
        a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R₁ →
        a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter)
          T.profileRadius T.parameterRadius R₂ →
        ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 →
        ‖T.entry (letterEntry (w_word e)) upper q₀ R₁ ((z₁, ζ, a₁), u) -
          T.entry (letterEntry (w_word e)) upper q₀ R₂ ((z₁, ζ, a₁), u)‖ ≤
          C_w * Real.exp (-(c_w * R₁)) := by
  classical
  have hex := fun e : Fin L => entry_anchor_wide_diff T (w_word e)
  let c_e : Fin L → ℝ := fun e => Classical.choose (hex e)
  let C_e : Fin L → ℝ := fun e => Classical.choose (Classical.choose_spec (hex e))
  have hsp := fun e : Fin L => Classical.choose_spec (Classical.choose_spec (hex e))
  let c_w : ℝ := (1 + ∑ e : Fin L, (c_e e)⁻¹)⁻¹
  let C_w : ℝ := 1 + ∑ e : Fin L, C_e e
  have hc_pos : 0 < c_w := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun e _ => inv_nonneg.mpr (hsp e).1.le))
  have hC1 : 1 ≤ C_w := by
    have hs : 0 ≤ ∑ e : Fin L, C_e e := Finset.sum_nonneg fun e _ => (hsp e).2.1.le
    dsimp [C_w]; linarith only [hs]
  refine ⟨c_w, C_w, hc_pos, hC1, ?_⟩
  intro e upper q₀ R₁ R₂ z₁ ζ a₁ u hq₀ h4R₁ hR₁₂ hz₁₁ hz₁₂ hpoly hζR₁ ha₁₁ ha₁₂ hu
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq₀
  have hR1_pos : 0 < R₁ := by linarith only [hq0_pos, h4R₁]
  have hc_le : c_w ≤ c_e e := by
    have hden_pos : 0 < 1 + ∑ e' : Fin L, (c_e e')⁻¹ :=
      add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun e' _ => inv_nonneg.mpr (hsp e').1.le)
    have hs := Finset.single_le_sum (f := fun e' : Fin L => (c_e e')⁻¹)
      (fun e' _ => inv_nonneg.mpr (hsp e').1.le) (Finset.mem_univ e)
    exact (inv_le_comm₀ hden_pos (hsp e).1).mpr (by linarith only [hs])
  have hC_le : C_e e ≤ C_w := by
    have hs := Finset.single_le_sum (f := C_e) (fun e' _ => (hsp e').2.1.le) (Finset.mem_univ e)
    dsimp [C_w]; linarith only [hs]
  have hexp_le : Real.exp (-(c_e e * R₁)) ≤ Real.exp (-(c_w * R₁)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hc_le hR1_pos.le
    linarith only [hm]
  exact ((hsp e).2.2 upper q₀ R₁ R₂ z₁ ζ a₁ u hq₀ h4R₁ hR₁₂ hz₁₁ hz₁₂ hpoly hζR₁
    ha₁₁ ha₁₂ hu).trans (mul_le_mul hC_le hexp_le (Real.exp_pos _).le (zero_le_one.trans hC1))

theorem wordInner_anchor
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤
      let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
      let K_tot := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
      min (c_all / 2) (1 / (16 * K_tot))) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ c A' P' : ℝ, 0 < c ∧ 0 < A' ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r →
        w ∈ room → ‖z‖ ^ d * R' < 128 * ‖q‖ →
        u ∈ Metric.ball (S.stateCenter : ℂ) (P.ordinaryRadius / 2) →
          ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
            wordInnerVal P C θ₀ upper w_word i m ε R' q z w u‖ ≤
            A' * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r θ₀ α₀ room
  let C_lb := Classical.choose (exists_wordLateralBounds P upper w_word)
  let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
  let K_tot := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
  let F_max := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  have hlat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  rcases hlat with ⟨hC1, hc_pos, hK1, hF1, hKA, hKB, hlb, hlr⟩
  obtain ⟨c_w, C_w, hcw_pos, hCw1, hwide⟩ := exists_wordAnchorWideBounds T w_word
  obtain ⟨G_gev, hG1, _, hG_bd⟩ := wordInner_bound P hc' hcc Pc C upper w_word i m him hε_pos hε_le
  let p_cut : ℝ := min (c_all / 2) (1 / (16 * K_tot))
  have hp_pos : 0 < p_cut := lt_min (half_pos hc_pos) (by positivity)
  have hp_c : p_cut ≤ c_all := (min_le_left _ _).trans (half_le_self hc_pos.le)
  have hpK : 2 * p_cut * K_tot ≤ 1 / 8 := by
    have h1 : p_cut ≤ 1 / (16 * K_tot) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hK1)
    have hK_ne : K_tot ≠ 0 := (lt_of_lt_of_le zero_lt_one hK1).ne'
    have hdiv : 1 / (16 * K_tot) * K_tot = 1 / 16 := by field_simp [hK_ne]
    linarith only [hm, hdiv]
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have hm := mul_le_mul_of_nonneg_left hK1 hp_pos.le
    linarith only [hpK, hm]
  have hε_p : ε ≤ p_cut := hε_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c_anc : ℝ := min (ε * Real.log 2 / 2) (2 * c_w)
  have hc_anc_pos : 0 < c_anc := lt_min (by positivity) (by positivity)
  let J₀ := wordBaseOrder w_word
  let R_anc_cut : ℝ := max (2 * θ₀ + 1) (2 * (J₀ : ℝ) / ε + 4)
  let D_abs := wordAbsDegreeBound w_word
  let N_1 := wordBaseShift w_word + L + 1
  let N_L := wordBaseShift w_word + L
  let M_anc := K_tot * (7 : ℝ) ^ L * (K_tot ^ N_1 * (N_1.factorial : ℝ) * (8 : ℝ) ^ N_1)
  let C_split := K_tot ^ N_L * (N_L.factorial : ℝ) * (8 : ℝ) ^ N_L
  let Pow_2 := (2 : ℝ) ^ (wordBaseShift w_word + D_abs)
  let A_rad := 1 + Pow_2 * C_lb
  let B_rad := Pow_2 * M_anc + Pow_2 *
    (F_max * C_split * (2 * K_tot * (7 : ℝ) ^ L) + K_tot ^ 2 * (7 : ℝ) ^ L * C_split)
  let M_rad_top := A_rad ^ L * (M_anc + (L : ℝ) * B_rad)
  let C_Y0 : ℝ := 1 + M_anc + M_rad_top + 2 * K_tot * (7 : ℝ) ^ L
  let P_Y2 : ℕ := L * (1 + D_abs) + (D_abs + L)
  let C_Y2 : ℝ := (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * C_Y0
  let P_tot : ℕ := D_abs + L * (1 + D_abs) + (1 + D_abs + P_Y2) + 1
  let C_big : ℝ := (2 : ℝ) ^ D_abs * (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L *
    (2 * (M_anc + M_rad_top) + 2 * 5 * (C_w * (5 : ℝ) ^ D_abs) * C_Y2)
  let C_sm : ℝ := 2 * G_gev * Real.exp (c_anc * R_anc_cut)
  let A_tot : ℝ := max 1 (max C_sm C_big)
  refine ⟨c_anc, A_tot, (P_tot : ℝ), hc_anc_pos, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    by dsimp [P_tot]; positivity, ?_⟩
  intro R R' q z w u hR1 hRR' hR'2R hq hqR hz hw hcap' hu
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hα_tilt : α₀ ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq.1).trans_le (Complex.re_le_norm q)
  have hq1 : 1 ≤ ‖q‖ := by linarith only [hq3]
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR_pos hRR'
  have hqR' : ‖q‖ < 2 * R' := lt_of_lt_of_le hqR (by linarith only [hRR'])
  have hcap : ‖z‖ ^ d * R < 128 * ‖q‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg z) d)) hcap'
  have h1R_ge1 : 1 ≤ 1 + R := by linarith only [hR1]
  by_cases hR_le : R ≤ R_anc_cut
  · -- Small R ≤ R_anc_cut: both wordInnerVal terms bounded by G_gev
    have hb1 := hG_bd R q z w u ⟨hq, hqR, hz, hcap⟩ hw hu
    have hb2 := hG_bd R' q z w u ⟨hq, hqR', hz, hcap'⟩ hw hu
    have hexp_1 : 1 ≤ Real.exp (c_anc * R_anc_cut) * Real.exp (-c_anc * R) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have hm := mul_le_mul_of_nonneg_left hR_le hc_anc_pos.le
        linarith only [hm])
    have hrpow_1 : 1 ≤ (1 + R) ^ (P_tot : ℝ) :=
      Real.one_le_rpow h1R_ge1 (Nat.cast_nonneg _)
    calc ‖wordInnerVal P C θ₀ upper w_word i m ε R q z w u -
          wordInnerVal P C θ₀ upper w_word i m ε R' q z w u‖
        ≤ 2 * G_gev := (norm_sub_le _ _).trans (by linarith only [hb1, hb2])
      _ ≤ 2 * G_gev * (Real.exp (c_anc * R_anc_cut) * Real.exp (-c_anc * R)) :=
          le_mul_of_one_le_right (by positivity) hexp_1
      _ = C_sm * 1 * Real.exp (-c_anc * R) := by dsimp [C_sm]; ring
      _ ≤ A_tot * (1 + R) ^ (P_tot : ℝ) * Real.exp (-c_anc * R) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ((le_max_left C_sm C_big).trans (le_max_right 1 _)) hrpow_1
              zero_le_one (zero_le_one.trans (le_max_left 1 _)))
            (Real.exp_pos _).le
  · -- Large R > R_anc_cut: moduli comparison + superdiag_two_segment_bound on [(R : ℂ), (‖q‖ : ℂ)] ∪ [(‖q‖ : ℂ), q]
    have hR_gt : R_anc_cut < R := not_le.mp hR_le
    have hu' : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    obtain ⟨_, _, _, _, _, hst64, _⟩ := commonRadii_bounds P
    have hu_st8 : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 := by
      linarith only [hu', hst64, P.ordinaryRadius_positive]
    let y := additiveBComplexBounded C w
    have hcap_R0 := domR_cap_R0 S hq hz hcap
    have hcap_R0' := domR_cap_R0 S hq hz hcap'
    let q₀ := residualInnerModulus T θ₀ q R
    let R₀ := residualOuterModulus θ₀ R
    let q₀' := residualInnerModulus T θ₀ q R'
    let R₀' := residualOuterModulus θ₀ R'
    have h2θ_R : 2 * θ₀ < R := lt_of_lt_of_le (by linarith : 2 * θ₀ < 2 * θ₀ + 1)
      ((le_max_left _ _).trans hR_gt.le)
    have hR0_eq : R₀ = 2 * R := max_eq_left (by linarith only [h2θ_R])
    have hR0'_eq : R₀' = 2 * R' := max_eq_left (by linarith only [h2θ_R, hRR'])
    have hR0_le : R₀ ≤ R₀' := by rw [hR0_eq, hR0'_eq]; linarith only [hRR']
    have hq0_le : q₀ ≤ q₀' := by
      dsimp only [q₀, q₀', residualInnerModulus]
      have hm : min ‖q‖ (R₀ / 4) ≤ min ‖q‖ (R₀' / 4) :=
        min_le_min_left ‖q‖ (by linarith only [hR0_le])
      linarith only [hm]
    obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq hqR
    obtain ⟨hadm', _⟩ := residualModuli_admissible Pc hq hqR'
    have hadm_mid : ResidualInnerAdmissible T q q₀ R₀' :=
      ⟨hadm.1, hadm.2.1, hadm.2.2.1, lt_of_lt_of_le hadm.2.2.2 hR0_le⟩
    -- Initial comparison at z₀ = (R : ℂ) via J_mid := max 1 ⌊(ε / 2) * R⌋₊
    let J_mid := max 1 ⌊(ε / 2) * R⌋₊
    have hJ0_1 : 1 ≤ J₀ := by unfold J₀ wordBaseOrder; omega
    have hJ0_ε2 : (J₀ : ℝ) ≤ (ε / 2) * R := by
      have h1 : 2 * (J₀ : ℝ) / ε < R := lt_of_lt_of_le
        (by linarith : 2 * (J₀ : ℝ) / ε < 2 * (J₀ : ℝ) / ε + 4)
        ((le_max_right _ _).trans hR_gt.le)
      have h2 := ((div_lt_iff₀ hε_pos).mp h1).le
      linarith only [h2]
    have hJ0_fl2 : J₀ ≤ ⌊(ε / 2) * R⌋₊ := Nat.le_floor hJ0_ε2
    have hJmid_eq : J_mid = ⌊(ε / 2) * R⌋₊ := max_eq_right (hJ0_1.trans hJ0_fl2)
    have hε2_εR : (ε / 2) * R ≤ ε * R := by
      have hm := mul_pos hε_pos hR_pos
      linarith only [hm]
    have hεR_εR' : ε * R ≤ ε * R' := mul_le_mul_of_nonneg_left hRR' hε_pos.le
    have hJmid_anc : J_mid ≤ max 1 ⌊ε * R⌋₊ :=
      max_le_max le_rfl (Nat.floor_mono hε2_εR)
    have hJmid_anc' : J_mid ≤ max 1 ⌊ε * R'⌋₊ :=
      max_le_max le_rfl (Nat.floor_mono (hε2_εR.trans hεR_εR'))
    have hJmid_pR : (J_mid : ℝ) ≤ p_cut * R := by
      rw [hJmid_eq]
      exact ((Nat.floor_le (by positivity)).trans hε2_εR).trans
        (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
    have hmax_R : ((max (max 1 ⌊ε * R⌋₊) J_mid : ℕ) : ℝ) ≤ p_cut * R := by
      rw [max_eq_left hJmid_anc, max_eq_right
        ((hJ0_1.trans hJ0_fl2).trans (Nat.floor_mono hε2_εR))]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
    have hmax_R' : ((max (max 1 ⌊ε * R'⌋₊) J_mid : ℕ) : ℝ) ≤ p_cut * R' := by
      rw [max_eq_left hJmid_anc', max_eq_right
        ((hJ0_1.trans hJ0_fl2).trans (Nat.floor_mono (hε2_εR.trans hεR_εR')))]
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hε_p hR'_pos.le)
    have hRf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
      (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    let Y₁ := innerWordMatrix P θ₀ upper w_word ε R q z y u
    let Y₂ := innerWordMatrix P θ₀ upper w_word ε R' q z y u
    have hinit_diff : ∀ a_i b_i : Fin (L + 1), a_i ≤ b_i →
        ‖Y₁ (R : ℂ) a_i b_i - Y₂ (R : ℂ) a_i b_i‖ ≤
          (M_anc + M_rad_top) * (1 / 2 : ℝ) ^ J_mid := by
      intro a_i b_i hab
      have hY1_R : Y₁ (R : ℂ) a_i b_i = innerAnchorMatrix P w_word R q z y u ε a_i b_i := by
        dsimp only [Y₁]; unfold innerWordMatrix; simp [hR_pos, superdiagODESolve_eval_base]
      have hlogR := hRf.2.2.2.2.2.2.2.2
      rw [hR_norm] at hlogR
      have hd1 := innerAnchor_truncation_diff_bound P w_word a_i b_i hab hK1 hKB hp_pos hpK1
        hR1 hlogR hRf.2.2.2.2.2.2.2.1.1 hRf.2.2.2.2.2.2.2.1.2
        (by rw [min_eq_right hJmid_anc, hJmid_eq]; exact hJ0_fl2) hmax_R
        (by rw [min_eq_right hJmid_anc])
      have hd2 := inner_truncation_radial_bound P hc' hcc Pc C upper w_word
        hC1 hK1 hF1 hKA hKB hp_pos hp_c hpK hlb hlr hq hqR' hcap_R0' hw hu'
        hqR (by linarith only [hRR', hR_pos])
        (by rw [min_eq_right hJmid_anc', hJmid_eq]; exact hJ0_fl2) hmax_R' hJmid_pR
        (by rw [min_eq_right hJmid_anc']) le_rfl a_i b_i hab
      have hRp_le1 : R ^ (wordDecayExp w_word a_i b_i) ≤ 1 := by
        calc R ^ (wordDecayExp w_word a_i b_i)
            ≤ R ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1
                (by linarith only [(wordDecayExp_facts w_word a_i b_i).2.1])
          _ = 1 := Real.rpow_zero R
      have hArad_1 : 1 ≤ A_rad := by
        have hnn : 0 ≤ Pow_2 * C_lb := by dsimp [Pow_2]; positivity
        dsimp [A_rad]; linarith only [hnn]
      have hBrad_nn : 0 ≤ B_rad := by dsimp [B_rad, Pow_2, M_anc, C_split]; positivity
      have hcoef2 : A_rad ^ (b_i.val - a_i.val) *
          (M_anc + ((b_i.val - a_i.val : ℕ) : ℝ) * B_rad) ≤ M_rad_top := by
        have hleL : ((b_i.val - a_i.val : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (by omega : b_i.val - a_i.val ≤ L)
        exact mul_le_mul (pow_le_pow_right₀ hArad_1 (by omega))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hleL hBrad_nn))
          (add_nonneg (by dsimp [M_anc, C_split]; positivity)
            (mul_nonneg (Nat.cast_nonneg _) hBrad_nn))
          (zero_le_one.trans (one_le_pow₀ hArad_1))
      have hd1' : ‖Y₁ (R : ℂ) a_i b_i -
          (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
            (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)‖ ≤
          M_anc * (1 / 2 : ℝ) ^ J_mid := by
        rw [hY1_R]
        exact (hd1.trans (mul_le_mul_of_nonneg_left hRp_le1 (by positivity))).trans_eq
          (mul_one _)
      have hd2' : ‖Y₂ (R : ℂ) a_i b_i -
          (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
            (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)‖ ≤
          M_rad_top * (1 / 2 : ℝ) ^ J_mid := by
        exact (hd2.trans (mul_le_mul
          (mul_le_mul_of_nonneg_right hcoef2 (by positivity)) hRp_le1
          (Real.rpow_nonneg hR_pos.le _)
          (by dsimp [M_rad_top, A_rad, B_rad, Pow_2, M_anc, C_split]; positivity))).trans_eq
          (mul_one _)
      have htri : ‖Y₁ (R : ℂ) a_i b_i - Y₂ (R : ℂ) a_i b_i‖ ≤
          ‖Y₁ (R : ℂ) a_i b_i -
            (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
              (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)‖ +
          ‖Y₂ (R : ℂ) a_i b_i -
            (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
              (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)‖ := by
        calc ‖Y₁ (R : ℂ) a_i b_i - Y₂ (R : ℂ) a_i b_i‖
            = ‖(Y₁ (R : ℂ) a_i b_i -
                (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
                  (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q)) -
              (Y₂ (R : ℂ) a_i b_i -
                (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val J_mid
                  (innerFormalArgsAt S q z y u (R : ℂ)) (Complex.log (R : ℂ)) (Complex.log q))‖ := by
              congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith only [htri, hd1', hd2', show M_anc * (1 / 2 : ℝ) ^ J_mid +
        M_rad_top * (1 / 2 : ℝ) ^ J_mid = (M_anc + M_rad_top) * (1 / 2 : ℝ) ^ J_mid by ring]
    -- Polynomial bound on Y₂ along Seg(R)
    have hY2_init : ∀ a_i b_i : Fin (L + 1), a_i ≤ b_i →
        ‖Y₂ (R : ℂ) a_i b_i‖ ≤ C_Y0 * (1 + R) ^ (D_abs + L) := by
      intro a_i b_i hab
      have hY1_bd : ‖Y₁ (R : ℂ) a_i b_i‖ ≤
          max 1 ((2 * K_tot * (7 : ℝ) ^ L) * (1 + R) ^ (D_abs + L)) := by
        have hY1_R : Y₁ (R : ℂ) a_i b_i = innerAnchorMatrix P w_word R q z y u ε a_i b_i := by
          dsimp only [Y₁]; unfold innerWordMatrix; simp [hR_pos, superdiagODESolve_eval_base]
        rw [hY1_R]
        by_cases haeq : a_i = b_i
        · subst haeq; rw [(innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1 a_i, norm_one]
          exact le_max_left 1 _
        · have hnlt : ¬ (b_i < a_i) := not_lt.mpr hab
          have hanc_eq : innerAnchorMatrix P w_word R q z y u ε a_i b_i =
              (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val
                (max 1 ⌊ε * R⌋₊) (innerFormalArgsAt S q z y u (R : ℂ))
                (Complex.log (R : ℂ)) (Complex.log q) := by
            unfold innerAnchorMatrix; simp [haeq, hnlt]
          rw [hanc_eq]
          refine (truncation_poly_bound P w_word a_i b_i hab hK1 hKB hpK1
            (by rw [hR_norm]; exact hR1) (by rw [hR_norm]; linarith only [hR_pos])
            hRf.2.2.2.2.2.2.2.2 hRf.2.2.2.2.2.2.2.1.1 hRf.2.2.2.2.2.2.2.1.2 ?_).trans
            (le_max_right 1 _)
          intro j hj1 hj_lt
          rw [hR_norm]
          rcases max_choice 1 ⌊ε * R⌋₊ with hm | hm
          · rw [hm] at hj_lt; omega
          · rw [hm] at hj_lt
            exact ((by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (⌊ε * R⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))).trans
              (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
      have hpow1 : 1 ≤ (1 + R) ^ (D_abs + L) := one_le_pow₀ h1R_ge1
      have hd_init := (hinit_diff a_i b_i hab).trans
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
          (by dsimp [M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity))
      have htri : ‖Y₂ (R : ℂ) a_i b_i‖ ≤ ‖Y₁ (R : ℂ) a_i b_i‖ +
          ‖Y₁ (R : ℂ) a_i b_i - Y₂ (R : ℂ) a_i b_i‖ := by
        calc ‖Y₂ (R : ℂ) a_i b_i‖
            = ‖Y₁ (R : ℂ) a_i b_i - (Y₁ (R : ℂ) a_i b_i - Y₂ (R : ℂ) a_i b_i)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      have h1_le_CY : ‖Y₁ (R : ℂ) a_i b_i‖ ≤ (1 + 2 * K_tot * (7 : ℝ) ^ L) * (1 + R) ^ (D_abs + L) := by
        refine hY1_bd.trans (max_le ?_ ?_)
        · calc (1 : ℝ) ≤ 1 * (1 + R) ^ (D_abs + L) := by linarith only [hpow1]
            _ ≤ (1 + 2 * K_tot * (7 : ℝ) ^ L) * (1 + R) ^ (D_abs + L) :=
                mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_right (by positivity))
                  (by positivity)
        · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2_le_CY : M_anc + M_rad_top ≤ (M_anc + M_rad_top) * (1 + R) ^ (D_abs + L) :=
        le_mul_of_one_le_right
          (by dsimp [M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity) hpow1
      dsimp only [C_Y0]
      linarith only [htri, hd_init, h1_le_CY, h2_le_CY,
        show (1 + 2 * K_tot * (7 : ℝ) ^ L) * (1 + R) ^ (D_abs + L) +
          (M_anc + M_rad_top) * (1 + R) ^ (D_abs + L) =
          (1 + M_anc + M_rad_top + 2 * K_tot * (7 : ℝ) ^ L) * (1 + R) ^ (D_abs + L) by ring]
    have hY2_seg : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ))) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
        ∀ a_i b_i : Fin (L + 1), a_i ≤ b_i → ‖Y₂ ζ a_i b_i‖ ≤ C_Y2 * (1 + R) ^ P_Y2 := by
      intro ζ hζ a_i b_i hab
      have hCY0_1 : 1 ≤ C_Y0 * (1 + R) ^ (D_abs + L) :=
        one_le_mul_of_one_le_of_one_le
          (by
            have hnn : 0 ≤ M_anc + M_rad_top + 2 * K_tot * (7 : ℝ) ^ L := by
              dsimp [M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity
            dsimp [C_Y0]; linarith only [hnn])
          (one_le_pow₀ h1R_ge1)
      have h1 := innerWordMatrix_twoSeg_bound P hc' hcc Pc C upper w_word hC1 hlb hq hqR'
        hcap_R0' hw hu' hqR (by linarith only [hRR', hR_pos]) hCY0_1 hY2_init ζ hζ a_i b_i hab
      have hB_le : 2 * max R ‖q‖ + 1 ≤ 5 * (1 + R) := by
        have hm : max R ‖q‖ ≤ 2 * R := max_le (by linarith only [hR_pos]) hqR.le
        linarith only [hm, hR1]
      have hfac_le : (3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs)) ^ L ≤
          (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
        have hbase : 3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs) ≤
            (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
          have hp_le : (2 * max R ‖q‖ + 1) ^ D_abs ≤ (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
            calc (2 * max R ‖q‖ + 1) ^ D_abs ≤ (5 * (1 + R)) ^ D_abs :=
                  pow_le_pow_left₀ (by positivity) hB_le D_abs
              _ = (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := mul_pow 5 (1 + R) D_abs
          calc 3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs)
              ≤ 3 * (5 * (1 + R)) * (C_lb * ((5 : ℝ) ^ D_abs * (1 + R) ^ D_abs)) :=
                mul_le_mul (by linarith only [hB_le])
                  (mul_le_mul_of_nonneg_left hp_le (zero_le_one.trans hC1))
                  (by positivity) (by positivity)
            _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * ((1 + R) * (1 + R) ^ D_abs) := by ring
            _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
                rw [pow_add, pow_one]
        calc _ ≤ ((3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs)) ^ L :=
              pow_le_pow_left₀ (by positivity) hbase L
          _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
              rw [mul_pow, ← pow_mul, mul_comm (1 + D_abs) L]
      calc ‖Y₂ ζ a_i b_i‖
          ≤ ((3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs))) *
              (C_Y0 * (1 + R) ^ (D_abs + L)) :=
            h1.trans (mul_le_mul_of_nonneg_right hfac_le (zero_le_one.trans hCY0_1))
        _ = C_Y2 * ((1 + R) ^ (L * (1 + D_abs)) * (1 + R) ^ (D_abs + L)) := by
            dsimp [C_Y2]; ring
        _ = C_Y2 * (1 + R) ^ P_Y2 := by rw [← pow_add]
    -- Kernel comparison on Seg(R): (q₀, R₀) → (q₀, R₀') → (q₀', R₀')
    have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
    have hq0'_pos : 0 < q₀' := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm'.1
    have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, hadm.2.2.2]
    have hR0'_pos : 0 < R₀' := by linarith only [hq0'_pos, hadm'.2.2.2]
    obtain ⟨_, _, hbox_R0, hu_st⟩ :=
      residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0_pos hcap_R0 hw hu'
    obtain ⟨_, _, hbox_R0', _⟩ :=
      residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0'_pos hcap_R0' hw hu'
    let K₁ : Fin L → ℂ → ℂ := fun r_idx => innerLetterKernel T upper q₀ R₀ q z y u (w_word r_idx)
    let K₂ : Fin L → ℂ → ℂ := fun r_idx => innerLetterKernel T upper q₀' R₀' q z y u (w_word r_idx)
    have hK_diff : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ))) ∨
        (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
        ∀ e : Fin L, ‖K₁ e ζ - K₂ e ζ‖ ≤
          (C_w * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs) * Real.exp (-c_anc * R) := by
      intro ζ hζ e
      have hf1 := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
        (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hζ)
      have hf2 := innerContour_point_facts P hc' hcc Pc C upper hq hqR' hcap_R0' hw hu'
        (twoSeg_mem_contour hq_pos hqR' hqR (by linarith only [hRR', hR_pos]) hζ)
      have hz_in_R0 := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq hadm).1
      have hz_in_mid := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq hadm_mid).1
      have hz_in_R0' := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq hadm').1
      have hw_diff := hwide e upper q₀ R₀ R₀' (q / 2) ζ (residualInnerAmplitudes S q z y) u
        hadm.1 hadm.2.2.2 hR0_le hz_in_R0 hz_in_mid hf1.2.2.1.1 hf1.2.1.2.2.2
        hbox_R0 hbox_R0' hu_st8
      have hprof_eq : ∀ w' ∈ T.geometry.domain upper q₀' R₀',
          lateralSlowProfiles T.geometry S.slow upper q₀ R₀'
            (q / 2, w', residualInnerAmplitudes S q z y) =
          lateralSlowProfiles T.geometry S.slow upper q₀' R₀'
            (q / 2, w', residualInnerAmplitudes S q z y) := by
        intro w' hw'
        have hℓw := lateral_logarithm_congr T.geometry upper hadm_mid.1 hadm_mid.2.2.2
          hadm'.1 hadm'.2.2.2 hq0_le w' hw'
        have hℓz := lateral_logarithm_congr T.geometry upper hadm_mid.1 hadm_mid.2.2.2
          hadm'.1 hadm'.2.2.2 hq0_le (q / 2) (Or.inl (Or.inl hz_in_R0'.1))
        ext k; unfold lateralSlowProfiles; rw [hℓw, hℓz]
      have hmod_eq := entry_moduli_congr T (w_word e) upper hadm_mid.1 hadm_mid.2.2.2
        hadm'.1 hadm'.2.2.2 hq0_le hz_in_mid hz_in_R0' hbox_R0' hbox_R0' hprof_eq
        (fun _ => rfl) hu_st (Or.inl (Or.inl hf2.2.2.1.1))
      rw [hmod_eq] at hw_diff
      have hexp_le : Real.exp (-(c_w * R₀)) ≤ Real.exp (-c_anc * R) := by
        rw [hR0_eq]
        refine Real.exp_le_exp.mpr ?_
        have hc2 : c_anc ≤ 2 * c_w := min_le_right _ _
        have hm := mul_le_mul_of_nonneg_right hc2 hR_pos.le
        linarith only [hm]
      have hζ1 : 1 ≤ ‖ζ‖ := by linarith only [hf1.2.1.1]
      have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ1
      have hζ_5 : ‖ζ‖ ≤ 5 * (1 + R) := by linarith only [hf1.2.1.2.2.1, hR1]
      have hp_pow : ‖Complex.exp (((letterFastPower S (w_word e) : ℚ) : ℂ) * Complex.log ζ)‖ ≤
          (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
        rw [norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
        exact (rpow_le_pow_of_one_le hζ1 hζ_5
          (abs_letterFastPower_le_wordAbsDegreeBound w_word e)).trans_eq (mul_pow 5 (1 + R) D_abs)
      dsimp only [K₁, K₂, innerLetterKernel]
      rw [← sub_mul, norm_mul]
      calc _ ≤ (C_w * Real.exp (-c_anc * R)) * ((5 : ℝ) ^ D_abs * (1 + R) ^ D_abs) :=
            mul_le_mul
              (hw_diff.trans (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hCw1)))
              hp_pow (norm_nonneg _) (by positivity)
        _ = (C_w * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs) * Real.exp (-c_anc * R) := by ring
    -- Apply superdiag_two_segment_bound to Y₁ and Y₂ along Seg(R)
    obtain ⟨hU1_open, hs_U1, hstar_U1, _, _⟩ :=
      passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
    obtain ⟨hU2_open, hs_U2, hstar_U2, _, _⟩ :=
      passagePrincipalPolygon_facts T.geometry upper hq0'_pos hadm'.2.2.2
    have hR2_mem : (R' : ℂ) ∈ passagePrincipalPolygon T.geometry upper q₀' R₀' :=
      (innerContour_point_facts P hc' hcc Pc C upper hq hqR' hcap_R0' hw hu'
        (Or.inl ⟨R', hqR', by linarith only [hR'_pos], rfl⟩)).2.2.1
    have ha_ker1 : ∀ r_idx : Fin L, AnalyticOnNhd ℂ (K₁ r_idx)
        (passagePrincipalPolygon T.geometry upper q₀ R₀) :=
      fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq hadm
        hcap_R0 hw hu' (w_word r_idx)
    have ha_ker2 : ∀ r_idx : Fin L, AnalyticOnNhd ℂ (K₂ r_idx)
        (passagePrincipalPolygon T.geometry upper q₀' R₀') :=
      fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq hadm'
        hcap_R0' hw hu' (w_word r_idx)
    have hY1_eq : ∀ w', Y₁ w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀ R₀)
        (lateralApex upper * (q₀ : ℂ)) (R : ℂ) K₁ (innerAnchorMatrix P w_word R q z y u ε) w' :=
      fun w' => by dsimp only [Y₁, K₁, q₀, R₀]; unfold innerWordMatrix; simp [hR_pos]
    have hY2_eq : ∀ w', Y₂ w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀' R₀')
        (lateralApex upper * (q₀' : ℂ)) (R' : ℂ) K₂ (innerAnchorMatrix P w_word R' q z y u ε) w' :=
      fun w' => by dsimp only [Y₂, K₂, q₀', R₀']; unfold innerWordMatrix; simp [hR'_pos]
    have hhalf_Jmid : (1 / 2 : ℝ) ^ J_mid ≤ 2 * Real.exp (-c_anc * R) := by
      have hfl_gt : (ε / 2) * R - 1 < (J_mid : ℝ) := by
        rw [hJmid_eq]; exact Nat.sub_one_lt_floor _
      have h1 : (1 / 2 : ℝ) ^ J_mid = Real.exp (-((J_mid : ℝ) * Real.log 2)) := by
        have h2 : (2 : ℝ) ^ J_mid = Real.exp ((J_mid : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast 2 J_mid, Real.rpow_def_of_pos two_pos, mul_comm]
        rw [one_div, inv_pow, h2, ← Real.exp_neg]
      have hc1 : c_anc ≤ ε * Real.log 2 / 2 := min_le_left _ _
      have hm1 := mul_le_mul_of_nonneg_right hfl_gt.le hlog2.le
      have hm2 := mul_le_mul_of_nonneg_right hc1 hR_pos.le
      calc (1 / 2 : ℝ) ^ J_mid
          = Real.exp (-((J_mid : ℝ) * Real.log 2)) := h1
        _ ≤ Real.exp (Real.log 2 + (-c_anc * R)) :=
            Real.exp_le_exp.mpr (by linarith only [hm1, hm2])
        _ = 2 * Real.exp (-c_anc * R) := by rw [Real.exp_add, Real.exp_log two_pos]
    let Λ_R : ℝ := 5 * (1 + R)
    let M_KR : ℝ := C_lb * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs
    let δ₀_R : ℝ := 2 * (M_anc + M_rad_top) * Real.exp (-c_anc * R)
    let δ_KR : ℝ := (C_w * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs) * Real.exp (-c_anc * R)
    let M_YR : ℝ := C_Y2 * (1 + R) ^ P_Y2
    have hseg1 : ‖(‖q‖ : ℂ) - (R : ℂ)‖ ≤ Λ_R := by
      have h1 := norm_sub_le (‖q‖ : ℂ) (R : ℂ)
      have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
      rw [hqn, hR_norm] at h1; dsimp [Λ_R]; linarith only [h1, hqR, hR1]
    have hseg2 : ‖q - (‖q‖ : ℂ)‖ ≤ Λ_R := by
      have h1 := norm_sub_le q (‖q‖ : ℂ)
      have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
      rw [hqn] at h1; dsimp [Λ_R]; linarith only [h1, hqR, hR1]
    have hΛ1 : 1 ≤ Λ_R := by dsimp [Λ_R]; linarith only [hR1]
    have hMKR1 : 1 ≤ M_KR := by
      dsimp [M_KR]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ h1R_ge1)
    have htwo := superdiag_two_segment_bound (Y₁ := Y₁) (Y₂ := Y₂) (K₁ := K₁) (K₂ := K₂)
      (Λ := Λ_R) (M_K := M_KR) (M_Y := M_YR) (δ₀ := δ₀_R) (δ_K := δ_KR)
      hΛ1 hMKR1
      (by dsimp [M_YR, C_Y2, C_Y0, M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity)
      (by dsimp [δ₀_R, M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity)
      (by dsimp [δ_KR]; positivity)
      hseg1 hseg2
      (fun w' hw' b_i c_i => by
        have hf := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
          (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
        have hd := superdiagODESolve_hasDerivAt hU1_open hs_U1 hstar_U1 hRf.2.2.1 ha_ker1
          (innerAnchorMatrix P w_word R q z y u ε) hf.2.2.1 b_i c_i
        exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY1_eq])).congr_deriv
          (by rw [hY1_eq]))
      (fun w' hw' b_i c_i => by
        have hf := innerContour_point_facts P hc' hcc Pc C upper hq hqR' hcap_R0' hw hu'
          (twoSeg_mem_contour hq_pos hqR' hqR (by linarith only [hRR', hR_pos]) hw')
        have hd := superdiagODESolve_hasDerivAt hU2_open hs_U2 hstar_U2 hR2_mem ha_ker2
          (innerAnchorMatrix P w_word R' q z y u ε) hf.2.2.1 b_i c_i
        exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY2_eq])).congr_deriv
          (by rw [hY2_eq]))
      (fun w' hw' b_i => by
        have hf1 := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
          (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
        have hf2 := innerContour_point_facts P hc' hcc Pc C upper hq hqR' hcap_R0' hw hu'
          (twoSeg_mem_contour hq_pos hqR' hqR (by linarith only [hRR', hR_pos]) hw')
        have hu1 := superdiagODESolve_unitUpperTriangular hU1_open hs_U1 hstar_U1 hRf.2.2.1 ha_ker1
          (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).1
          (innerAnchorMatrix_unitUpperTriangular P w_word R q z y u ε).2 hf1.2.2.1
        have hu2 := superdiagODESolve_unitUpperTriangular hU2_open hs_U2 hstar_U2 hR2_mem ha_ker2
          (innerAnchorMatrix_unitUpperTriangular P w_word R' q z y u ε).1
          (innerAnchorMatrix_unitUpperTriangular P w_word R' q z y u ε).2 hf2.2.2.1
        rw [hY1_eq, hY2_eq, hu1.1 b_i, hu2.1 b_i, sub_self, norm_zero]
        dsimp [δ₀_R, M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity)
      (fun b_i c_i hbc => by
        calc ‖Y₁ (R : ℂ) b_i c_i - Y₂ (R : ℂ) b_i c_i‖
            ≤ (M_anc + M_rad_top) * (2 * Real.exp (-c_anc * R)) :=
              (hinit_diff b_i c_i hbc).trans
                (mul_le_mul_of_nonneg_left hhalf_Jmid
                  (by dsimp [M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity))
          _ = δ₀_R := by dsimp [δ₀_R]; ring)
      (fun w' hw' e => by
        have hf1 := innerContour_point_facts P hc' hcc Pc C upper hq hqR hcap_R0 hw hu'
          (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
        have hζ1 : 1 ≤ ‖w'‖ := by linarith only [hf1.2.1.1]
        have hζ_pos : 0 < ‖w'‖ := lt_of_lt_of_le zero_lt_one hζ1
        have hE_bd := hlb e q₀ R₀ (q / 2) w' (residualInnerSlowArguments S q z y u)
          hf1.1.2.2.1 hf1.1.2.2.2 hf1.2.2.2.2.2.2.1
        rw [additiveBSlowPoint_residualInnerSlowArguments] at hE_bd
        dsimp only [K₁, innerLetterKernel, M_KR]
        rw [norm_mul, norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
        exact (mul_le_mul hE_bd
          ((rpow_le_pow_of_one_le hζ1 (by linarith only [hf1.2.1.2.2.1, hR1] : ‖w'‖ ≤ 5 * (1 + R))
            (abs_letterFastPower_le_wordAbsDegreeBound w_word e)).trans_eq (mul_pow 5 (1 + R) D_abs))
          (by positivity) (zero_le_one.trans hC1)).trans_eq (by ring))
      hK_diff hY2_seg q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩) i m him.le
    -- Assemble final polynomial * exp(-c_anc * R) bound
    have hpow_3 : (3 * Λ_R * M_KR) ^ (m.val - i.val) ≤
        (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
      have hm1 : 1 ≤ Λ_R * M_KR := one_le_mul_of_one_le_of_one_le hΛ1 hMKR1
      have h2 : 3 * Λ_R * M_KR = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
        dsimp [Λ_R, M_KR]; rw [pow_add, pow_one]; ring
      calc (3 * Λ_R * M_KR) ^ (m.val - i.val)
          ≤ (3 * Λ_R * M_KR) ^ L := pow_le_pow_right₀ (by linarith only [hm1]) (by omega)
        _ = ((3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs)) ^ L := by rw [h2]
        _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
            rw [mul_pow, ← pow_mul, mul_comm (1 + D_abs) L]
    have hΔ_le : δ₀_R + 2 * Λ_R * δ_KR * M_YR ≤
        (2 * (M_anc + M_rad_top) + 2 * 5 * (C_w * (5 : ℝ) ^ D_abs) * C_Y2) *
          (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) := by
      have hp1 : 1 ≤ (1 + R) ^ (1 + D_abs + P_Y2) := one_le_pow₀ h1R_ge1
      have ht1 : δ₀_R ≤ (2 * (M_anc + M_rad_top)) *
          (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) := by
        dsimp only [δ₀_R]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right
            (by dsimp [M_anc, M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity) hp1)
          (Real.exp_pos _).le
      have ht2 : 2 * Λ_R * δ_KR * M_YR =
          (2 * 5 * (C_w * (5 : ℝ) ^ D_abs) * C_Y2) *
            (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) := by
        simp only [Λ_R, δ_KR, M_YR, P_Y2, pow_add, pow_one]; ring
      linarith only [ht1, ht2, show
        (2 * (M_anc + M_rad_top)) * (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) +
          (2 * 5 * (C_w * (5 : ℝ) ^ D_abs) * C_Y2) *
            (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) =
          (2 * (M_anc + M_rad_top) + 2 * 5 * (C_w * (5 : ℝ) ^ D_abs) * C_Y2) *
            (1 + R) ^ (1 + D_abs + P_Y2) * Real.exp (-c_anc * R) by ring]
    have hqn_le : ‖Complex.exp
        (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q)‖ ≤
        (2 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
      have hexp_n := norm_exp_rat_mul_log_eq_rpow
        (-(slowWordDegree (wordDegrees w_word) i.val m.val)) hq_pos
      simpa only [Rat.cast_neg, neg_mul] using hexp_n.trans_le
        ((rpow_le_pow_of_one_le hq1 (by linarith only [hqR] : ‖q‖ ≤ 2 * (1 + R))
          (by rw [Rat.cast_neg, abs_neg]; exact (wordDecayExp_facts w_word i m).1)).trans_eq
          (mul_pow 2 (1 + R) D_abs))
    unfold wordInnerVal
    rw [← mul_sub, norm_mul]
    have hprod := mul_le_mul hqn_le
      (htwo.trans (mul_le_mul hpow_3 hΔ_le (by dsimp [δ₀_R, Λ_R, δ_KR, M_YR, C_Y2, C_Y0, M_anc,
        M_rad_top, A_rad, B_rad, Pow_2, C_split]; positivity) (by positivity)))
      (norm_nonneg _) (by positivity)
    have hpow_le : (1 + R) ^ (D_abs + L * (1 + D_abs) + (1 + D_abs + P_Y2)) ≤
        (1 + R) ^ (P_tot : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ h1R_ge1 (by dsimp [P_tot]; omega)
    calc _ ≤ C_big * (1 + R) ^ (D_abs + L * (1 + D_abs) + (1 + D_abs + P_Y2)) *
            Real.exp (-c_anc * R) := by
          refine hprod.trans_eq ?_
          simp only [C_big, pow_add]; ring
      _ ≤ A_tot * (1 + R) ^ (P_tot : ℝ) * Real.exp (-c_anc * R) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ((le_max_right C_sm C_big).trans (le_max_right 1 _)) hpow_le
              (by positivity) (zero_le_one.trans (le_max_left 1 _)))
            (Real.exp_pos _).le

/-- Exact anchor equality (`wordAnchorMatrix = innerAnchorMatrix`) and exponential kernel comparison
between `letterKernel` at `(‖q‖, 16 * R)` and `innerLetterKernel` at `(q₀, R₀)` along
`[(R : ℂ), (‖q‖ : ℂ)] ∪ [(‖q‖ : ℂ), q]`. -/
theorem passage_inner_kernel_diff
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (ε : ℝ) :
    let d := additiveBDenominator S
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ c_K C_K : ℝ, 0 < c_K ∧ 1 ≤ C_K ∧
      ∀ (q Q : ℂ), (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
        32 * θ₀ + 32 < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 →
          let y := additiveBComplexBounded C w
          let z₀ := chargeArguments d q Q 0
          let q₀ := residualInnerModulus T θ₀ q R
          let R₀ := residualOuterModulus θ₀ R
          wordAnchorMatrix P upper R q Q y u w_word ε =
            innerAnchorMatrix P w_word R q z₀ y u ε ∧
          ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ))) ∨
              (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
            ζ ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) ∧
            ∀ e : Fin L,
              ‖letterKernel T upper R q Q y u (w_word e) ζ -
                innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) ζ‖ ≤
                C_K * (1 + R) ^ (wordAbsDegreeBound w_word) * Real.exp (-(c_K * R)) := by
  intro d θ₀ s₀ α₀ room
  obtain ⟨c_w, C_w, hcw_pos, hCw1, hwide⟩ := exists_wordAnchorWideBounds T w_word
  let D_abs := wordAbsDegreeBound w_word
  refine ⟨2 * c_w, C_w * (5 : ℝ) ^ D_abs, by positivity,
    one_le_mul_of_one_le_of_one_le hCw1 (one_le_pow₀ (by norm_num)), ?_⟩
  intro q Q hqQ hQT w hw R hQR hRQ hqR u hu y z₀ q₀ R₀
  have hd : 0 < d := additiveBDenominator_pos S
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hθ1 : 1 ≤ θ₀ := by linarith only [hθ3]
  have hα_tilt : α₀ ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  obtain ⟨hq_ne, hQ_ne, hq_in⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq_in.1).trans_le (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have h4θ_R : 4 * θ₀ + 4 < R := by linarith only [hQT, hQR]
  have hR1 : 1 ≤ R := by linarith only [h4θ_R, hθ3]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR0_eq : R₀ = 2 * R := max_eq_left (by linarith only [h4θ_R, hR_pos])
  have hR0_16R : R₀ ≤ 16 * R := by rw [hR0_eq]; linarith only [hR_pos]
  obtain ⟨_, _, _, _, _, hst64, _⟩ := commonRadii_bounds P
  have hu_st8 : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 8 := by
    linarith only [hu, hst64, P.ordinaryRadius_positive]
  have hu_st : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by linarith only [hu_st8, T.stateRadius_positive]
  have hwide_z := chargeArguments_wide hd hθ1 upper hqQ hRQ
  have hz0_2r : ‖z₀‖ < 2 * additiveBChargeRadius d := by
    have h1 : ‖chargeArguments d q Q‖ < 2 * additiveAChargeRadius d := by
      simpa [Metric.mem_ball, dist_zero_right] using hwide_z.1
    exact (norm_le_pi_norm (chargeArguments d q Q) 0).trans_lt h1
  have hcap_R0 := domR_cap_R0 S hq_in hz0_2r hwide_z.2
  have hcap_16R : ‖z₀‖ ^ d * (16 * R) ≤
      (128 * (8 * additiveBChargeRadius d) ^ d) * ‖q‖ := by
    have hr16 := additiveBChargeRadius_ge_sixteen d
    have h16_le : 16 ≤ (8 * additiveBChargeRadius d) ^ d := by
      calc (16 : ℝ) ≤ (8 * additiveBChargeRadius d) ^ 1 := by rw [pow_one]; linarith only [hr16]
        _ ≤ (8 * additiveBChargeRadius d) ^ d := pow_le_pow_right₀ (by linarith only [hr16]) hd
    calc ‖z₀‖ ^ d * (16 * R) = 16 * (‖z₀‖ ^ d * R) := by ring
      _ ≤ 16 * (128 * ‖q‖) := mul_le_mul_of_nonneg_left hwide_z.2.le (by norm_num)
      _ = (128 * 16) * ‖q‖ := by ring
      _ ≤ (128 * (8 * additiveBChargeRadius d) ^ d) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [h16_le]) hq_pos.le
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq_in hqR
  have hadm_16 : ResidualInnerAdmissible T q q₀ (16 * R) :=
    ⟨hadm.1, hadm.2.1, hadm.2.2.1, lt_of_lt_of_le hadm.2.2.2 hR0_16R⟩
  have hq_th_pass : T.geometry.threshold < ‖q‖ := lt_trans hadm.1 hadm.2.2.1
  have h4q_16R : 4 * ‖q‖ < 16 * R := by linarith only [hqR, hR_pos]
  -- Segment membership in U_pass = passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)
  have hseg_pass : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ))) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
      ζ ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) := by
    intro ζ hζ
    rcases twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hζ with
      ⟨s, hqs, hs_2R, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (inner_radial_ball_polygon T.geometry upper hq_th_pass h4q_16R
        (by linarith only [hq_pos, hqs]) hqs.le (by linarith only [hs_2R, hR_pos])).1
    · exact (inner_arc_segment_geometry T.geometry upper hθ3 hα_tilt hq_in
        hq_th_pass (by linarith only [hq_pos]) le_rfl h4q_16R t ht).2.2.2.1
  have hR_pass : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
    hseg_pass (R : ℂ) (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have hq_pass : q ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
    hseg_pass q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
  have hy_box := chargeRoom_to_boundedBox_full P C hw
  obtain ⟨_, _, hpass_dom_R⟩ := passagePointB_mem_parameterDomain P hc' hcc Pc upper
    hqQ (by linarith only [hqR, hR_pos]) (by linarith only [hRQ]) hy_box hR_pass.1 hu_st
  -- Key positive amplitude identity: z₀ ^ p_j * exp(-e_j * log q) = exp(-e_j * log Q)
  have hpos_amp : ∀ j : Fin S.slow.count, 0 ≤ S.slow.exponent j →
      z₀ ^ residualPositivePower S j *
        Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) =
      Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q) := by
    intro j hge0
    obtain ⟨hcast_eq, _⟩ := residualPositivePower_le_roomBound S j hge0
    have hn_c : ((residualPositivePower S j : ℕ) : ℂ) =
        -(-((S.slow.exponent j : ℚ) : ℂ)) * (d : ℂ) := by
      have hc : (((residualPositivePower S j : ℝ) : ℂ)) =
          ((((S.slow.exponent j : ℚ) : ℝ) * (d : ℝ) : ℝ) : ℂ) :=
        congrArg Complex.ofReal hcast_eq
      push_cast at hc ⊢
      rw [hc]; ring
    rw [oea_zeta0_negpow hq_ne hQ_ne hd.ne' hn_c, ← Complex.exp_add]
    congr 1; ring
  -- Exact lateralSlowProfiles equality on T.geometry.domain upper ‖q‖ (16 * R)
  obtain ⟨hq2_in16, hq2_poly16⟩ := innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq_in hadm_16
  have hℓq2 : T.geometry.logarithm upper q₀ (16 * R) (q / 2) = Complex.log q - Complex.log 2 :=
    (passagePrincipalPolygon_logarithm_eq_log T.geometry upper hadm_16.1 hadm_16.2.2.2
      hq2_poly16).trans (clog_div_two_eq hq_ne)
  have hℓq : T.geometry.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    passagePrincipalPolygon_logarithm_eq_log T.geometry upper hq_th_pass h4q_16R hq_pass
  have hprof_eq : ∀ w' ∈ T.geometry.domain upper ‖q‖ (16 * R),
      lateralSlowProfiles T.geometry S.slow upper q₀ (16 * R)
        (q / 2, w', residualInnerAmplitudes S q z₀ y) =
      lateralSlowProfiles T.geometry S.slow upper ‖q‖ (16 * R)
        (passagePointB S q Q w' y u).1 := by
    intro w' hw'
    have hℓw := lateral_logarithm_congr T.geometry upper hadm_16.1 hadm_16.2.2.2
      hq_th_pass h4q_16R hadm.2.2.1.le w' hw'
    ext k
    simp only [lateralSlowProfiles, passagePointB, hℓw, hℓq2, hℓq]
    refine Fin.addCases (fun j => ?_) (fun idx => ?_) k
    · have hw_j : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight]
      simp only [residualInnerAmplitudes, Fin.append_left, hw_j]
      rcases lt_or_gt_of_ne (S.slow.nonzero j) with hneg | hpos
      · have hnp : ¬ (0 < S.slow.exponent j) := not_lt.mpr hneg.le
        simp only [hneg, hnp, ↓reduceIte, mul_assoc]
        congr 1; rw [← Complex.exp_add]; congr 1; ring
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.mpr hpos.le
        simp only [hpos, hnn, ↓reduceIte]
        rw [hpos_amp j hpos.le]
    · have hidx0 : idx = 0 := Subsingleton.elim idx 0
      subst hidx0
      have hw_0 : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        simp [additiveSlowWeight]
      have hnp : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [residualInnerAmplitudes, Fin.append_left, Fin.append_right, hw_0, hnp, ↓reduceIte]
      have hexp2 : Complex.exp (((-1 : ℚ) : ℂ) *
            (T.geometry.logarithm upper ‖q‖ (16 * R) w' - (Complex.log q - Complex.log 2))) =
          (2 : ℂ)⁻¹ * Complex.exp (((-1 : ℚ) : ℂ) *
            (T.geometry.logarithm upper ‖q‖ (16 * R) w' - Complex.log q)) := by
        have hsp : ((-1 : ℚ) : ℂ) *
              (T.geometry.logarithm upper ‖q‖ (16 * R) w' - (Complex.log q - Complex.log 2)) =
            (-Complex.log 2) + ((-1 : ℚ) : ℂ) *
              (T.geometry.logarithm upper ‖q‖ (16 * R) w' - Complex.log q) := by
          push_cast; ring
        rw [hsp, Complex.exp_add, Complex.exp_neg, Complex.exp_log two_ne_zero]
      rw [hexp2]; ring
  -- Part 1: wordAnchorMatrix = innerAnchorMatrix
  have hR_in16 : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper q₀ (16 * R) :=
    (inner_radial_ball_polygon T.geometry upper hadm_16.1 hadm_16.2.2.2 hR_pos
      (by linarith only [hadm.2.2.1, hqR]) (by linarith only [hR_pos])).1
  have hf_args_R : additiveBFormalArguments T.geometry S upper ‖q‖ (16 * R)
      (passagePointB S q Q (R : ℂ) y u) = innerFormalArgsAt S q z₀ y u (R : ℂ) := by
    rw [← innerFormalArgsAt_eq_formal T upper hadm_16.1 hadm_16.2.2.2 hq_ne y u hq2_poly16 hR_in16]
    have hpR := (hprof_eq (R : ℂ) (Or.inl (Or.inl hR_pass.1))).symm
    ext k
    unfold additiveBFormalArguments
    refine Fin.addCases (fun i_s => ?_) (fun j_o => ?_) k
    · simp only [Fin.append_left]; exact congrFun hpR i_s
    · simp [Fin.append_right, passagePointB, residualInnerAmplitudes]
  have hanc_eq : wordAnchorMatrix P upper R q Q y u w_word ε =
      innerAnchorMatrix P w_word R q z₀ y u ε := by
    ext a_i b_i
    unfold wordAnchorMatrix innerAnchorMatrix
    rw [hf_args_R]
  -- Part 2: kernel difference along Seg(R)
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  have hR0_pos : 0 < R₀ := by linarith only [hq0_pos, hadm.2.2.2]
  obtain ⟨_, _, hbox_R0, _⟩ :=
    residualInnerSlowArguments_boxes P hc' hcc C hq_pos hR0_pos hcap_R0 hw hu
  obtain ⟨_, _, hbox_16R, _⟩ :=
    residualInnerSlowArguments_boxes P hc' hcc C hq_pos (by positivity : 0 < 16 * R) hcap_16R hw hu
  refine ⟨hanc_eq, fun ζ hζ => ⟨hseg_pass ζ hζ, fun e => ?_⟩⟩
  have hf1 := innerContour_point_facts P hc' hcc Pc C upper hq_in hqR hcap_R0 hw hu
    (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hζ)
  have hz_in_R0 := (innerClock_half_mem_innerRoom T upper hθ3 hα_tilt hq_in hadm).1
  have hw_diff := hwide e upper q₀ R₀ (16 * R) (q / 2) ζ (residualInnerAmplitudes S q z₀ y) u
    hadm.1 hadm.2.2.2 hR0_16R hz_in_R0 hq2_in16 hf1.2.2.1.1 hf1.2.1.2.2.2
    hbox_R0 hbox_16R hu_st8
  have hζ_pass := hseg_pass ζ hζ
  have hmod_eq := entry_moduli_congr T (w_word e) upper hadm_16.1 hadm_16.2.2.2
    hq_th_pass h4q_16R hadm.2.2.1.le hq2_in16 hpass_dom_R.1 hbox_16R hpass_dom_R.2.2.1
    hprof_eq (fun _ => by simp [residualInnerAmplitudes, passagePointB, Fin.append_right])
    hu_st (Or.inl (Or.inl hζ_pass.1))
  have hpass_pt : (((passagePointB S q Q (R : ℂ) y u).1.1, ζ,
      (passagePointB S q Q (R : ℂ) y u).1.2.2), u) =
      passagePointB S q Q ζ y u := rfl
  dsimp only [y] at hpass_pt hmod_eq hw_diff ⊢
  rw [hpass_pt] at hmod_eq
  have hexp_R0 : Real.exp (-(c_w * R₀)) = Real.exp (-(c_w * (2 * R))) := by rw [hR0_eq]
  rw [hmod_eq, norm_sub_rev, hexp_R0] at hw_diff
  have hζ1 : 1 ≤ ‖ζ‖ := by linarith only [hf1.2.1.1]
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le zero_lt_one hζ1
  have hp_pow : ‖Complex.exp (((letterFastPower S (w_word e) : ℚ) : ℂ) * Complex.log ζ)‖ ≤
      (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
    rw [norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
    exact (rpow_le_pow_of_one_le hζ1 (by linarith only [hf1.2.1.2.2.1, hR1] : ‖ζ‖ ≤ 5 * (1 + R))
      (abs_letterFastPower_le_wordAbsDegreeBound w_word e)).trans_eq (mul_pow 5 (1 + R) D_abs)
  unfold letterKernel innerLetterKernel
  rw [← sub_mul, norm_mul, show -(2 * c_w * R) = -(c_w * (2 * R)) by ring]
  calc _ ≤ (C_w * Real.exp (-(c_w * (2 * R)))) * ((5 : ℝ) ^ D_abs * (1 + R) ^ D_abs) :=
        mul_le_mul hw_diff hp_pow (norm_nonneg _) (by positivity)
    _ = (C_w * (5 : ℝ) ^ D_abs) * (1 + R) ^ D_abs * Real.exp (-(c_w * (2 * R))) := by ring

theorem wordInner_link
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {n L : ℕ}
    (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ≤
      let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
      let K_tot := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
      min (c_all / 2) (1 / (16 * K_tot)))
    (G_param : SlowChargeInnerParam (additiveBDenominator S)
      (additiveBChargeRadius (additiveBDenominator S))
      (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc)
      (additiveBChargeRoom C
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) upper)
    (hG_center : G_param.center = (S.stateCenter : ℂ))
    (hG_rad : G_param.radius = P.ordinaryRadius / 2)
    (hG_inner : G_param.inner = wordInnerVal P C (additiveBChargeTheta0 Pc) upper w_word i m ε) :
    SlowChargeInnerParamLink (additiveBChargeSlope0 S Pc) G_param
      (fun R q Q w u =>
        Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
          Complex.log q) *
        wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w) u w_word ε q i m) := by
  let d := additiveBDenominator S
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  let C_lb := Classical.choose (exists_wordLateralBounds P upper w_word)
  let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
  let K_tot := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
  have hlat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  rcases hlat with ⟨hC1, hc_pos, hK1, _, _, hKB, hlb, _⟩
  let p_cut : ℝ := min (c_all / 2) (1 / (16 * K_tot))
  have hp_pos : 0 < p_cut := lt_min (half_pos hc_pos) (by positivity)
  have hpK1 : p_cut * K_tot ≤ 1 / 8 := by
    have h1 : p_cut ≤ 1 / (16 * K_tot) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hK1)
    have hK_ne : K_tot ≠ 0 := (lt_of_lt_of_le zero_lt_one hK1).ne'
    have hdiv : 1 / (16 * K_tot) * K_tot = 1 / 16 := by field_simp [hK_ne]
    linarith only [hm, hdiv]
  have hε_p : ε ≤ p_cut := hε_le
  obtain ⟨c_K, C_K, hcK_pos, hCK1, hker_link⟩ :=
    passage_inner_kernel_diff P hc' hcc Pc C upper w_word ε
  let D_abs := wordAbsDegreeBound w_word
  let C_init : ℝ := 1 + 2 * K_tot * (7 : ℝ) ^ L
  let P_Y : ℕ := L * (1 + D_abs) + (D_abs + L)
  let C_Y : ℝ := (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * C_init
  let N_poly : ℕ := D_abs + L * (1 + D_abs) + (1 + D_abs + P_Y)
  let C_R : ℝ := (2 : ℝ) ^ D_abs *
    (3 * 5 * ((C_lb + C_K) * (5 : ℝ) ^ D_abs)) ^ L * (2 * 5 * C_K * C_Y)
  let δ_Q : ℝ := c_K / 8
  have hδQ_pos : 0 < δ_Q := by dsimp [δ_Q]; positivity
  let C_Q : ℝ := max 1 (C_R * (9 : ℝ) ^ N_poly *
    ((N_poly.factorial : ℝ) * (2 / δ_Q) ^ N_poly))
  refine ⟨32 * θ₀ + 32, δ_Q / 2, C_Q, half_pos hδQ_pos,
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
  intro q Q hqQ hQT w hw R hQR hRQ hqR u hu
  rw [hG_inner]
  have hd : 0 < d := additiveBDenominator_pos S
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hθ1 : 1 ≤ θ₀ := by linarith only [hθ3]
  have hα_tilt : α₀ ≤ T.geometry.tilt / 64 :=
    (min_le_left _ _).trans ((half_le_self Pc.angle_positive.le).trans Pc.angle_small)
  obtain ⟨_, _, hq_in⟩ := wideClockRoom_clocks_ne_zero hθ1 hqQ
  have hq3 : 3 < ‖q‖ := (lt_of_le_of_lt hθ3 hq_in.1).trans_le (Complex.re_le_norm q)
  have hq1 : 1 ≤ ‖q‖ := by linarith only [hq3]
  have hq_pos : 0 < ‖q‖ := by linarith only [hq3]
  have hQ1 : 1 ≤ ‖Q‖ := by linarith only [hQT, hθ3]
  have hR1 : 1 ≤ R := by linarith only [hq3, hqR]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h1R_ge1 : 1 ≤ 1 + R := by linarith only [hR1]
  have hu' : ‖u - (S.stateCenter : ℂ)‖ < P.ordinaryRadius / 2 := by
    rw [hG_center, hG_rad] at hu
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  obtain ⟨_, _, _, _, _, hst64, _⟩ := commonRadii_bounds P
  have hu_st : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    linarith only [hu', hst64, P.ordinaryRadius_positive]
  let y := additiveBComplexBounded C w
  let z₀ := chargeArguments d q Q 0
  let q₀ := residualInnerModulus T θ₀ q R
  let R₀ := residualOuterModulus θ₀ R
  obtain ⟨hanc_eq, hseg_ker⟩ := hker_link q Q hqQ hQT w hw R hQR hRQ hqR u hu'
  have hwide_z := chargeArguments_wide hd hθ1 upper hqQ hRQ
  have hz0_2r : ‖z₀‖ < 2 * additiveBChargeRadius d := by
    have h1 : ‖chargeArguments d q Q‖ < 2 * additiveAChargeRadius d := by
      simpa [Metric.mem_ball, dist_zero_right] using hwide_z.1
    exact (norm_le_pi_norm (chargeArguments d q Q) 0).trans_lt h1
  have hcap_R0 := domR_cap_R0 S hq_in hz0_2r hwide_z.2
  obtain ⟨hadm, _⟩ := residualModuli_admissible Pc hq_in hqR
  have hq0_pos : 0 < q₀ := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hadm.1
  have h4q_16R : 4 * ‖q‖ < 16 * R := by linarith only [hqR, hR_pos]
  obtain ⟨hU_pass, hs_pass, hstar_pass, _, _⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq_pos h4q_16R
  obtain ⟨hU_in, hs_in, hstar_in, _, _⟩ :=
    passagePrincipalPolygon_facts T.geometry upper hq0_pos hadm.2.2.2
  have hRf := innerContour_point_facts P hc' hcc Pc C upper hq_in hqR hcap_R0 hw hu'
    (Or.inl ⟨R, hqR, by linarith only [hR_pos], rfl⟩)
  have hR_norm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hR_pass : (R : ℂ) ∈ passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R) :=
    (hseg_ker (R : ℂ) (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)).1
  have ha_pass : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
      (letterKernel T upper R q Q y u (w_word r_idx))
      (passagePrincipalPolygon T.geometry upper ‖q‖ (16 * R)) :=
    fun r_idx => letterKernel_analytic P hc' hcc Pc upper hqQ
      (by linarith only [hqR, hR_pos]) (by linarith only [hRQ])
      (chargeRoom_to_boundedBox_full P C hw) hu_st (w_word r_idx)
  have ha_in : ∀ r_idx : Fin L, AnalyticOnNhd ℂ
      (innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word r_idx))
      (passagePrincipalPolygon T.geometry upper q₀ R₀) :=
    fun r_idx => innerLetterKernel_analytic_on_polygon P hc' hcc C upper hθ3 hα_tilt hq_in hadm
      hcap_R0 hw hu' (w_word r_idx)
  let Y₁ := wordFundamentalMatrix P upper R q Q y u w_word ε
  let Y₂ := innerWordMatrix P θ₀ upper w_word ε R q z₀ y u
  have hY2_eq : ∀ w', Y₂ w' = superdiagODESolve (passagePrincipalPolygon T.geometry upper q₀ R₀)
      (lateralApex upper * (q₀ : ℂ)) (R : ℂ)
      (fun r_idx => innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word r_idx))
      (innerAnchorMatrix P w_word R q z₀ y u ε) w' :=
    fun w' => by dsimp only [Y₂, q₀, R₀]; unfold innerWordMatrix; simp [hR_pos]
  -- Polynomial bound on Y₂ along Seg(R)
  have hY2_init : ∀ a_i b_i : Fin (L + 1), a_i ≤ b_i →
      ‖Y₂ (R : ℂ) a_i b_i‖ ≤ C_init * (1 + R) ^ (D_abs + L) := by
    intro a_i b_i hab
    have hY2_R : Y₂ (R : ℂ) a_i b_i = innerAnchorMatrix P w_word R q z₀ y u ε a_i b_i := by
      rw [hY2_eq, superdiagODESolve_eval_base]
    rw [hY2_R]
    by_cases haeq : a_i = b_i
    · subst haeq; rw [(innerAnchorMatrix_unitUpperTriangular P w_word R q z₀ y u ε).1 a_i, norm_one]
      refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ h1R_ge1)
      have hnn : 0 ≤ 2 * K_tot * (7 : ℝ) ^ L := by positivity
      dsimp [C_init]; linarith only [hnn]
    · have hnlt : ¬ (b_i < a_i) := not_lt.mpr hab
      have hanc : innerAnchorMatrix P w_word R q z₀ y u ε a_i b_i =
          (P.formal L (wordEntries w_word) (wordDegrees w_word)).truncation a_i.val b_i.val
            (max 1 ⌊ε * R⌋₊) (innerFormalArgsAt S q z₀ y u (R : ℂ))
            (Complex.log (R : ℂ)) (Complex.log q) := by
        unfold innerAnchorMatrix; simp [haeq, hnlt]
      rw [hanc]
      refine (truncation_poly_bound P w_word a_i b_i hab hK1 hKB hpK1
        (by rw [hR_norm]; exact hR1) (by rw [hR_norm]; linarith only [hR_pos])
        hRf.2.2.2.2.2.2.2.2 hRf.2.2.2.2.2.2.2.1.1 hRf.2.2.2.2.2.2.2.1.2 ?_).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C_init]; linarith) (by positivity))
      intro j hj1 hj_lt
      rw [hR_norm]
      rcases max_choice 1 ⌊ε * R⌋₊ with hm | hm
      · rw [hm] at hj_lt; omega
      · rw [hm] at hj_lt
        exact ((by exact_mod_cast hj_lt.le : (j : ℝ) ≤ (⌊ε * R⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))).trans
          (mul_le_mul_of_nonneg_right hε_p hR_pos.le)
  have hY2_seg : ∀ ζ, ((∃ t ∈ Icc (0 : ℝ) 1, ζ = (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ))) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)))) →
      ∀ a_i b_i : Fin (L + 1), a_i ≤ b_i → ‖Y₂ ζ a_i b_i‖ ≤ C_Y * (1 + R) ^ P_Y := by
    intro ζ hζ a_i b_i hab
    have hCi1 : 1 ≤ C_init * (1 + R) ^ (D_abs + L) := by
      refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ h1R_ge1)
      have hnn : 0 ≤ 2 * K_tot * (7 : ℝ) ^ L := by positivity
      dsimp [C_init]; linarith only [hnn]
    have h1 := innerWordMatrix_twoSeg_bound P hc' hcc Pc C upper w_word hC1 hlb hq_in hqR
      hcap_R0 hw hu' hqR (by linarith only [hR_pos]) hCi1 hY2_init ζ hζ a_i b_i hab
    have hB_le : 2 * max R ‖q‖ + 1 ≤ 5 * (1 + R) := by
      have hm : max R ‖q‖ ≤ 2 * R := max_le (by linarith only [hR_pos]) hqR.le
      linarith only [hm, hR1]
    have hfac_le : (3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs)) ^ L ≤
        (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
      have hbase : 3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs) ≤
          (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
        have hp_le : (2 * max R ‖q‖ + 1) ^ D_abs ≤ (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
          calc (2 * max R ‖q‖ + 1) ^ D_abs ≤ (5 * (1 + R)) ^ D_abs :=
                pow_le_pow_left₀ (by positivity) hB_le D_abs
            _ = (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := mul_pow 5 (1 + R) D_abs
        calc 3 * (2 * max R ‖q‖ + 1) * (C_lb * (2 * max R ‖q‖ + 1) ^ D_abs)
            ≤ 3 * (5 * (1 + R)) * (C_lb * ((5 : ℝ) ^ D_abs * (1 + R) ^ D_abs)) :=
              mul_le_mul (by linarith only [hB_le])
                (mul_le_mul_of_nonneg_left hp_le (zero_le_one.trans hC1))
                (by positivity) (by positivity)
          _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
              rw [pow_add, pow_one]; ring
      calc _ ≤ ((3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs)) ^ L :=
            pow_le_pow_left₀ (by positivity) hbase L
        _ = (3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
            rw [mul_pow, ← pow_mul, mul_comm (1 + D_abs) L]
    calc ‖Y₂ ζ a_i b_i‖
        ≤ ((3 * 5 * (C_lb * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs))) *
            (C_init * (1 + R) ^ (D_abs + L)) :=
          h1.trans (mul_le_mul_of_nonneg_right hfac_le (zero_le_one.trans hCi1))
      _ = C_Y * (1 + R) ^ P_Y := by dsimp [C_Y, P_Y]; rw [pow_add]; ring
  -- Apply superdiag_two_segment_bound to Y₁ and Y₂ with δ₀ = 0
  let Λ_R : ℝ := 5 * (1 + R)
  let M_K1 : ℝ := (C_lb + C_K) * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs
  let δ_KR : ℝ := C_K * (1 + R) ^ D_abs * Real.exp (-(c_K * R))
  let M_YR : ℝ := C_Y * (1 + R) ^ P_Y
  have hseg1 : ‖(‖q‖ : ℂ) - (R : ℂ)‖ ≤ Λ_R := by
    have h1 := norm_sub_le (‖q‖ : ℂ) (R : ℂ)
    have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    rw [hqn, hR_norm] at h1; dsimp [Λ_R]; linarith only [h1, hqR, hR1]
  have hseg2 : ‖q - (‖q‖ : ℂ)‖ ≤ Λ_R := by
    have h1 := norm_sub_le q (‖q‖ : ℂ)
    have hqn : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
    rw [hqn] at h1; dsimp [Λ_R]; linarith only [h1, hqR, hR1]
  have hΛ1 : 1 ≤ Λ_R := by dsimp [Λ_R]; linarith only [hR1]
  have hMK1_1 : 1 ≤ M_K1 := by
    dsimp [M_K1]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hC1, hCK1]) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ h1R_ge1)
  have htwo := superdiag_two_segment_bound (Y₁ := Y₁) (Y₂ := Y₂)
    (K₁ := fun r_idx => letterKernel T upper R q Q y u (w_word r_idx))
    (K₂ := fun r_idx => innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word r_idx))
    (Λ := Λ_R) (M_K := M_K1) (M_Y := M_YR) (δ₀ := 0) (δ_K := δ_KR)
    hΛ1 hMK1_1 (by dsimp [M_YR, C_Y, C_init]; positivity) le_rfl (by dsimp [δ_KR]; positivity)
    hseg1 hseg2
    (fun w' hw' b_i c_i =>
      superdiagODESolve_hasDerivAt hU_pass hs_pass hstar_pass hR_pass ha_pass
        (wordAnchorMatrix P upper R q Q y u w_word ε) (hseg_ker w' hw').1 b_i c_i)
    (fun w' hw' b_i c_i => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq_in hqR hcap_R0 hw hu'
        (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
      have hd := superdiagODESolve_hasDerivAt hU_in hs_in hstar_in hRf.2.2.1 ha_in
        (innerAnchorMatrix P w_word R q z₀ y u ε) hf.2.2.1 b_i c_i
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by rw [hY2_eq])).congr_deriv
        (by rw [hY2_eq]))
    (fun w' hw' b_i => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq_in hqR hcap_R0 hw hu'
        (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
      have hu1 := superdiagODESolve_unitUpperTriangular hU_pass hs_pass hstar_pass hR_pass ha_pass
        (wordAnchorMatrix_unitUpperTriangular P upper R q Q y u w_word ε).1
        (wordAnchorMatrix_unitUpperTriangular P upper R q Q y u w_word ε).2 (hseg_ker w' hw').1
      have hu2 := superdiagODESolve_unitUpperTriangular hU_in hs_in hstar_in hRf.2.2.1 ha_in
        (innerAnchorMatrix_unitUpperTriangular P w_word R q z₀ y u ε).1
        (innerAnchorMatrix_unitUpperTriangular P w_word R q z₀ y u ε).2 hf.2.2.1
      dsimp only [Y₁, wordFundamentalMatrix]
      rw [hY2_eq, hu1.1 b_i, hu2.1 b_i, sub_self, norm_zero])
    (fun b_i c_i _ => by
      dsimp only [Y₁, wordFundamentalMatrix]
      rw [hY2_eq, superdiagODESolve_eval_base, superdiagODESolve_eval_base, hanc_eq,
        sub_self, norm_zero])
    (fun w' hw' e => by
      have hf := innerContour_point_facts P hc' hcc Pc C upper hq_in hqR hcap_R0 hw hu'
        (twoSeg_mem_contour hq_pos hqR hqR (by linarith only [hR_pos]) hw')
      have hζ1 : 1 ≤ ‖w'‖ := by linarith only [hf.2.1.1]
      have hζ_pos : 0 < ‖w'‖ := lt_of_lt_of_le zero_lt_one hζ1
      have hE_bd := hlb e q₀ R₀ (q / 2) w' (residualInnerSlowArguments S q z₀ y u)
        hf.1.2.2.1 hf.1.2.2.2 hf.2.2.2.2.2.2.1
      rw [additiveBSlowPoint_residualInnerSlowArguments] at hE_bd
      have hK2_bd : ‖innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w'‖ ≤
          C_lb * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
        unfold innerLetterKernel
        rw [norm_mul, norm_exp_rat_mul_log_eq_rpow _ hζ_pos]
        exact (mul_le_mul hE_bd
          ((rpow_le_pow_of_one_le hζ1 (by linarith only [hf.2.1.2.2.1, hR1] : ‖w'‖ ≤ 5 * (1 + R))
            (abs_letterFastPower_le_wordAbsDegreeBound w_word e)).trans_eq (mul_pow 5 (1 + R) D_abs))
          (by positivity) (zero_le_one.trans hC1)).trans_eq (by ring)
      have hKd : ‖letterKernel T upper R q Q y u (w_word e) w' -
            innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w'‖ ≤
          C_K * (1 + R) ^ D_abs * 1 :=
        ((hseg_ker w' hw').2 e).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hcK_pos.le hR_pos.le)))
            (by positivity))
      have htri : ‖letterKernel T upper R q Q y u (w_word e) w'‖ ≤
          ‖innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w'‖ +
          ‖letterKernel T upper R q Q y u (w_word e) w' -
            innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w'‖ := by
        calc ‖letterKernel T upper R q Q y u (w_word e) w'‖
            = ‖innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w' +
                (letterKernel T upper R q Q y u (w_word e) w' -
                  innerLetterKernel T upper q₀ R₀ q z₀ y u (w_word e) w')‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h5_1 : 1 ≤ (5 : ℝ) ^ D_abs := one_le_pow₀ (by norm_num)
      have hCK_le : C_K * (1 + R) ^ D_abs * 1 ≤ C_K * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
        calc C_K * (1 + R) ^ D_abs * 1 = C_K * 1 * (1 + R) ^ D_abs := by ring
          _ ≤ C_K * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h5_1 (zero_le_one.trans hCK1)) (by positivity)
      dsimp only [M_K1]
      linarith only [htri, hK2_bd, hKd, hCK_le, show
        C_lb * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs + C_K * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs =
        (C_lb + C_K) * (5 : ℝ) ^ D_abs * (1 + R) ^ D_abs by ring])
    (fun w' hw' e => (hseg_ker w' hw').2 e)
    hY2_seg q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩) i m him.le
  -- Convert C_R * (1 + R) ^ N_poly * exp(-c_K * R) to C_Q * exp(-(δ_Q / 2 * ‖Q‖))
  have hqn_le : ‖Complex.exp
      (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q)‖ ≤
      (2 : ℝ) ^ D_abs * (1 + R) ^ D_abs := by
    have hexp_n := norm_exp_rat_mul_log_eq_rpow
      (-(slowWordDegree (wordDegrees w_word) i.val m.val)) hq_pos
    simpa only [Rat.cast_neg, neg_mul] using hexp_n.trans_le
      ((rpow_le_pow_of_one_le hq1 (by linarith only [hqR] : ‖q‖ ≤ 2 * (1 + R))
        (by rw [Rat.cast_neg, abs_neg]; exact (wordDecayExp_facts w_word i m).1)).trans_eq
        (mul_pow 2 (1 + R) D_abs))
  have hpow_3 : (3 * Λ_R * M_K1) ^ (m.val - i.val) ≤
      (3 * 5 * ((C_lb + C_K) * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
    have hm1 : 1 ≤ Λ_R * M_K1 := one_le_mul_of_one_le_of_one_le hΛ1 hMK1_1
    have h2 : 3 * Λ_R * M_K1 =
        (3 * 5 * ((C_lb + C_K) * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs) := by
      dsimp [Λ_R, M_K1]; rw [pow_add, pow_one]; ring
    calc (3 * Λ_R * M_K1) ^ (m.val - i.val)
        ≤ (3 * Λ_R * M_K1) ^ L := pow_le_pow_right₀ (by linarith only [hm1]) (by omega)
      _ = ((3 * 5 * ((C_lb + C_K) * (5 : ℝ) ^ D_abs)) * (1 + R) ^ (1 + D_abs)) ^ L := by rw [h2]
      _ = (3 * 5 * ((C_lb + C_K) * (5 : ℝ) ^ D_abs)) ^ L * (1 + R) ^ (L * (1 + D_abs)) := by
          rw [mul_pow, ← pow_mul, mul_comm (1 + D_abs) L]
  unfold wordInnerVal
  rw [← mul_sub, norm_mul]
  have hR_bd : ‖Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
        Complex.log q)‖ * ‖Y₁ q i m - Y₂ q i m‖ ≤
      C_R * (1 + R) ^ N_poly * Real.exp (-(c_K * R)) := by
    have hprod := mul_le_mul hqn_le
      (htwo.trans (mul_le_mul_of_nonneg_right hpow_3 (by dsimp [Λ_R, δ_KR, M_YR, C_Y, C_init]; positivity)))
      (norm_nonneg _) (by positivity)
    refine hprod.trans_eq ?_
    simp only [C_R, N_poly, Λ_R, δ_KR, M_YR, P_Y, zero_add, pow_add, pow_one]
    ring
  have h1R_9Q : (1 + R) ^ N_poly ≤ (9 : ℝ) ^ N_poly * ‖Q‖ ^ N_poly := by
    calc (1 + R) ^ N_poly ≤ (9 * ‖Q‖) ^ N_poly :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hQ1, hRQ]) N_poly
      _ = (9 : ℝ) ^ N_poly * ‖Q‖ ^ N_poly := mul_pow 9 ‖Q‖ N_poly
  have hexp_RQ : Real.exp (-(c_K * R)) ≤ Real.exp (-(δ_Q * ‖Q‖)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_left hQR hcK_pos.le
    dsimp [δ_Q]; linarith only [hm]
  have hpm := pow_mul_exp_neg_le hδQ_pos (norm_nonneg Q) N_poly
  calc _ ≤ C_R * ((9 : ℝ) ^ N_poly * ‖Q‖ ^ N_poly) * Real.exp (-(δ_Q * ‖Q‖)) :=
        hR_bd.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left h1R_9Q (by dsimp [C_R, C_Y, C_init]; positivity))
          hexp_RQ (Real.exp_pos _).le (by dsimp [C_R, C_Y, C_init]; positivity))
    _ = (C_R * (9 : ℝ) ^ N_poly) * (‖Q‖ ^ N_poly * Real.exp (-(δ_Q * ‖Q‖))) := by ring
    _ ≤ (C_R * (9 : ℝ) ^ N_poly) *
          ((N_poly.factorial : ℝ) * (2 / δ_Q) ^ N_poly * Real.exp (-(δ_Q / 2 * ‖Q‖))) :=
        mul_le_mul_of_nonneg_left hpm (by dsimp [C_R, C_Y, C_init]; positivity)
    _ ≤ C_Q * Real.exp (-(δ_Q / 2 * ‖Q‖)) := by
        have hrew : (C_R * (9 : ℝ) ^ N_poly) *
            ((N_poly.factorial : ℝ) * (2 / δ_Q) ^ N_poly * Real.exp (-(δ_Q / 2 * ‖Q‖))) =
            (C_R * (9 : ℝ) ^ N_poly * ((N_poly.factorial : ℝ) * (2 / δ_Q) ^ N_poly)) *
              Real.exp (-(δ_Q / 2 * ‖Q‖)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le

/-- Strict-upper inner word fundamental matrix entries `wordFundamentalMatrix ... q i m` (`i < m`)
are atomic on the wide clock room for every `0 < ε ≤ ε_in`. -/
theorem isAtomic_wordFundamental_inner
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (n : ℕ)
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
    {L : ℕ} (_hL : L ≤ n) (w_word : Fin L → DriftLetter S n) (i m : Fin (L + 1)) (him : i < m) :
    ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_in →
      IsAtomic (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S))
        (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc)
        (additiveBChargeRoom C
          (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
            (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
        upper
        (fun R q Q w =>
          wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
            (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε q i m) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  let room := additiveBChargeRoom C
    (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  let c_all := Classical.choose (Classical.choose_spec (exists_wordLateralBounds P upper w_word))
  let K_tot := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word)))
  have hlat := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_wordLateralBounds P upper w_word))))
  rcases hlat with ⟨_, hc_pos, hK1, _, _, _, _, _⟩
  let ε_in : ℝ := min (c_all / 2) (1 / (16 * K_tot))
  refine ⟨ε_in, lt_min (half_pos hc_pos) (by positivity), fun ε hε_pos hε_le => ?_⟩
  have hd : 0 < d := additiveBDenominator_pos S
  have hr : additiveAChargeRadius d ≤ r := le_of_eq rfl
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (additiveBChargeRadius_ge_sixteen d)
  have hθ3 : 3 ≤ θ₀ := le_max_left 3 Pc.threshold
  have hθ2 : 2 ≤ θ₀ := by linarith only [hθ3]
  have hθ1 : 1 ≤ θ₀ := by linarith only [hθ3]
  have hroom_open : IsOpen room := additiveBChargeRoom_isOpen C _ _ _
  obtain ⟨G_gev, hG1, hKB_G, hG_bd⟩ :=
    wordInner_bound P hc' hcc Pc C upper w_word i m him hε_pos hε_le
  let G_param : SlowChargeInnerParam d r θ₀ α₀ room upper :=
    { center := (S.stateCenter : ℂ)
      radius := P.ordinaryRadius / 2
      radius_pos := half_pos P.ordinaryRadius_positive
      inner := wordInnerVal P C θ₀ upper w_word i m ε
      innerFormal := wordInnerFormal P C w_word i m
      formalRadius := 8 * r
      formalRadius_gt := by linarith [additiveBChargeRadius_ge_sixteen d]
      gevrey := G_gev
      one_le_gevrey := hG1
      inner_analytic := wordInner_analytic P hc' hcc Pc C upper w_word i m ε
      inner_bound := hG_bd
      inner_anchor := wordInner_anchor P hc' hcc Pc C upper w_word i m him hε_pos hε_le
      innerFormal_analytic := wordInnerFormal_analytic P hc' hcc C w_word i m him
      innerFormal_bound := fun k z w u hz hw hu =>
        wordInnerFormal_bound P hc' hcc C w_word i m him hKB_G k hz hw hu
      inner_formal := wordInner_formal P hc' hcc Pc C upper w_word i m him hε_pos hε_le }
  have hG_link := wordInner_link P hc' hcc Pc C upper w_word i m him hε_pos hε_le
    G_param rfl rfl rfl
  obtain ⟨I_H0, hI_mem, hI_mem0, hI_link⟩ :=
    exists_pureLeftFactor_ordinary P hc' hcc Pc C upper n u_dummy T₁ hflow
  have hrad_half : P.ordinaryRadius / 8 ≤ G_param.radius / 2 := by
    change P.ordinaryRadius / 8 ≤ (P.ordinaryRadius / 2) / 2
    linarith [P.ordinaryRadius_positive]
  obtain ⟨I_comp, _, hlink_comp⟩ := SlowChargeInnerParam.exists_comp hd hr hθ2 hroom_open
    G_param I_H0
    (fun R q z w hv hw => (hI_mem R q z w hv hw).trans hrad_half)
    (fun z w hz hw => (hI_mem0 z w (lt_of_lt_of_le hz (min_le_right _ _)) hw).trans hrad_half)
    hG_link hI_link
  have hrescaled_at : IsAtomic d r θ₀ s₀ α₀ room upper
      (fun R q Q w =>
        Complex.exp (-((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
          Complex.log q) *
        wordFundamentalMatrix P upper R q Q (additiveBComplexBounded C w)
          (u_dummy R q Q (additiveBComplexBounded C w) 0 0) w_word ε q i m) :=
    isAtomic_ofInner hr_pos I_comp hlink_comp
  have hpref_at : IsAtomic d r θ₀ s₀ α₀ room upper
      (fun _ q Q _ => chargePrefactor d (wordDegreeNum S w_word i.val m.val, 0, 0, 0) q Q) :=
    isAtomic_prefactor d r θ₀ s₀ α₀ room upper (wordDegreeNum S w_word i.val m.val, 0, 0, 0)
  have hprod_at := isAtomic_mul hd hr hθ1 hpref_at hrescaled_at
  refine isAtomic_congr hprod_at 0 fun q Q hqQ _ w _ R _ _ _ => ?_
  have hq_ne := (wideClockRoom_clocks_ne_zero hθ1 hqQ).1
  have hpref_eq : chargePrefactor d (wordDegreeNum S w_word i.val m.val, 0, 0, 0) q Q =
      Complex.exp (((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) *
        Complex.log q) := by
    unfold chargePrefactor
    rw [chargePower_zero_exp, pow_zero, pow_zero, mul_one, mul_one, mul_one,
      ← exp_wordDegree_mul_log_eq_chargePower S w_word i.val m.val hq_ne]
  have hexp0 : ((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q +
      -((slowWordDegree (wordDegrees w_word) i.val m.val : ℚ) : ℂ) * Complex.log q = 0 := by ring
  rw [hpref_eq, ← mul_assoc, ← Complex.exp_add, hexp0, Complex.exp_zero, one_mul]

end Hilbert16.AdditiveB
