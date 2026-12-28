import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Taylor coefficients of the dummy-charge flow in the dummy charge -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open MeasureTheory intervalIntegral
open scoped BigOperators

/-- The left profiles vanish at the dummy charge `0`, since every left weight is positive. -/
private lemma outerLeftProfilesB_zero (S : AdditiveBSpec) (q w : ℂ) (e : ComplexSpace S.left.count)
    (j : Fin S.left.count) :
    outerLeftProfilesB S q w e 0 j = 0 := by
  simp [outerLeftProfilesB, (S.left.positive j).ne']

/-- A monomial in fast variables that all vanish is zero at every nonzero multi-index. -/
private lemma fastMonomial_eq_zero_of_ne {n : ℕ} (z : ComplexSpace n) (hz : ∀ i, z i = 0)
    (m : Fin n → ℕ) (hm : m ≠ 0) : fastMonomial z m = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hi' : m i ≠ 0 := hi
  unfold fastMonomial
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz i, zero_pow hi'])

/-- The retained drift vanishes at the dummy charge `0`: a term with nonzero left index contains a
vanishing profile, and a term with zero left index has left charge `0`, so the drift support kills it. -/
private lemma driftB_at_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (upper : Bool) (q₀ R : ℝ) (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (v : ℂ) :
    driftB T K upper q₀ R q Q w y 0 v = 0 := by
  unfold driftB retainedDrift
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
  by_cases hm : m = 0
  · subst hm
    have hcharge : additiveLeftCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) = 0 := by
      simp [additiveLeftCharge]
    rw [T.drift_support upper q₀ R _ _ (Or.inl hcharge), zero_mul, zero_mul]
  · rw [fastMonomial_eq_zero_of_ne _ (outerLeftProfilesB_zero S q w y.2.2.1) m hm, mul_zero, zero_mul]

/-- The Cauchy coefficient of order `0` of a function analytic on a disc containing the circle of
radius `ρ` is its value at the centre. -/
private lemma cauchyTaylorCoeff_zero_eq_apply {ρ R' : ℝ} (hρ : 0 < ρ) (hR : ρ < R') {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) R')) :
    cauchyTaylorCoeff ρ f 0 = f 0 := by
  have hw : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hc : ContinuousOn f (Metric.closedBall (0 : ℂ) ρ) :=
    (hf.continuousOn).mono (Metric.closedBall_subset_ball hR)
  have hd : ∀ x ∈ Metric.ball (0 : ℂ) ρ \ (∅ : Set ℂ), DifferentiableAt ℂ f x := fun x hx =>
    (hf x (Metric.ball_subset_ball hR.le hx.1)).differentiableAt
  have key := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) Set.countable_empty hw hc hd
  unfold cauchyTaylorCoeff
  simpa [smul_eq_mul, sub_zero, pow_one] using key

/-- Cauchy coefficients are linear on functions continuous on the circle. -/
private lemma cauchyTaylorCoeff_add {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ))
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) ρ)) (j : ℕ) :
    cauchyTaylorCoeff ρ (fun z => f z + g z) j =
      cauchyTaylorCoeff ρ f j + cauchyTaylorCoeff ρ g j := by
  unfold cauchyTaylorCoeff
  have hne : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, z ≠ 0 := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact norm_ne_zero_iff.mp (hz ▸ hρ.ne')
  have hker : ContinuousOn (fun z : ℂ => z⁻¹ ^ (j + 1)) (Metric.sphere (0 : ℂ) ρ) :=
    (continuousOn_id.inv₀ hne).pow _
  have hIf : CircleIntegrable (fun z => z⁻¹ ^ (j + 1) * f z) 0 ρ :=
    (hker.mul hf).circleIntegrable hρ.le
  have hIg : CircleIntegrable (fun z => z⁻¹ ^ (j + 1) * g z) 0 ρ :=
    (hker.mul hg).circleIntegrable hρ.le
  have heq : (fun z => z⁻¹ ^ (j + 1) * (f z + g z)) =
      fun z => (z⁻¹ ^ (j + 1) * f z) + (z⁻¹ ^ (j + 1) * g z) := by
    ext z
    ring
  rw [heq, circleIntegral.integral_add hIf hIg, mul_add]

set_option maxHeartbeats 2000000 in
/-- The Taylor coefficients in the dummy charge of a dummy-charge flow: the coefficient of order `0` is constant along the passage
(every retained drift monomial has positive left charge, so the drift vanishes at `P = 0`), and the coefficient of order `k` is its
initial value plus the integral of the `k`-th coefficient of the drift along the passage; the charge coefficient of order `n` is the
endpoint coefficient plus the `n`-th coefficient of the final transformation.
Proof sketch: `cauchyTaylorCoeff ρ f k` is linear in `f`; with `ρ := dummyRadius T K Q` and `u` continuous on the closed disc times
`[0, 1]` and analytic in `P` (`isDummyTruncatedFlow_iff`), differentiate under the circle integral (`hasDerivWithinAt` of the parametric
circle integral: dominated by continuity on the compact `sphere × [0,1]`, or integrate the derivative identity in `τ` first and swap
the integrals by Fubini, `intervalIntegral_integral_swap`-type for the circle integral). (a) `driftB … 0 u = 0`: `outerLeftProfilesB … 0` is
`0` in every slot of positive weight (`S.left.weight_pos`… `ChargeList.positive`), so `fastMonomial E m = 0` unless `m = 0`, and
`T.driftCoefficient … (Fin.append 0 n) = 0` (`T.drift_support`: left charge `0`). Hence `u 0 τ = u 0 0`, and the `0`-th coefficient
of the trajectory is that of `P ↦ u P 0` at every `τ` (proved). (b) For `P` on the circle `‖P‖ = ρ` (inside the disc of radius `2ρ`):
`u P τ = u P 0 + ∫_0^τ γ' · drift` (fundamental theorem of calculus from the `HasDerivWithinAt` of the flow, the derivative continuous in `t`
by `hdrift`); split the circle integral (both parts continuous on the circle) and swap it with the `t`-integral (Fubini for the
continuous integrand `hdrift` on the compact `sphere × [0, τ]`; `circleIntegral` is an interval integral in the angle). (c)
`dummyEndpointValue_eq`, then linearity of the circle integral (`u · 1` continuous on the circle by the flow's continuity, the final
transformation by `hout`). Source: `06-additive.tex:1147–1176`. -/
theorem dummyFlow_taylor {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool)
    (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ → ℝ → ℂ)
    (hu : IsDummyTruncatedFlow T K upper R q Q y u) (hρ : 0 < dummyRadius T K Q)
    (hdrift : ContinuousOn (fun pt : ℂ × ℝ =>
        additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q pt.2 *
          driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q pt.2) y
            pt.1 (u pt.1 pt.2))
      (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q) ×ˢ Icc (0 : ℝ) 1))
    (hout : ContinuousOn (fun P => outerTransformB T K upper ‖q‖ (16 * R) q Q
        (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P (u P 1)) (Metric.ball (0 : ℂ) (2 * dummyRadius T K Q))) :
    let M := passageMargin (additiveBRoomData S)
    let ρ := dummyRadius T K Q
    (∀ τ ∈ Icc (0 : ℝ) 1, cauchyTaylorCoeff ρ (fun P => u P τ) 0 = cauchyTaylorCoeff ρ (fun P => u P 0) 0) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ τ ∈ Icc (0 : ℝ) 1,
      cauchyTaylorCoeff ρ (fun P => u P τ) k = cauchyTaylorCoeff ρ (fun P => u P 0) k +
        ∫ t in (0 : ℝ)..τ, additiveBPassagePathDeriv M q y.1 Q t *
          cauchyTaylorCoeff ρ (fun P => driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath M q y.1 Q t) y P
            (u P t)) k) ∧
    ∀ n : ℕ, cauchyTaylorCoeff ρ (dummyEndpointValue T K upper R q Q y u) n =
      cauchyTaylorCoeff ρ (fun P => u P 1) n +
        cauchyTaylorCoeff ρ (fun P => outerTransformB T K upper ‖q‖ (16 * R) q Q
          (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P (u P 1)) n := by
  intro M ρ
  obtain ⟨-, hana, hrest⟩ := (isDummyTruncatedFlow_iff T K upper R q Q y u).mp hu
  have hρpos : 0 < ρ := hρ
  have hRlt : ρ < 2 * ρ := by linarith
  have hcoeff : ∀ τ ∈ Icc (0 : ℝ) 1, cauchyTaylorCoeff ρ (fun P => u P τ) 0 = u 0 τ := fun τ hτ =>
    cauchyTaylorCoeff_zero_eq_apply hρpos hRlt (hana τ hτ)
  have hd0 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => u 0 t) 0 (Icc 0 1) τ := by
    intro τ hτ
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ρ) :=
      Metric.mem_ball_self (by linarith : (0 : ℝ) < 2 * ρ)
    have h := ((hrest 0 h0mem).2 τ hτ).2
    rw [driftB_at_zero, mul_zero] at h
    exact h
  have hconst : ∀ τ ∈ Icc (0 : ℝ) 1, u 0 τ = u 0 0 := by
    have hdiff : DifferentiableOn ℝ (fun t => u 0 t) (Icc 0 1) :=
      fun τ hτ => (hd0 τ hτ).differentiableWithinAt
    refine constant_of_derivWithin_zero hdiff ?_
    intro x hx
    exact (hd0 x (Ico_subset_Icc_self hx)).derivWithin
      ((uniqueDiffOn_Icc one_pos) x (Ico_subset_Icc_self hx))
  have hsphere : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (2 * ρ) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, hz]
    linarith
  refine ⟨fun τ hτ => ?_, ?_, ?_⟩
  · rw [hcoeff τ hτ, hcoeff 0 (left_mem_Icc.mpr zero_le_one)]
    exact hconst τ hτ
  · intro k _hk τ hτ
    set γ : ℝ → ℂ := circleMap 0 ρ
    set pathDeriv : ℝ → ℂ := fun t => additiveBPassagePathDeriv M q y.1 Q t
    set driftAt : ℝ → ℂ → ℂ := fun t P =>
      driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath M q y.1 Q t) y P (u P t)
    set g : ℂ → ℝ → ℂ := fun P t => pathDeriv t * driftAt t P
    set ker : ℝ → ℂ := fun θ => deriv γ θ * (γ θ)⁻¹ ^ (k + 1)
    set cfac : ℂ := (2 * Real.pi * Complex.I)⁻¹
    let integrand : ℂ × ℝ → ℂ := fun pt =>
      additiveBPassagePathDeriv M q y.1 Q pt.2 *
        driftB T K upper ‖q‖ (16 * R) q Q (additiveBPassagePath M q y.1 Q pt.2) y pt.1 (u pt.1 pt.2)
    have hg_pt : ∀ P t, g P t = integrand (P, t) := fun _ _ => rfl
    have hdrift' : ContinuousOn integrand (Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1) := hdrift
    have hclamp_mem : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := by
      intro t ht
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hclamp_cont : Continuous (fun t : ℝ => max 0 (min 1 t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hker_cont : Continuous ker := by
      have hγne : ∀ θ, γ θ ≠ 0 := fun θ => circleMap_ne_center hρpos.ne'
      have hinv : Continuous (fun θ => (γ θ)⁻¹) :=
        Continuous.inv₀ (continuous_circleMap 0 ρ) hγne
      have hderiv_eq : ∀ θ, deriv γ θ = γ θ * Complex.I := fun θ => by
        simp [γ, deriv_circleMap]
      have hker_eq : ker = fun θ => (γ θ * Complex.I) * (γ θ)⁻¹ ^ (k + 1) := by
        ext θ
        simp [ker, hderiv_eq θ, mul_assoc]
      rw [hker_eq]
      exact ((continuous_circleMap 0 ρ).mul continuous_const).mul (hinv.pow _)
    have hu_on_circle : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (fun θ => u (γ θ) s) := by
      intro s hs
      refine ((hana s hs).continuousOn).comp_continuous (continuous_circleMap 0 ρ) ?_
      intro θ
      exact hsphere (circleMap_mem_sphere 0 hρpos.le θ)
    have hint_cont : Continuous (fun θ => ∫ t in (0 : ℝ)..τ, g (γ θ) t) := by
      let φ : ℝ × ℝ → ℂ × ℝ := fun p => (circleMap (0 : ℂ) ρ p.1, max 0 (min 1 p.2))
      have hφ : Continuous φ :=
        ((continuous_circleMap (0 : ℂ) ρ).comp continuous_fst).prodMk
          (hclamp_cont.comp continuous_snd)
      have hsφ : ∀ p, φ p ∈ Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1 := fun p =>
        ⟨hsphere (circleMap_mem_sphere 0 hρpos.le p.1), hclamp_mem p.2⟩
      have hraw : Continuous (fun p : ℝ × ℝ => integrand (φ p)) :=
        ContinuousOn.comp_continuous (f := φ)
          (s := Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1) hdrift' hφ hsφ
      let F : ℝ → ℝ → ℂ := fun θ t => integrand (circleMap (0 : ℂ) ρ θ, max 0 (min 1 t))
      have hF : Continuous F.uncurry := hraw
      refine (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 τ).congr
        fun θ => ?_
      refine integral_congr ?_
      intro t ht
      have htτ : t ∈ Icc (0 : ℝ) τ := by rwa [uIcc_of_le hτ.1] at ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hτ.2 htτ
      change integrand (circleMap (0 : ℂ) ρ θ, max 0 (min 1 t)) = g (γ θ) t
      rw [hclamp_eq t ht1, hg_pt]
    have hFTC : ∀ θ, u (γ θ) τ = u (γ θ) 0 + ∫ t in (0 : ℝ)..τ, g (γ θ) t := by
      intro θ
      have hP : γ θ ∈ Metric.ball (0 : ℂ) (2 * ρ) :=
        hsphere (circleMap_mem_sphere 0 hρpos.le θ)
      have hcontu : ContinuousOn (fun t => u (γ θ) t) (Icc (0 : ℝ) 1) :=
        fun t ht => (((hrest (γ θ) hP).2 t ht).2).continuousWithinAt
      have hcontg : ContinuousOn (fun t => g (γ θ) t) (Icc (0 : ℝ) 1) := by
        let ψ : ℝ → ℂ × ℝ := fun t => (γ θ, t)
        have hψ : Continuous ψ := continuous_const.prodMk continuous_id
        have hcomp : ContinuousOn (fun t => integrand (ψ t)) (Icc (0 : ℝ) 1) :=
          ContinuousOn.comp' (f := ψ) (s := Icc (0 : ℝ) 1)
            (t := Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1) hdrift'
            (show ContinuousOn ψ (Icc (0 : ℝ) 1) from hψ.continuousOn)
            fun t ht => ⟨hP, ht⟩
        exact hcomp.congr fun t _ => hg_pt (γ θ) t
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) τ, HasDerivAt (fun t => u (γ θ) t) (g (γ θ) x) x := by
        intro x hx
        have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, le_trans hx.2.le hτ.2⟩
        have hd := ((hrest (γ θ) hP).2 x hx1).2
        exact hd.hasDerivAt (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hτ.2))
      have hintg : IntervalIntegrable (fun t => g (γ θ) t) volume 0 τ :=
        (hcontg.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
      have hkey := integral_eq_sub_of_hasDerivAt_of_le hτ.1
        (hcontu.mono (Icc_subset_Icc le_rfl hτ.2)) hderiv hintg
      calc u (γ θ) τ = u (γ θ) 0 + (u (γ θ) τ - u (γ θ) 0) := by ring
        _ = u (γ θ) 0 + ∫ t in (0 : ℝ)..τ, g (γ θ) t := by rw [hkey]
    have hrect : ContinuousOn (fun p : ℝ × ℝ => ker p.1 * g (γ p.1) p.2)
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ) := by
      let ψ : ℝ × ℝ → ℂ × ℝ := fun p => (γ p.1, p.2)
      have hψ : Continuous ψ :=
        ((continuous_circleMap (0 : ℂ) ρ).comp continuous_fst).prodMk continuous_snd
      have hcomp : ContinuousOn (fun p => integrand (ψ p))
          (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ) :=
        ContinuousOn.comp' (f := ψ) (s := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ)
          (t := Metric.ball (0 : ℂ) (2 * ρ) ×ˢ Icc (0 : ℝ) 1) hdrift'
          (show ContinuousOn ψ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ) from hψ.continuousOn)
          fun p hp => ⟨hsphere (circleMap_mem_sphere 0 hρpos.le p.1), Icc_subset_Icc le_rfl hτ.2 hp.2⟩
      have hg_on : ContinuousOn (fun p : ℝ × ℝ => g (γ p.1) p.2)
          (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ) :=
        hcomp.congr fun p _ => hg_pt (γ p.1) p.2
      exact (show ContinuousOn (fun p : ℝ × ℝ => ker p.1) _ from
        (hker_cont.comp continuous_fst).continuousOn).mul hg_on
    have hsub : uIoc (0 : ℝ) (2 * Real.pi) ×ˢ uIoc 0 τ ⊆
        Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) τ := by
      refine Set.prod_mono ?_ ?_
      · rw [uIoc_of_le Real.two_pi_pos.le]
        exact Ioc_subset_Icc_self
      · rw [uIoc_of_le hτ.1]
        exact Ioc_subset_Icc_self
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ => ker p.1 * g (γ p.1) p.2)
        (uIoc (0 : ℝ) (2 * Real.pi) ×ˢ uIoc 0 τ) := by
      refine hrect.integrableOn_of_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        (measurableSet_uIoc.prod measurableSet_uIoc) hsub ?_
      exact (lt_of_le_of_lt (measure_mono hsub)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    have hcoeff_ker (f : ℂ → ℂ) : cauchyTaylorCoeff ρ f k =
        cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * f (γ θ) := by
      unfold cauchyTaylorCoeff
      rw [circleIntegral]
      simp_rw [smul_eq_mul]
      refine congrArg (fun z => cfac * z) (integral_congr ?_)
      intro θ _
      change deriv γ θ * ((γ θ)⁻¹ ^ (k + 1) * f (γ θ)) = ker θ * f (γ θ)
      dsimp only [ker]
      rw [mul_assoc]
    simp_rw [hcoeff_ker]
    have hpiece0 : IntervalIntegrable (fun θ => ker θ * u (γ θ) 0) volume 0 (2 * Real.pi) :=
      (hker_cont.mul (hu_on_circle 0 (left_mem_Icc.mpr zero_le_one))).intervalIntegrable _ _
    have hpiece1 : IntervalIntegrable
        (fun θ => ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t) volume 0 (2 * Real.pi) :=
      (hker_cont.mul hint_cont).intervalIntegrable _ _
    have hpull : ∀ θ, ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t =
        ∫ t in (0 : ℝ)..τ, ker θ * g (γ θ) t := by
      intro θ
      exact (intervalIntegral.integral_const_mul (ker θ) (fun t => g (γ θ) t)).symm
    have hswap := intervalIntegral_intervalIntegral_swap
      (F := fun θ t => ker θ * g (γ θ) t) hint_prod
    have hfactor : ∀ t, ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * g (γ θ) t =
        pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ) := by
      intro t
      have hrewrite : (fun θ => ker θ * g (γ θ) t) =
          fun θ => pathDeriv t * (ker θ * driftAt t (γ θ)) := by
        ext θ
        simp [g, mul_left_comm]
      rw [hrewrite, intervalIntegral.integral_const_mul]
    calc
      cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) τ
        = cfac * ∫ θ in (0 : ℝ)..2 * Real.pi,
            ker θ * (u (γ θ) 0 + ∫ t in (0 : ℝ)..τ, g (γ θ) t) := by
          refine congrArg (fun z => cfac * z) (integral_congr ?_)
          intro θ _
          change ker θ * u (γ θ) τ =
            ker θ * (u (γ θ) 0 + ∫ t in (0 : ℝ)..τ, g (γ θ) t)
          rw [hFTC θ]
      _ = cfac * ∫ θ in (0 : ℝ)..2 * Real.pi,
            (ker θ * u (γ θ) 0 + ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t) := by
          refine congrArg (fun z => cfac * z) (integral_congr ?_)
          intro θ _
          change ker θ * (u (γ θ) 0 + ∫ t in (0 : ℝ)..τ, g (γ θ) t) =
            ker θ * u (γ θ) 0 + ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t
          ring
      _ = (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t) := by
          rw [integral_add hpiece0 hpiece1, mul_add]
      _ = (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi,
              ∫ t in (0 : ℝ)..τ, ker θ * g (γ θ) t) := by
          refine congrArg (fun z => (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * z)) (integral_congr ?_)
          intro θ _
          change ker θ * ∫ t in (0 : ℝ)..τ, g (γ θ) t = ∫ t in (0 : ℝ)..τ, ker θ * g (γ θ) t
          exact hpull θ
      _ = (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * ∫ t in (0 : ℝ)..τ,
              ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * g (γ θ) t) := by
          rw [hswap]
      _ = (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * ∫ t in (0 : ℝ)..τ,
              pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ)) := by
          refine congrArg (fun z => (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            (cfac * z)) (integral_congr ?_)
          intro t _
          change ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * g (γ θ) t =
            pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ)
          exact hfactor t
      _ = (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) +
            ∫ t in (0 : ℝ)..τ,
              pathDeriv t * (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ)) := by
          have hconst :
              cfac * ∫ t in (0 : ℝ)..τ,
                  pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ) =
                ∫ t in (0 : ℝ)..τ,
                  cfac * (pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ)) :=
            (intervalIntegral.integral_const_mul cfac
              (fun t => pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ))).symm
          rw [hconst]
          refine congrArg (fun z => (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * u (γ θ) 0) + z)
            (integral_congr ?_)
          intro t _
          change cfac * (pathDeriv t * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ)) =
            pathDeriv t * (cfac * ∫ θ in (0 : ℝ)..2 * Real.pi, ker θ * driftAt t (γ θ))
          ring
  · intro n
    have hu1 : ContinuousOn (fun P => u P 1) (Metric.sphere (0 : ℂ) ρ) :=
      ((hana 1 (right_mem_Icc.mpr zero_le_one)).continuousOn).mono hsphere
    have hout' : ContinuousOn (fun P => outerTransformB T K upper ‖q‖ (16 * R) q Q
        (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y P (u P 1))
        (Metric.sphere (0 : ℂ) ρ) := hout.mono hsphere
    have hendpoint : dummyEndpointValue T K upper R q Q y u =
        fun w => u w 1 + outerTransformB T K upper ‖q‖ (16 * R) q Q
          (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)) y w (u w 1) := by
      ext w
      exact dummyEndpointValue_eq T K upper R q Q y u w
    rw [hendpoint]
    exact cauchyTaylorCoeff_add hρpos hu1 hout' n

end Hilbert16.AdditiveB
