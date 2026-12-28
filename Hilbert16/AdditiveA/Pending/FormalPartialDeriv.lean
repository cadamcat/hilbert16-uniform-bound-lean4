import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Derivative of a formal truncation along the lateral variable -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem complexExp_hasDerivAt (z : ℂ) :
    HasDerivAt Complex.exp (Complex.exp z) z := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero' (g := fun w : ℂ => ‖Complex.exp z‖ * ‖w - z‖) ?_ ?_ ?_
  · filter_upwards [] with w
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · have hsmall : ∀ᶠ w : ℂ in 𝓝 z, ‖w - z‖ ≤ 1 := by
      filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1)] with w hw
      exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
    filter_upwards [hsmall] with w hw
    let d := w - z
    have heq : Complex.exp w - Complex.exp z - d * Complex.exp z =
        Complex.exp z * (Complex.exp d - 1 - d) := by
      rw [show w = z + d by dsimp [d]; ring, Complex.exp_add]
      ring
    have hrem : ‖Complex.exp w - Complex.exp z - d * Complex.exp z‖ ≤
        ‖Complex.exp z‖ * ‖d‖ ^ 2 := by
      calc
        _ = ‖Complex.exp z * (Complex.exp d - 1 - d)‖ := by rw [heq]
        _ = ‖Complex.exp z‖ * ‖Complex.exp d - 1 - d‖ := norm_mul _ _
        _ ≤ ‖Complex.exp z‖ * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hw)
            (norm_nonneg _)
    by_cases hdz : d = 0
    · simp [d, hdz]
    · have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hdz
      calc
        ‖w - z‖⁻¹ * ‖Complex.exp w - Complex.exp z - (w - z) * Complex.exp z‖
            ≤ ‖d‖⁻¹ * (‖Complex.exp z‖ * ‖d‖ ^ 2) := by
                rw [show w - z = d by rfl]
                exact mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖Complex.exp z‖ * ‖w - z‖ := by
              rw [show w - z = d by rfl]
              field_simp [ne_of_gt hdpos]
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => ‖Complex.exp z‖)
      (𝓝 z) (𝓝 ‖Complex.exp z‖)).mul (tendsto_norm_sub_self z)

private theorem hasDerivAt_mul {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f x * g' + g x * f') x := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hbil : HasFDerivAt (fun y => B (f y) (g y))
      (B.precompR ℂ (f x) (ContinuousLinearMap.toSpanSingleton ℂ g') +
        B.precompL ℂ (ContinuousLinearMap.toSpanSingleton ℂ f') (g x)) x :=
    ContinuousLinearMap.hasFDerivAt_of_bilinear B hf.hasFDerivAt hg.hasFDerivAt
  have hderiv := hbil.hasDerivAt
  have hfun : (fun y => B (f y) (g y)) = (fun y => f y * g y) := by
    funext y
    simp [B, ContinuousLinearMap.mul_apply']
  rw [hfun] at hderiv
  have hval :
      (B.precompR ℂ (f x) (ContinuousLinearMap.toSpanSingleton ℂ g') +
        B.precompL ℂ (ContinuousLinearMap.toSpanSingleton ℂ f') (g x)) 1 =
          f x * g' + g x * f' := by
    simp [B, ContinuousLinearMap.mul_apply', ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply]
    ring
  exact hderiv.congr_deriv hval

private theorem hasDerivAt_comp {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f (g y)) (f' * g') x := by
  have hcomp := HasFDerivAt.comp x hf.hasFDerivAt hg.hasFDerivAt
  have hderiv := hcomp.hasDerivAt
  have hval : (ContinuousLinearMap.toSpanSingleton ℂ f' ∘L
      ContinuousLinearMap.toSpanSingleton ℂ g') 1 = f' * g' := by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  exact hderiv.congr_deriv hval

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  have hsum := HasFDerivAtFilter.sum (u := s) fun i hi => (hf i hi).hasFDerivAt
  have hderiv := HasFDerivAt.hasDerivAt hsum
  have hval : (∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (f' i))) 1 =
      ∑ i ∈ s, f' i := by simp
  have hfun : (∑ i ∈ s, f i) = (fun y => ∑ i ∈ s, f i y) := by
    funext y
    simp
  rw [hfun] at hderiv
  exact hderiv.congr_deriv hval

/- Proof sketch. Write `ℓ = G.logarithm upper q R`, `X ξ = lateralFormalArguments G S upper q R
(z, ξ, a)`. On the domain `ℓ` has derivative `ξ⁻¹` (`G.derivative`) and `exp (ℓ ξ) = ξ`
(`G.exponential`), so `exp (-ℓ ξ) = ξ⁻¹`. Each profile slot of `X` is
`a i * exp (r_i ℓ ξ)` (positive weight) or `a i * exp (r_i (ℓ ξ - ℓ z))`, with derivative
`r_i X_i ξ⁻¹`; the ordinary slots are constant. So `HasFDerivAt`-chain rule for the analytic
`f j` at `X ζ` (`AnalyticAt.differentiableAt.hasFDerivAt` + `HasDerivAt` of the curve `ξ ↦ X ξ` in
`ComplexSpace`, componentwise `hasDerivAt_pi`) gives the derivative
`ζ⁻¹ * ∑_i r_i X_i ∂_i f j = exp (-ℓ ζ) * formalEuler S (f j) (X ζ)` (the derivative of the curve
is `ζ⁻¹ ∑_i r_i X_i e_i`, `fderiv` linear). With `d/dξ exp (-ℓ ξ) ^ j = -j exp (-ℓ ξ) ^ (j + 1)`,
the product rule and `HasDerivAt.sum` give the claim. -/
/-- The formal argument vector moves by the weighted profile Euler vector. -/
private theorem lateralFormalArguments_hasDerivAt (G : AdditiveLateralGeometry)
    (S : AdditiveASpec) {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {z ζ : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hζ : ζ ∈ G.domain upper q R) :
    HasDerivAt (fun ξ => lateralFormalArguments G S upper q R (z, ξ, a))
      ((ζ⁻¹ : ℂ) • ∑ i : Fin (S.slow.count + 1),
        ((additiveSlowWeight S.slow i : ℂ) *
          lateralFormalArguments G S upper q R (z, ζ, a) (Fin.castAdd S.ordinaryDimension i)) •
            Pi.single (Fin.castAdd S.ordinaryDimension i) 1) ζ := by
  let m := S.slow.count + 1
  let n := S.ordinaryDimension
  let x : FormalPoint S := lateralFormalArguments G S upper q R (z, ζ, a)
  let v : FormalPoint S := (ζ⁻¹ : ℂ) • ∑ i : Fin m,
    ((additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i)) •
      Pi.single (Fin.castAdd n i) 1
  have hdomain : ζ ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt
      G.vertexRadius q R upper := by
    simpa only [AdditiveLateralGeometry.domain] using hζ
  have hlog := G.derivative upper q R ζ hq hR hdomain
  have hxexp (i : Fin m) :
      HasDerivAt (fun ξ => lateralSlowProfiles G S.slow upper q R (z, ξ, a) i)
        ((additiveSlowWeight S.slow i : ℂ) *
          x (Fin.castAdd n i) * ζ⁻¹) ζ := by
    let r : ℂ := (additiveSlowWeight S.slow i : ℂ)
    let b : ℂ → ℂ := fun ξ => r *
      (if 0 < additiveSlowWeight S.slow i then G.logarithm upper q R ξ
        else G.logarithm upper q R ξ - G.logarithm upper q R z)
    have hb : HasDerivAt b (r * ζ⁻¹) ζ := by
      by_cases hi : 0 < additiveSlowWeight S.slow i
      · simpa [b, r, hi] using hasDerivAt_mul
          (hasDerivAt_const ζ r) hlog
      · have hbranch : HasDerivAt
            (fun ξ => G.logarithm upper q R ξ - G.logarithm upper q R z) ζ⁻¹ ζ := by
          have hbranchF := hlog.hasFDerivAt.sub
            (hasDerivAt_const ζ (G.logarithm upper q R z)).hasFDerivAt
          have hbranch' := hbranchF.hasDerivAt
          have hfun : (G.logarithm upper q R - fun _ => G.logarithm upper q R z) =
              (fun ξ => G.logarithm upper q R ξ - G.logarithm upper q R z) := by
            funext ξ
            rfl
          rw [hfun] at hbranch'
          have hval : ((ContinuousLinearMap.toSpanSingleton ℂ (ζ⁻¹ : ℂ) -
              ContinuousLinearMap.toSpanSingleton ℂ (0 : ℂ)) : ℂ →L[ℂ] ℂ) 1 = ζ⁻¹ := by simp
          exact hbranch'.congr_deriv hval
        simpa [b, r, hi] using hasDerivAt_mul
          (hasDerivAt_const ζ r) hbranch
    have hexp : HasDerivAt (fun ξ => Complex.exp (b ξ))
        (Complex.exp (b ζ) * (r * ζ⁻¹)) ζ :=
      hasDerivAt_comp (f := Complex.exp) (g := b) (x := ζ)
        (complexExp_hasDerivAt (b ζ)) hb
    have hmul := hasDerivAt_mul
      (hasDerivAt_const ζ (a (Fin.castAdd n i))) hexp
    have hval : x (Fin.castAdd n i) =
        lateralSlowProfiles G S.slow upper q R (z, ζ, a) i := by
      dsimp [x, lateralFormalArguments]
      exact Fin.append_left _ _ _
    have hderiv : a (Fin.castAdd n i) *
          (Complex.exp (b ζ) * (r * ζ⁻¹)) + Complex.exp (b ζ) * 0 =
        (additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i) * ζ⁻¹ := by
      rw [hval]
      dsimp [b, r, lateralSlowProfiles]
      ring
    have hfun : (fun ξ => lateralSlowProfiles G S.slow upper q R (z, ξ, a) i) =
        (fun ξ => a (Fin.castAdd n i) * Complex.exp (b ξ)) := by
      funext ξ
      rfl
    rw [hfun]
    exact hmul.congr_deriv hderiv
  have hvprof (i : Fin m) :
      v (Fin.castAdd n i) =
        ((additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i)) * ζ⁻¹ := by
    calc
      v (Fin.castAdd n i) = ζ⁻¹ *
          ((additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i)) := by
        simp [v, x, Finset.sum_apply, Pi.single_apply]
      _ = ((additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i)) * ζ⁻¹ := by ring
  have hvord (i : Fin n) : v (Fin.natAdd m i) = 0 := by
    simp only [v, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro j hj
    have hne : Fin.castAdd n j ≠ Fin.natAdd m i := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [hne]
  have hrepr :
      (fun ξ => lateralFormalArguments G S upper q R (z, ξ, a)) =
        (fun ξ => Fin.append (lateralSlowProfiles G S.slow upper q R (z, ξ, a))
          (fun i => a (Fin.natAdd m i))) := by
    rfl
  rw [hrepr]
  apply hasDerivAt_pi.mpr
  intro i
  refine Fin.addCases (m := m) (n := n) (fun j => ?_) (fun j => ?_) i
  · have hcoord : (fun ξ => Fin.append (lateralSlowProfiles G S.slow upper q R (z, ξ, a))
        (fun i => a (Fin.natAdd m i)) (Fin.castAdd n j)) =
      (fun ξ => lateralSlowProfiles G S.slow upper q R (z, ξ, a) j) := by
      funext ξ
      exact Fin.append_left _ _ _
    rw [hcoord]
    change HasDerivAt (fun ξ => lateralSlowProfiles G S.slow upper q R (z, ξ, a) j)
      (v (Fin.castAdd n j)) ζ
    have hv := hvprof j
    simpa only [Fin.append_left, hv] using hxexp j
  · have hcoord : (fun ξ => Fin.append (lateralSlowProfiles G S.slow upper q R (z, ξ, a))
        (fun i => a (Fin.natAdd m i)) (Fin.natAdd m j)) =
      (fun _ : ℂ => a (Fin.natAdd m j)) := by
      funext ξ
      exact Fin.append_right _ _ _
    rw [hcoord]
    change HasDerivAt (fun _ : ℂ => a (Fin.natAdd m j)) (v (Fin.natAdd m j)) ζ
    have hv := hvord j
    simpa only [Fin.append_right, hv] using hasDerivAt_const ζ (a (Fin.natAdd m j))

/-- Compose an analytic coefficient with the moving formal argument vector. -/
private theorem formalCoefficient_hasDerivAt (G : AdditiveLateralGeometry)
    (S : AdditiveASpec) {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {f : FormalPoint S → ℂ} {U : Set (FormalPoint S)}
    (hf : AnalyticOnNhd ℂ f U) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hζ : ζ ∈ G.domain upper q R)
    (hX : lateralFormalArguments G S upper q R (z, ζ, a) ∈ U) :
    HasDerivAt (fun ξ => f (lateralFormalArguments G S upper q R (z, ξ, a)))
      (ζ⁻¹ * formalEuler S f (lateralFormalArguments G S upper q R (z, ζ, a))) ζ := by
  let m := S.slow.count + 1
  let n := S.ordinaryDimension
  let x : FormalPoint S := lateralFormalArguments G S upper q R (z, ζ, a)
  let v : FormalPoint S := (ζ⁻¹ : ℂ) • ∑ i : Fin m,
    ((additiveSlowWeight S.slow i : ℂ) * x (Fin.castAdd n i)) •
      Pi.single (Fin.castAdd n i) 1
  have hvec := lateralFormalArguments_hasDerivAt G S hq hR
    (z := z) (ζ := ζ) (a := a) hζ
  have hvec' : HasDerivAt (fun ξ => lateralFormalArguments G S upper q R (z, ξ, a)) v ζ := hvec
  have han : AnalyticAt ℂ f x := hf x hX
  have hchainF := HasFDerivAt.comp ζ han.differentiableAt.hasFDerivAt hvec'.hasFDerivAt
  have hchain := hchainF.hasDerivAt
  have hlin : (fderiv ℂ f x) v =
      ζ⁻¹ * formalEuler S f x := by
    simp [v, x, n, formalEuler, Finset.mul_sum]
    rfl
  have hchain' := hchain.congr_deriv (by simpa [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using hlin)
  simpa [x, Function.comp_def] using hchain'

/-- The inverse logarithmic factor has the expected power derivative. -/
private theorem lateralLogFactor_pow_hasDerivAt (G : AdditiveLateralGeometry)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {ζ : ℂ} (hζ : ζ ∈ G.domain upper q R) (j : ℕ) :
    HasDerivAt (fun ξ => Complex.exp (-G.logarithm upper q R ξ) ^ j)
      (-(j : ℂ) * Complex.exp (-G.logarithm upper q R ζ) ^ (j + 1)) ζ := by
  have hdomain : ζ ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt
      G.vertexRadius q R upper := by
    simpa only [AdditiveLateralGeometry.domain] using hζ
  have hlog := G.derivative upper q R ζ hq hR hdomain
  have hexp := G.exponential upper q R ζ hq hR hdomain
  have hinv : Complex.exp (-G.logarithm upper q R ζ) = ζ⁻¹ := by
    calc
      Complex.exp (-G.logarithm upper q R ζ) =
          (Complex.exp (G.logarithm upper q R ζ))⁻¹ := by rw [Complex.exp_neg]
      _ = ζ⁻¹ := by rw [hexp]
  let E : ℂ → ℂ := fun ξ => Complex.exp (-G.logarithm upper q R ξ)
  have hE : HasDerivAt E (-(E ζ * E ζ)) ζ := by
    have hnegF := hlog.hasFDerivAt.neg
    have hneg : HasDerivAt (fun ξ => -G.logarithm upper q R ξ) (-ζ⁻¹) ζ := by
      have hneg' := hnegF.hasDerivAt
      have hfun : -G.logarithm upper q R = (fun ξ => -G.logarithm upper q R ξ) := by
        funext ξ
        rfl
      rw [hfun] at hneg'
      have hval : ((-ContinuousLinearMap.toSpanSingleton ℂ (ζ⁻¹ : ℂ)) :
          ℂ →L[ℂ] ℂ) 1 = -ζ⁻¹ := by simp
      exact hneg'.congr_deriv hval
    have h := hasDerivAt_comp (f := Complex.exp)
      (g := fun ξ => -G.logarithm upper q R ξ) (x := ζ)
      (complexExp_hasDerivAt (-G.logarithm upper q R ζ)) hneg
    simpa [E, hinv] using h
  have hpow : ∀ j : ℕ, HasDerivAt (fun ξ => E ξ ^ j)
      (-(j : ℂ) * E ζ ^ (j + 1)) ζ := by
    intro j
    induction j with
    | zero =>
        simpa [E] using (hasDerivAt_const ζ (1 : ℂ))
    | succ j ih =>
        have hmul := hasDerivAt_mul ih hE
        have hfun : (fun ξ => E ξ ^ (j + 1)) =
            (fun ξ => E ξ ^ j * E ξ) := by
          funext ξ
          rw [pow_succ]
        rw [hfun]
        have hpow1 : E ζ ^ (j + 1) = E ζ ^ j * E ζ := by rw [pow_succ]
        have hpow2 : E ζ ^ (j.succ + 1) = E ζ ^ j * E ζ * E ζ := by
          calc
            E ζ ^ (j.succ + 1) = E ζ ^ j.succ * E ζ := by rw [pow_succ]
            _ = E ζ ^ (j + 1) * E ζ := rfl
            _ = E ζ ^ j * E ζ * E ζ := by rw [hpow1]
        have hderiv : E ζ ^ j * (-(E ζ * E ζ)) +
            E ζ * (-(j : ℂ) * E ζ ^ (j + 1)) =
            -(j.succ : ℂ) * E ζ ^ (j.succ + 1) := by
          rw [hpow1, hpow2]
          simp only [Nat.cast_succ]
          ring
        exact hmul.congr_deriv hderiv
  simpa [E] using hpow j

/-- Along the lateral variable, a formal truncation with analytic coefficients
has derivative `∑_j h ^ (j+1) (D - j) f_j` at `h = exp (-log w) = 1 / w`, where
`D` is the weighted Euler operator of the profiles. -/
theorem formal_partial_hasDerivAt (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {f : ℕ → FormalPoint S → ℂ} {U : Set (FormalPoint S)} (hU : IsOpen U)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) U) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hζ : ζ ∈ G.domain upper q R) (hX : lateralFormalArguments G S upper q R (z, ζ, a) ∈ U)
    (J : ℕ) :
    HasDerivAt (fun ξ => ∑ j ∈ Finset.range J, Complex.exp (-G.logarithm upper q R ξ) ^ j *
        f j (lateralFormalArguments G S upper q R (z, ξ, a)))
      (∑ j ∈ Finset.range J, Complex.exp (-G.logarithm upper q R ζ) ^ (j + 1) *
        (formalEuler S (f j) (lateralFormalArguments G S upper q R (z, ζ, a)) -
          (j : ℂ) * f j (lateralFormalArguments G S upper q R (z, ζ, a)))) ζ := by
  have _hU := hU
  let X : ℂ → FormalPoint S := fun ξ => lateralFormalArguments G S upper q R (z, ξ, a)
  let E : ℂ → ℂ := fun ξ => Complex.exp (-G.logarithm upper q R ξ)
  have hE : Complex.exp (-G.logarithm upper q R ζ) = ζ⁻¹ := by
    have hdomain : ζ ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt
        G.vertexRadius q R upper := by
      simpa only [AdditiveLateralGeometry.domain] using hζ
    rw [Complex.exp_neg, G.exponential upper q R ζ hq hR hdomain]
  have hterm (j : ℕ) :
      HasDerivAt (fun ξ => E ξ ^ j * f j (X ξ))
        (E ζ ^ (j + 1) * (formalEuler S (f j) (X ζ) -
          (j : ℂ) * f j (X ζ))) ζ := by
    have hfactor := lateralLogFactor_pow_hasDerivAt G hq hR hζ j
    have hcoef := formalCoefficient_hasDerivAt G S hq hR (hf j) hζ hX
    have hmul := hasDerivAt_mul hfactor hcoef
    have hderiv :
        E ζ ^ j * (ζ⁻¹ * formalEuler S (f j) (X ζ)) +
          f j (X ζ) * (-(j : ℂ) * E ζ ^ (j + 1)) =
        E ζ ^ (j + 1) * (formalEuler S (f j) (X ζ) -
          (j : ℂ) * f j (X ζ)) := by
      rw [← hE]
      calc
        _ = (E ζ ^ j * E ζ) * formalEuler S (f j) (X ζ) +
              f j (X ζ) * (-(j : ℂ) * E ζ ^ (j + 1)) := by ring
        _ = E ζ ^ (j + 1) * formalEuler S (f j) (X ζ) +
              f j (X ζ) * (-(j : ℂ) * E ζ ^ (j + 1)) := by
          rw [← pow_succ (E ζ) j]
        _ = E ζ ^ (j + 1) *
              (formalEuler S (f j) (X ζ) - (j : ℂ) * f j (X ζ)) := by ring
    simpa [E, X] using hmul.congr_deriv hderiv
  have hsum := hasDerivAt_finset_sum (Finset.range J)
    (fun j ξ => E ξ ^ j * f j (X ξ))
    (fun j => E ζ ^ (j + 1) *
      (formalEuler S (f j) (X ζ) - (j : ℂ) * f j (X ζ))) ζ
    (fun j hj => hterm j)
  simpa [E, X] using hsum

end Hilbert16.AdditiveA
