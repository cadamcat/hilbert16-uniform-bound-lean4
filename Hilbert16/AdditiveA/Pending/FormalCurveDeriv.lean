import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Derivative of a formal truncation along a lateral curve of fiber coordinates -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Asymptotics
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem comp_hasDerivAt_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : E → ℂ} {g' : E →L[ℂ] ℂ} {f : ℂ → E}
    {f' : E} {x : ℂ} (hg : HasFDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (g ∘ f) (g' f') x := by
  have hfF : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ f') x := hf.hasFDerivAt
  have hfPair : HasFDerivAtFilter f (ContinuousLinearMap.toSpanSingleton ℂ f')
      (𝓝 x ×ˢ pure x) := hfF.hasFDerivAtFilter le_rfl
  have hgPair : HasFDerivAtFilter g g' (𝓝 (f x) ×ˢ pure (f x)) :=
    hg.hasFDerivAtFilter le_rfl
  have hmap : Tendsto (Prod.map f f) (𝓝 x ×ˢ pure x) (𝓝 (f x) ×ˢ pure (f x)) :=
    hfF.continuousAt.tendsto.prodMap (tendsto_pure_pure ..)
  have hcomp : HasFDerivAtFilter (g ∘ f)
      (g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f'))
      (𝓝 x ×ˢ pure x) := by
    refine .of_isLittleOTVS <| calc
      (fun p ↦ (g ∘ f) p.1 - (g ∘ f) p.2 -
          (g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f')) (p.1 - p.2))
        = fun p ↦ (g (f p.1) - g (f p.2) - g' (f p.1 - f p.2)) +
            g' (f p.1 - f p.2 - ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)) := by
          ext p
          simp
      _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := .add ?_ ?_
    case _ =>
      calc
        (fun p ↦ g (f p.1) - g (f p.2) - g' (f p.1 - f p.2))
            =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ f p.1 - f p.2) :=
          hgPair.isLittleOTVS.comp_tendsto hmap
        _ =O[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := hfPair.isBigOTVS_sub
    case _ =>
      calc
        (fun p ↦ g' (f p.1 - f p.2 -
          ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)))
            =O[ℂ; 𝓝 x ×ˢ pure x]
              (fun p ↦ f p.1 - f p.2 -
                ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)) :=
          g'.isBigOTVS_comp
        _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := hfPair.isLittleOTVS
  change HasFDerivAtFilter (g ∘ f)
    (ContinuousLinearMap.toSpanSingleton ℂ (g' f')) (𝓝 x ×ˢ pure x)
  have heq : ContinuousLinearMap.toSpanSingleton ℂ (g' f') =
      g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f') := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [heq]
  exact hcomp

private theorem complex_exp_hasDerivAt (x : ℂ) :
    HasDerivAt Complex.exp (Complex.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hn : (1 : ℕ) < 2 := by norm_num
  refine (IsBigO.of_bound ‖Complex.exp x‖ ?_).trans_isLittleO (isLittleO_pow_id hn)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one]
  simp only [Metric.mem_ball, dist_zero_right, norm_pow]
  intro z hz
  exact Complex.exp_bound_sq x z hz.le

private theorem hasDerivAt_cexp_local {f : ℂ → ℂ} {f' x : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => Complex.exp (f y)) (Complex.exp (f x) * f') x := by
  have h := comp_hasDerivAt_aux (g := Complex.exp) (f := f) (x := x)
    (complex_exp_hasDerivAt (f x)).hasFDerivAt hf
  simpa [Function.comp_def, mul_comm] using h

private theorem hasDerivAt_const_mul_local {f : ℂ → ℂ} {f' x a : ℂ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => a * f y) (a * f') x := by
  let L : ℂ →L[ℂ] ℂ := (1 : ℂ →L[ℂ] ℂ).smulRight a
  have hL : HasFDerivAt (fun y : ℂ => a * y) L (f x) := by
    convert (ContinuousLinearMap.hasFDerivAt (f := L) (x := f x)) using 1
    ext y
    simp [L, ContinuousLinearMap.smulRight_apply, mul_comm]
  have h := comp_hasDerivAt_aux (g := fun y => a * y) (f := f) (x := x) hL hf
  simpa [Function.comp_def, L, ContinuousLinearMap.smulRight_apply, mul_comm] using h

private theorem hasDerivAt_sub_const_local {f : ℂ → ℂ} {f' x c : ℂ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun y => f y - c) f' x := by
  have htrans : HasFDerivAt (fun y : ℂ => y - c)
      (ContinuousLinearMap.id ℂ ℂ) (f x) :=
    HasFDerivAt.sub_const c (hasFDerivAt_id (f x))
  exact comp_hasDerivAt_aux (g := fun y => y - c) (f := f) (x := x) htrans hf

private theorem hasDerivAt_add_local {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  have h : HasFDerivAt (fun y => f y + g y)
      (ContinuousLinearMap.toSpanSingleton ℂ f' + ContinuousLinearMap.toSpanSingleton ℂ g') x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  have heq : ContinuousLinearMap.toSpanSingleton ℂ (f' + g') =
      ContinuousLinearMap.toSpanSingleton ℂ f' + ContinuousLinearMap.toSpanSingleton ℂ g' := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [← heq] at h
  simpa [ContinuousLinearMap.toSpanSingleton_apply] using h.hasDerivAt

private theorem hasDerivAt_mul_local {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (f x * g' + f' * g x) x := by
  let B : ℂ × ℂ → ℂ := fun p => p.1 * p.2
  let bnd : IsBoundedBilinearMap ℂ B :=
    isBoundedBilinearMap_mul (𝕜 := ℂ) (A := ℂ)
  let D := bnd.deriv (f x, g x)
  have hB : HasFDerivAt B D (f x, g x) := bnd.hasFDerivAt (f x, g x)
  have hpair : HasDerivAt (fun y => (f y, g y)) (f', g') x := hf.prodMk hg
  have hcomp := hB.comp x hpair.hasFDerivAt
  have hres := hcomp.hasDerivAt
  convert hres using 1
  · rfl
  · simp [B, D, IsBoundedBilinearMap.deriv_apply]

private theorem hasDerivAt_sum_local {ι : Type*} (s : Finset ι)
    (A : ι → ℂ → ℂ) (A' : ι → ℂ) {x : ℂ}
    (hA : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const x (0 : ℂ))
  | @insert i s hi ih =>
      have hs : ∀ j ∈ s, HasDerivAt (A j) (A' j) x := fun j hj =>
        hA j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using
        hasDerivAt_add_local (hA i (Finset.mem_insert_self i s)) (ih hs)

private def lateralFormalArgumentVelocity (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (z ζ : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) : FormalPoint S :=
  Fin.append
    (fun i : Fin (S.slow.count + 1) =>
      (additiveSlowWeight S.slow i : ℂ) *
        lateralFormalArguments G S upper q R (z, ζ, a) (Fin.castAdd S.ordinaryDimension i))
    (fun _ : Fin S.ordinaryDimension => 0)

private lemma lateralFormalArguments_hasDerivAt (G : AdditiveLateralGeometry)
    (S : AdditiveASpec) {upper : Bool} {q R : ℝ} (hq : G.threshold < q)
    (hR : 4 * q < R) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hζ : ζ ∈ G.domain upper q R) :
    HasDerivAt (fun ξ => lateralFormalArguments G S upper q R (z, ξ, a))
      (ζ⁻¹ • lateralFormalArgumentVelocity G S upper q R z ζ a) ζ := by
  classical
  refine (hasDerivAt_pi).2 ?_
  intro k
  induction k using Fin.addCases with
  | left i =>
      let r := additiveSlowWeight S.slow i
      let arg : ℂ → ℂ := fun ξ => (r : ℂ) *
        (if 0 < r then G.logarithm upper q R ξ
          else G.logarithm upper q R ξ - G.logarithm upper q R z)
      have hlog : HasDerivAt (G.logarithm upper q R) ζ⁻¹ ζ :=
        G.derivative upper q R ζ hq hR hζ
      have harg : HasDerivAt arg ((r : ℂ) * ζ⁻¹) ζ := by
        by_cases hr : 0 < r
        · simpa [arg, hr] using hasDerivAt_const_mul_local (a := (r : ℂ)) hlog
        · simpa [arg, hr] using hasDerivAt_const_mul_local (a := (r : ℂ))
            (hasDerivAt_sub_const_local (c := G.logarithm upper q R z) hlog)
      have hexp := hasDerivAt_cexp_local harg
      have hcoord : HasDerivAt
          (fun ξ => a (Fin.castAdd S.ordinaryDimension i) * Complex.exp (arg ξ))
          (ζ⁻¹ * ((r : ℂ) *
            (a (Fin.castAdd S.ordinaryDimension i) * Complex.exp (arg ζ)))) ζ := by
        convert hasDerivAt_mul_local
          (hasDerivAt_const ζ (a (Fin.castAdd S.ordinaryDimension i))) hexp using 1
        ring
      simpa [lateralFormalArguments, lateralSlowProfiles, lateralFormalArgumentVelocity,
        arg, r, Fin.append_left, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using hcoord
  | right i =>
      simpa [lateralFormalArguments, lateralFormalArgumentVelocity, Fin.append_right,
        smul_eq_mul] using
        (hasDerivAt_const ζ (a (Fin.natAdd (S.slow.count + 1) i)))

/- Proof sketch. As `formal_partial_hasDerivAt`, now with the second argument `c ξ`: the map
`ξ ↦ (X ξ, c ξ)` has derivative `(ξ⁻¹ ∑_i r_i X_i e_i, c')` at `ζ` (profile slots
`a_i exp (r_i ℓ ξ)` or `a_i exp (r_i (ℓ ξ - ℓ z))`, `ℓ' = ξ⁻¹`, `exp (-ℓ ζ) = ζ⁻¹` from
`G.derivative`, `G.exponential`); `F j` is jointly analytic at `(X ζ, c ζ)`, so its `fderiv`
splits into the partial `fderiv` in `Y` (giving `exp (-ℓ ζ) formalEuler S (F j · (c ζ)) (X ζ)`)
and the partial derivative in `u` (giving `deriv (F j (X ζ)) (c ζ) * c'`); then the product
rule with `exp (-ℓ ξ) ^ j` (derivative `-j exp (-ℓ ζ) ^ (j+1)`) and `HasDerivAt.sum`; the
`u`-derivatives sum to the derivative of the finite sum (`deriv_sum`, each term differentiable). -/
/-- Along the lateral variable and a differentiable curve of fiber coordinates,
a formal truncation with jointly analytic coefficients has derivative
`∑_j h ^ (j+1) (D - j) F_j + ∂_u (∑_j h ^ j F_j) · c'` at `h = exp (-log w)`. -/
theorem formal_partial_curve_hasDerivAt (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R)
    {F : ℕ → FormalPoint S → ℂ → ℂ} {U : Set (FormalPoint S × ℂ)} (hU : IsOpen U)
    (hF : ∀ j, AnalyticOnNhd ℂ (fun p : FormalPoint S × ℂ => F j p.1 p.2) U) {z ζ c' : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {c : ℂ → ℂ}
    (hζ : ζ ∈ G.domain upper q R) (hc : HasDerivAt c c' ζ)
    (hX : (lateralFormalArguments G S upper q R (z, ζ, a), c ζ) ∈ U) (J : ℕ) :
    HasDerivAt (fun ξ => ∑ j ∈ Finset.range J, Complex.exp (-G.logarithm upper q R ξ) ^ j *
        F j (lateralFormalArguments G S upper q R (z, ξ, a)) (c ξ))
      ((∑ j ∈ Finset.range J, Complex.exp (-G.logarithm upper q R ζ) ^ (j + 1) *
        (formalEuler S (fun Y => F j Y (c ζ)) (lateralFormalArguments G S upper q R (z, ζ, a)) -
          (j : ℂ) * F j (lateralFormalArguments G S upper q R (z, ζ, a)) (c ζ))) +
        deriv (fun u => ∑ j ∈ Finset.range J, Complex.exp (-G.logarithm upper q R ζ) ^ j *
          F j (lateralFormalArguments G S upper q R (z, ζ, a)) u) (c ζ) * c') ζ := by
  classical
  let X : ℂ → FormalPoint S := fun ξ =>
    lateralFormalArguments G S upper q R (z, ξ, a)
  let Xζ : FormalPoint S := X ζ
  let v : FormalPoint S := lateralFormalArgumentVelocity G S upper q R z ζ a
  let hfun : ℂ → ℂ := fun ξ => Complex.exp (-G.logarithm upper q R ξ)
  have hXpath : HasDerivAt X (ζ⁻¹ • v) ζ := by
    simpa [X, v] using lateralFormalArguments_hasDerivAt G S hq hR hζ
  have hexpLog : hfun ζ = ζ⁻¹ := by
    dsimp [hfun]
    calc
      Complex.exp (-G.logarithm upper q R ζ) =
          (Complex.exp (G.logarithm upper q R ζ))⁻¹ := by rw [Complex.exp_neg]
      _ = ζ⁻¹ := by rw [G.exponential upper q R ζ hq hR hζ]
  have hexpLog' : Complex.exp (-G.logarithm upper q R ζ) = ζ⁻¹ := by
    simpa [hfun] using hexpLog
  have hlog := G.derivative upper q R ζ hq hR hζ
  have hbase : HasDerivAt hfun (-(ζ⁻¹)^2) ζ := by
    have hneg : HasDerivAt (fun ξ => -G.logarithm upper q R ξ) (-(ζ⁻¹)) ζ := by
      simpa using hasDerivAt_const_mul_local (a := (-1 : ℂ)) hlog
    have h := hasDerivAt_cexp_local hneg
    convert h using 1
    rw [hexpLog']
    ring
  have hweight (j : ℕ) : HasDerivAt (fun ξ => hfun ξ ^ j)
      (-(j : ℂ) * (ζ⁻¹) ^ (j + 1)) ζ := by
    induction j with
    | zero =>
        simpa using (hasDerivAt_const ζ (1 : ℂ))
    | succ n ih =>
        have hmul := hasDerivAt_mul_local ih hbase
        have hpow₁ : (ζ⁻¹) ^ n * (ζ⁻¹) ^ 2 = (ζ⁻¹) ^ (n + 2) := by
          rw [← pow_add]
        have hpow₂ : (ζ⁻¹) ^ (n + 1) * ζ⁻¹ = (ζ⁻¹) ^ (n + 2) := by
          rw [← pow_succ]
        rw [hexpLog] at hmul
        have hterm₂ :
            (-((n : ℕ) : ℂ) * (ζ⁻¹) ^ (n + 1)) * ζ⁻¹ =
              -((n : ℕ) : ℂ) * ((ζ⁻¹) ^ n * (ζ⁻¹) ^ 2) := by
          calc
            _ = -((n : ℕ) : ℂ) * ((ζ⁻¹) ^ (n + 1) * ζ⁻¹) := by ring
            _ = -((n : ℕ) : ℂ) * (ζ⁻¹) ^ (n + 2) := by rw [hpow₂]
            _ = -((n : ℕ) : ℂ) * ((ζ⁻¹) ^ n * (ζ⁻¹) ^ 2) := by rw [← hpow₁]
        have hval : -((n + 1 : ℕ) : ℂ) * (ζ⁻¹) ^ (n + 2) =
            (ζ⁻¹) ^ n * (-(ζ⁻¹) ^ 2) +
              (-((n : ℕ) : ℂ) * (ζ⁻¹) ^ (n + 1)) * ζ⁻¹ := by
          rw [← hpow₁, hterm₂]
          push_cast
          ring
        convert hmul using 1
        all_goals first
          | (funext ξ; rw [pow_succ])
          | simpa [show (n + 1) + 1 = n + 2 by omega] using hval
  have hsum : HasDerivAt
      (fun ξ => ∑ j ∈ Finset.range J, hfun ξ ^ j * F j (X ξ) (c ξ))
      (∑ j ∈ Finset.range J,
        (hfun ζ ^ (j + 1) *
          (formalEuler S (fun Y => F j Y (c ζ)) (X ζ) -
            (j : ℂ) * F j (X ζ) (c ζ)) +
          hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ) * c')) ζ := by
    refine hasDerivAt_sum_local (Finset.range J)
      (fun j ξ => hfun ξ ^ j * F j (X ξ) (c ξ))
      (fun j => hfun ζ ^ (j + 1) *
        (formalEuler S (fun Y => F j Y (c ζ)) (X ζ) -
          (j : ℂ) * F j (X ζ) (c ζ)) +
        hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ) * c') ?_
    intro j hj
    let H : FormalPoint S × ℂ → ℂ := fun p => F j p.1 p.2
    let g : FormalPoint S → ℂ := fun Y => F j Y (c ζ)
    let k : ℂ → ℂ := fun u => F j (X ζ) u
    let dH := fderiv ℂ H (X ζ, c ζ)
    have hHA : AnalyticAt ℂ H (X ζ, c ζ) := by
      exact hF j (X ζ, c ζ) hX
    have hHF : HasFDerivAt H dH (X ζ, c ζ) := by
      exact hHA.differentiableAt.hasFDerivAt
    have hgA : AnalyticAt ℂ g (X ζ) := by
      change AnalyticAt ℂ
        (H ∘ fun Y : FormalPoint S => (Y, c ζ)) (X ζ)
      have hfirst : AnalyticAt ℂ (fun Y : FormalPoint S => Y) (X ζ) := analyticAt_id
      have hsecond : AnalyticAt ℂ (fun _ : FormalPoint S => c ζ) (X ζ) := analyticAt_const
      exact AnalyticAt.comp (g := H) (f := fun Y : FormalPoint S => (Y, c ζ))
        hHA (AnalyticAt.prod hfirst hsecond)
    have hgF : HasFDerivAt g (fderiv ℂ g (X ζ)) (X ζ) := by
      exact hgA.differentiableAt.hasFDerivAt
    have hkA : AnalyticAt ℂ k (c ζ) := by
      change AnalyticAt ℂ (H ∘ fun u : ℂ => (X ζ, u)) (c ζ)
      have hfirst : AnalyticAt ℂ (fun _ : ℂ => X ζ) (c ζ) := analyticAt_const
      have hsecond : AnalyticAt ℂ (fun u : ℂ => u) (c ζ) := analyticAt_id
      exact AnalyticAt.comp (g := H) (f := fun u : ℂ => (X ζ, u))
        hHA (AnalyticAt.prod hfirst hsecond)
    have hkD : HasDerivAt k (deriv k (c ζ)) (c ζ) :=
      hkA.differentiableAt.hasDerivAt
    have hstateCurve : HasDerivAt (fun ξ => (X ξ, c ζ)) (ζ⁻¹ • v, 0) ζ :=
      hXpath.prodMk (hasDerivAt_const ζ (c ζ))
    have hfiberCurve : HasDerivAt (fun ξ => (X ζ, c ξ)) (0, c') ζ :=
      (hasDerivAt_const ζ (X ζ)).prodMk hc
    have hwholeCurve : HasDerivAt (fun ξ => (X ξ, c ξ)) (ζ⁻¹ • v, c') ζ :=
      hXpath.prodMk hc
    have hstateJoint : HasDerivAt (fun ξ => H (X ξ, c ζ))
        (dH (ζ⁻¹ • v, 0)) ζ := by
      simpa [Function.comp_def] using
        comp_hasDerivAt_aux (g := H) (f := fun ξ => (X ξ, c ζ)) hHF hstateCurve
    have hstateSlice : HasDerivAt (fun ξ => g (X ξ))
        ((fderiv ℂ g (X ζ)) (ζ⁻¹ • v)) ζ :=
      comp_hasDerivAt_aux (g := g) (f := X) hgF hXpath
    have hv : v = ∑ i : Fin (S.slow.count + 1),
        ((additiveSlowWeight S.slow i : ℂ) *
          (X ζ) (Fin.castAdd S.ordinaryDimension i)) •
            Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ) := by
      ext l
      induction l using Fin.addCases with
      | left i =>
          have hsumCoord :
              (∑ x : Fin (S.slow.count + 1),
                ((additiveSlowWeight S.slow x : ℂ) *
                  (X ζ) (Fin.castAdd S.ordinaryDimension x)) •
                    Pi.single (Fin.castAdd S.ordinaryDimension x) (1 : ℂ))
                  (Fin.castAdd S.ordinaryDimension i) =
                (additiveSlowWeight S.slow i : ℂ) *
                  (X ζ) (Fin.castAdd S.ordinaryDimension i) := by
            simp [Pi.single_apply]
          dsimp [v, lateralFormalArgumentVelocity]
          simp only [Fin.append_left]
          rw [hsumCoord]
      | right i =>
          have hne (x : Fin (S.slow.count + 1)) :
              Fin.castAdd S.ordinaryDimension x ≠ Fin.natAdd (S.slow.count + 1) i := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
          have hsumCoord :
              (∑ x : Fin (S.slow.count + 1),
                ((additiveSlowWeight S.slow x : ℂ) *
                  (X ζ) (Fin.castAdd S.ordinaryDimension x)) •
                    Pi.single (Fin.castAdd S.ordinaryDimension x) (1 : ℂ))
                  (Fin.natAdd (S.slow.count + 1) i) = 0 := by
            simp only [Finset.sum_apply]
            apply Finset.sum_eq_zero
            intro x hx
            simp [Pi.single_apply, hne x]
          dsimp [v, lateralFormalArgumentVelocity]
          simp only [Fin.append_right]
          rw [hsumCoord]
    have hpartial : (fderiv ℂ g (X ζ)) (ζ⁻¹ • v) =
        ζ⁻¹ * formalEuler S g (X ζ) := by
      rw [hv, map_smul, map_sum]
      simp [formalEuler, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
    have hstateD : dH (ζ⁻¹ • v, 0) = ζ⁻¹ * formalEuler S g (X ζ) := by
      calc
        dH (ζ⁻¹ • v, 0) = deriv (fun ξ => H (X ξ, c ζ)) ζ :=
          hstateJoint.deriv.symm
        _ = deriv (fun ξ => g (X ξ)) ζ := by rfl
        _ = ζ⁻¹ * formalEuler S g (X ζ) := by rw [hstateSlice.deriv, hpartial]
    have hfiberJoint : HasDerivAt (fun ξ => H (X ζ, c ξ))
        (dH (0, c')) ζ := by
      simpa [Function.comp_def] using
        comp_hasDerivAt_aux (g := H) (f := fun ξ => (X ζ, c ξ)) hHF hfiberCurve
    have hfiberSlice : HasDerivAt (fun ξ => k (c ξ))
        (deriv k (c ζ) * c') ζ := by
      have h := comp_hasDerivAt_aux (g := k) (f := c) hkD.hasFDerivAt hc
      simpa [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, mul_comm] using h
    have hfiberD : dH (0, c') = deriv k (c ζ) * c' := by
      calc
        dH (0, c') = deriv (fun ξ => H (X ζ, c ξ)) ζ := hfiberJoint.deriv.symm
        _ = deriv (fun ξ => k (c ξ)) ζ := by rfl
        _ = deriv k (c ζ) * c' := hfiberSlice.deriv
    have hlinear : dH (ζ⁻¹ • v, c') =
        dH (ζ⁻¹ • v, 0) + dH (0, c') := by
      have hp : (ζ⁻¹ • v, c') = (ζ⁻¹ • v, 0) + (0, c') := by
        ext <;> simp
      rw [hp, map_add]
    have hwhole : HasDerivAt (fun ξ => H (X ξ, c ξ))
        (ζ⁻¹ * formalEuler S g (X ζ) + deriv k (c ζ) * c') ζ := by
      have hd : dH (ζ⁻¹ • v, c') =
          ζ⁻¹ * formalEuler S g (X ζ) + deriv k (c ζ) * c' := by
        rw [hlinear, hstateD, hfiberD]
      have hwhole0 := comp_hasDerivAt_aux (g := H) (f := fun ξ => (X ξ, c ξ))
        hHF hwholeCurve
      simpa only [Function.comp_def, hd] using hwhole0
    have hcoeff : HasDerivAt (fun ξ => F j (X ξ) (c ξ))
        (ζ⁻¹ * formalEuler S (fun Y => F j Y (c ζ)) (X ζ) +
          deriv (fun u => F j (X ζ) u) (c ζ) * c') ζ := by
      simpa [H, g, k, Function.comp_def] using hwhole
    have hmul := hasDerivAt_mul_local (hweight j) hcoeff
    convert hmul using 1
    rw [hexpLog]
    ring
  have hfiberSum : HasDerivAt
      (fun u => ∑ j ∈ Finset.range J, hfun ζ ^ j * F j (X ζ) u)
      (∑ j ∈ Finset.range J,
        hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ)) (c ζ) := by
    refine hasDerivAt_sum_local (Finset.range J)
      (fun j u => hfun ζ ^ j * F j (X ζ) u)
      (fun j => hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ)) ?_
    intro j hj
    have hFA : AnalyticAt ℂ
        (fun p : FormalPoint S × ℂ => F j p.1 p.2) (X ζ, c ζ) :=
      hF j (X ζ, c ζ) hX
    have hkA : AnalyticAt ℂ (fun u : ℂ => F j (X ζ) u) (c ζ) := by
      change AnalyticAt ℂ
        ((fun p : FormalPoint S × ℂ => F j p.1 p.2) ∘ fun u : ℂ => (X ζ, u)) (c ζ)
      have hfirst : AnalyticAt ℂ (fun _ : ℂ => X ζ) (c ζ) := analyticAt_const
      have hsecond : AnalyticAt ℂ (fun u : ℂ => u) (c ζ) := analyticAt_id
      exact hFA.comp (hfirst.prod hsecond)
    have hkD : HasDerivAt (fun u : ℂ => F j (X ζ) u)
        (deriv (fun u => F j (X ζ) u) (c ζ)) (c ζ) :=
      hkA.differentiableAt.hasDerivAt
    simpa using hasDerivAt_mul_local
      (hasDerivAt_const (c ζ) (hfun ζ ^ j)) hkD
  have hfiberDeriv : deriv
      (fun u => ∑ j ∈ Finset.range J, hfun ζ ^ j * F j (X ζ) u) (c ζ) =
        ∑ j ∈ Finset.range J,
          hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ) := hfiberSum.deriv
  let eulerTerm : ℕ → ℂ := fun j =>
    hfun ζ ^ (j + 1) *
      (formalEuler S (fun Y => F j Y (c ζ)) (X ζ) -
        (j : ℂ) * F j (X ζ) (c ζ))
  let fiberTerm : ℕ → ℂ := fun j =>
    hfun ζ ^ j * deriv (fun u => F j (X ζ) u) (c ζ)
  have hcombine :
      Finset.sum (Finset.range J) (fun j => eulerTerm j + fiberTerm j * c') =
        Finset.sum (Finset.range J) eulerTerm +
          deriv (fun u => ∑ j ∈ Finset.range J, hfun ζ ^ j * F j (X ζ) u)
            (c ζ) * c' := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hfiberDeriv]
  rw [hcombine] at hsum
  simpa [X, hfun, Function.comp_def] using hsum

end Hilbert16.AdditiveA
