import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The conjugated linear flow solves the lateral equation along a path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

private lemma hasDerivAt_complex_exp (x : ℂ) :
    HasDerivAt Complex.exp (Complex.exp x) x := by
  have hzero : HasDerivAt Complex.exp 1 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hsmall : (fun y : ℂ => Complex.exp y - 1 - y) =o[nhds 0] fun y => y := by
      refine Asymptotics.isLittleO_iff.2 ?_
      intro ε hε
      have hball : Metric.ball (0 : ℂ) (min 1 ε) ∈ nhds (0 : ℂ) :=
        Metric.ball_mem_nhds _ (lt_min (by norm_num) hε)
      filter_upwards [hball] with y hy
      have hy' : ‖y‖ < min 1 ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hy1 : ‖y‖ ≤ 1 := (lt_of_lt_of_le hy' (min_le_left _ _)).le
      have hyε : ‖y‖ ≤ ε := (lt_of_lt_of_le hy' (min_le_right _ _)).le
      calc
        ‖Complex.exp y - 1 - y‖ ≤ ‖y‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hy1
        _ = ‖y‖ * ‖y‖ := by rw [pow_two]
        _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right hyε (norm_nonneg _)
    simpa [Complex.exp_zero, smul_eq_mul] using hsmall
  have hshift : HasDerivAt (fun y : ℂ => Complex.exp (x + y)) (Complex.exp x) 0 := by
    simpa only [Complex.exp_add, mul_one] using hzero.const_mul (Complex.exp x)
  have hsub : HasDerivAt (fun y : ℂ => y - x) 1 x :=
    (hasDerivAt_id' x).sub_const x
  have hcomp := HasDerivAt.comp_of_eq x hshift hsub (by simp)
  simpa [Function.comp_def, add_sub_cancel_left] using hcomp

/- Proof sketch. Put `x s = (z, γ s, a)` and `U s = exp (Λ (x s) - c) * u₀`. By `hΛ` at
`x τ` and `HasDerivAt.comp`, `s ↦ Λ (x s)` has derivative `λ γ'` at `τ`, where
`λ = additiveALinearSlope … (x τ) (L.graph … (x τ))`; so `U' τ = λ γ' U τ`
(`HasDerivAt.cexp`, `mul_const`). `L.transform_analytic` gives analyticity of
`(y, u) ↦ L.transform upper q R y u` at `(x τ, U τ)` (the point lies in its set by `hx`
(the polygon lies in `L.geometry.domain`) and `hu`), hence a Fréchet derivative `D`; the chain rule along
`s ↦ ((z, γ s, a), U s)` gives the derivative `D (0, γ', 0) + D (0, 0, 0, U')`
`= ∂_w T · γ' + ∂_u T · λ γ' U`, with `∂_w T = deriv (fun w => T (z, w, a) (U τ)) (γ τ)`
and `∂_u T = deriv (T (x τ)) (U τ)` (restrictions of `D` to coordinate lines). Factor
`γ'` and use `L.linearization` at `(x τ, U τ)`. -/
/-- Along a differentiable path of endpoint values, the transform of the
exponentially transported linear coordinate solves the lateral equation.
Source: `06-additive.tex:230–245,1065–1072`. -/
theorem lateral_flow (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛ : IsSlopePrimitive L upper q R Λ) {z : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {γ : ℝ → ℂ} {γ' c u₀ : ℂ}
    {τ : ℝ} (hγ : HasDerivAt γ γ' τ)
    (hx : (z, γ τ, a) ∈ lateralPolygonDomain L upper q R)
    (hu : ‖Complex.exp (Λ (z, γ τ, a) - c) * u₀‖ < L.stateRadius) :
    HasDerivAt (fun s => L.transform upper q R (z, γ s, a) (Complex.exp (Λ (z, γ s, a) - c) * u₀))
      (additiveAEquation L.geometry S upper q R (z, γ τ, a)
        (L.transform upper q R (z, γ τ, a) (Complex.exp (Λ (z, γ τ, a) - c) * u₀)) * γ') τ := by
  let x : AdditiveLateralPoint S := (z, γ τ, a)
  let lam : ℂ := additiveALinearSlope L.geometry S upper q R x (L.graph upper q R x)
  let u : ℝ → ℂ := fun s => Complex.exp (Λ (z, γ s, a) - c) * u₀
  let H : AdditiveLateralPoint S × ℂ → ℂ := fun y => L.transform upper q R y.1 y.2
  let dH : (AdditiveLateralPoint S × ℂ) →L[ℂ] ℂ := fderiv ℂ H (x, u τ)
  have hxParam : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R := by
    change x.1 ∈ L.geometry.innerRoom upper q R ∧
      x.2.1 ∈ L.geometry.domain upper q R ∧
      x.2.2 ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        L.profileRadius L.parameterRadius R
    exact ⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩
  have hΛx : HasDerivAt (fun w => Λ (z, w, a)) lam (γ τ) := by
    simpa [x, lam] using hΛ x hx
  have hΛpath : HasDerivAt (fun s => Λ (z, γ s, a)) (lam * γ') τ := by
    simpa [Function.comp_def, x] using HasDerivAt.comp τ hΛx hγ
  have harg : HasDerivAt (fun s : ℝ => Λ (z, γ s, a) - c) (lam * γ') τ := by
    simpa using hΛpath.sub_const c
  have hexpComp := HasDerivAt.scomp τ
    (hasDerivAt_complex_exp (Λ (z, γ τ, a) - c)) harg
  have hExpPath0 : HasDerivAt (fun s : ℝ => Complex.exp (Λ (z, γ s, a) - c))
      (lam * γ' * Complex.exp (Λ (z, γ τ, a) - c)) τ := by
    simpa [Function.comp_def] using hexpComp
  have hExpPath : HasDerivAt (fun s : ℝ => Complex.exp (Λ (z, γ s, a) - c))
      (Complex.exp (Λ (z, γ τ, a) - c) * (lam * γ')) τ :=
    hExpPath0.congr_deriv (by ring)
  have huDeriv : HasDerivAt u (lam * γ' * u τ) τ := by
    have h := hExpPath.mul_const u₀
    apply h.congr_deriv
    simp [u]
    ring
  have huRoom : ‖u τ‖ < L.stateRadius := by
    simpa [u] using hu
  have hH : HasFDerivAt H dH (x, u τ) := by
    exact ((L.transform_analytic upper q R hq hR) (x, u τ)
      ⟨hxParam, huRoom⟩).differentiableAt.hasFDerivAt
  have hparam : HasDerivAt (fun s : ℝ => (z, γ s, a)) (0, γ', 0) τ :=
    (hasDerivAt_const τ z).prodMk (hγ.prodMk (hasDerivAt_const τ a))
  have hpath : HasDerivAt (fun s : ℝ => ((z, γ s, a), u s))
      ((0, γ', 0), lam * γ' * u τ) τ := hparam.prodMk huDeriv
  have htotal := (hH.restrictScalars ℝ).comp_hasDerivAt τ hpath
  have hWcurve : HasDerivAt (fun w : ℂ => ((z, w, a), u τ))
      ((0, 1, 0), 0) (γ τ) :=
    ((hasDerivAt_const (γ τ) z).prodMk
      ((hasDerivAt_id (γ τ)).prodMk (hasDerivAt_const (γ τ) a))).prodMk
        (hasDerivAt_const (γ τ) (u τ))
  have hWcomp := hH.comp_hasDerivAt (γ τ) hWcurve
  have hWderiv : deriv (fun w : ℂ => L.transform upper q R (z, w, a) (u τ)) (γ τ) =
      dH ((0, 1, 0), 0) := by
    simpa [H, Function.comp_def, dH] using hWcomp.deriv
  have hUcurve : HasDerivAt (fun v : ℂ => (x, v))
      ((0 : AdditiveLateralPoint S), (1 : ℂ)) (u τ) := by
    have h := (hasDerivAt_const (u τ) x).prodMk (hasDerivAt_id (u τ))
    simpa using h
  have hUcomp := hH.comp_hasDerivAt (u τ) hUcurve
  have hUderiv : deriv (L.transform upper q R x) (u τ) =
      dH ((0 : AdditiveLateralPoint S), (1 : ℂ)) := by
    simpa [H, Function.comp_def, dH] using hUcomp.deriv
  have hUderiv' : dH ((0, 0, 0), 1) = deriv (L.transform upper q R x) (u τ) :=
    hUderiv.symm
  have hv : (((0, γ', 0), lam * γ' * u τ) : AdditiveLateralPoint S × ℂ) =
      γ' • ((0, 1, 0), 0) + (lam * γ' * u τ) • ((0, 0, 0), 1) := by
    ext <;> simp
  have hchain : dH ((0, γ', 0), lam * γ' * u τ) =
      additiveAEquation L.geometry S upper q R x (L.transform upper q R x (u τ)) * γ' := by
    have hlin := L.linearization upper q R x (u τ) hq hR hxParam huRoom
    calc
      dH ((0, γ', 0), lam * γ' * u τ) =
          γ' * dH ((0, 1, 0), 0) + (lam * γ' * u τ) * dH ((0, 0, 0), 1) := by
            rw [hv]
            simp only [map_add, map_smul, smul_eq_mul]
      _ = γ' * deriv (fun w : ℂ => L.transform upper q R (z, w, a) (u τ)) (γ τ) +
          (lam * γ' * u τ) * deriv (L.transform upper q R x) (u τ) := by
            rw [hWderiv.symm, hUderiv']
      _ = (deriv (fun w : ℂ => L.transform upper q R (z, w, a) (u τ)) (γ τ) +
          lam * u τ * deriv (L.transform upper q R x) (u τ)) * γ' := by ring
      _ = additiveAEquation L.geometry S upper q R x
          (L.transform upper q R x (u τ)) * γ' := by
            simpa [x, lam] using congrArg (fun t : ℂ => t * γ') hlin
  have hfinal := htotal.congr_deriv (by simpa using hchain)
  simpa [H, x, u, Function.comp_def] using hfinal

end Hilbert16.AdditiveA
