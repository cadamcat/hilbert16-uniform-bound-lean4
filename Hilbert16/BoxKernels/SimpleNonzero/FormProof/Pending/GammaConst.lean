import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.BoxArgPathPow
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchDynamics
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ComplexifyPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FderivDirection
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Additive action readings: `nz_gamma_const`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.AdditivePrimitives Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ}
variable {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace NonzeroLinearization

variable {L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁}
variable (Z : NonzeroLinearization N.factor.field.value N.profiles.clockPower N.clockPower
  (complexify ω₀) L.root L.lin ρ₁ ρ₃ M₂ C₂)

/-
Proof sketch:
Let `u ↦ G u = τ(u)^λ · rRest (w u)` with `w u = boxArg N p (chartAlong P V curve u)`. At each
`u ∈ Icc start finish` the point is on `L.brSupp`, so `W = complexify (w u) ∈ baseBoxC (complexify ω₀) ρ₁`
(as in `ZeroLinearization.brDynamics`: tube radius `3ρ₁/4`, profile radius `≤ ρ₁/2`). By
`hasDerivAt_comp_complexify` (`Z.rest_analytic`), `boxArg_hasDerivAt_pow`, `fderiv_mkArg_dir` and
`stateDeriv_eq_zero_of_read Z.rest_read`, `(Z.rest ∘ complexify ∘ w)' = ℓ · rateEuler rt Z.rest W =
-λ ℓ Z.rest W` (`Z.rest_euler`), `ℓ = τ'/τ`; real parts (`hasDerivAt_re_of`). With
`(τ^λ)' = λ τ^λ ℓ` (`HasDerivAt.rpow_const`, `box_chart_dynamics`), `G' = λ τ^λ ℓ R - τ^λ λ ℓ R = 0`
at every point of `Icc start finish`. Hence `G` is constant on `Icc start finish`
(`constant_of_has_deriv_right_zero`, continuity from the derivatives); multiply by the amplitude.
-/
/-- The invariant `B τ^λ R` is constant along actual path segments of the
branch, because `D_r R = -λ R`. Source: 10-terminal.tex:283–287. -/
theorem nz_gamma_const (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ L.brSupp) :
    ∀ s ∈ Icc start finish, ∀ t ∈ Icc start finish,
    let p := A.parameter V
    let wa := fun u => boxArg N p (chartAlong P V curve u)
    N.amplitude p * (chartAlong P V curve s).1 ^ (N.clockPower : ℝ) * Z.rRest (wa s) =
      N.amplitude p * (chartAlong P V curve t).1 ^ (N.clockPower : ℝ) * Z.rRest (wa t) := by
  intro s hs t ht
  dsimp only
  let p := A.parameter V
  let wa := fun u => boxArg N p (chartAlong P V curve u)
  let q : ℝ := N.clockPower
  let G := fun u => Real.rpow (chartAlong P V curve u).1 q * Z.rRest (wa u)
  have hderiv : ∀ u ∈ Icc start finish, HasDerivAt G 0 u := by
    intro u hu
    let x := Fin.append p (planeCoordinates (curve u))
    let y := chartAlong P V curve u
    let w := wa u
    let W := complexify w
    let τ := y.1
    let ℓ := P.clockVelocity x / τ
    have hsuppu := hsupp u hu
    have hxreg : x ∈ P.region := hsuppu.1
    have hbranch := hsuppu.2
    change boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈
      L.tube (3 * ρ₁ / 4) at hbranch
    have hparam : (fun i => x (Fin.castAdd 2 i)) = p := by
      dsimp [x, p]
      exact append_castAdd_param _ _
    rw [hparam] at hbranch
    have hy : y = P.coordinate x := by rfl
    have htube : w ∈ L.tube (3 * ρ₁ / 4) := by
      have hbranch' := hbranch
      rw [← hy] at hbranch'
      simpa [w, wa, y] using hbranch'
    rcases htube with ⟨hω, hX, hz⟩
    have hprofRad : ZeroLinearization.profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
    have hW : W ∈ baseBoxC (complexify ω₀) ρ₁ := by
      apply ZeroLinearization.complexify_mem_baseBoxC
      · exact hω.trans (by linarith [hρ₁])
      · exact hX.trans_le (hprofRad.trans (by linarith))
    have hτpos : 0 < τ := by
      dsimp [τ, y, x]
      exact P.positive_clock _ hxreg
    have hchart := box_chart_dynamics N V hV curve u (hγ u hu) hxreg
    have hτd : HasDerivAt (fun v => (chartAlong P V curve v).1)
        (P.clockVelocity x) u := by
      simpa [x] using hchart.1
    have hbox := boxArg_hasDerivAt_pow N V hV curve u (hγ u hu) hxreg
    let X := N.profiles.value p τ 1
    have hXarg : argProfC W = complexify X := by
      have hXw : argProf w = X := by
        funext j
        simp [argProf, w, wa, boxArg, ScalarFactor.arguments, X, τ, y]
      calc
        argProfC W = complexify (argProf w) := by
          simpa only [W] using argProfC_complexify w
        _ = complexify X := congrArg complexify hXw
    have hdiff : DifferentiableAt ℂ Z.rest W := (Z.rest_analytic W hW).differentiableAt
    have hrestC0 : HasDerivAt (fun v => Z.rest (complexify (wa v)))
        ((ℓ : ℂ) * rateEuler N.profiles.clockPower Z.rest W +
          ((N.amplitude p * Real.rpow τ q *
            N.factor.value p (N.profiles.value p τ 1) y.2 * ℓ : ℝ) : ℂ) *
            stateDeriv Z.rest W) u := by
      have hbox' : HasDerivAt (fun v => boxArg N p (chartAlong P V curve v))
          (mkArg (0 : Space N.factor.ordinaryCount)
            (fun j => (N.profiles.clockPower j : ℝ) * X j * ℓ)
            (N.amplitude p * Real.rpow τ q *
              N.factor.value p (N.profiles.value p τ 1) y.2 * ℓ)) u := by
        have hbox'' := hbox
        have hprofile : ∀ j,
            N.profiles.value p (chartAlong P V curve u).1 1 j = X j := by
          intro j
          rfl
        simpa [p, wa, X, τ, y, ℓ, hprofile, Real.rpow_def_of_pos hτpos] using hbox''
      have hc := hasDerivAt_comp_complexify hdiff hbox'
      rw [fderiv_mkArg_dir _ hdiff X hXarg ℓ
        (N.amplitude p * Real.rpow τ q *
          N.factor.value p (N.profiles.value p τ 1) y.2 * ℓ)] at hc
      simpa [W, w, wa, Real.rpow_def_of_pos hτpos] using hc
    have hstate : stateDeriv Z.rest W = 0 :=
      stateDeriv_eq_zero_of_read Z.rest_read W
    have heuler := Z.rest_euler W hW
    have hrestC : HasDerivAt (fun v => Z.rest (complexify (wa v)))
        ((ℓ : ℂ) * (-(N.clockPower : ℂ) * Z.rest W)) u := by
      have hc := hrestC0
      rw [hstate, heuler] at hc
      simpa [q, mul_zero, add_zero] using hc
    have hrestR0 := hasDerivAt_re_of hrestC
    have hrestReal : HasDerivAt (fun v => Z.rRest (wa v))
        (-(N.clockPower : ℝ) * ℓ * Z.rRest w) u := by
      have him := Z.rest_real w hW
      have hval : Z.rest W = (Z.rRest w : ℂ) := by
        have hval' := eq_ofReal_re_of_im him
        change Z.rest (complexify w) = ((Z.rest (complexify w)).re : ℂ) at hval'
        change Z.rest (complexify w) = (Z.rRest w : ℂ)
        exact hval'
      have hrestR : HasDerivAt (fun v => (Z.rest (complexify (wa v))).re)
          (-(N.clockPower : ℝ) * ℓ * Z.rRest w) u := by
        convert hrestR0 using 1
        rw [hval]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          mul_zero]
        rw [Complex.neg_re]
        have hlamre : (N.clockPower : ℂ).re = (N.clockPower : ℝ) := by simp
        rw [hlamre]
        simp only [sub_zero]
        ring
      change HasDerivAt (fun v => (Z.rest (complexify (wa v))).re)
        (-(N.clockPower : ℝ) * ℓ * Z.rRest w) u
      exact hrestR
    have hpow0 : HasDerivAt (fun v => Real.rpow (chartAlong P V curve v).1 q)
        (q * Real.rpow τ (q - 1) * P.clockVelocity x) u := by
      exact (Real.hasDerivAt_rpow_const (x := τ) (p := q) (Or.inl hτpos.ne')).comp u hτd
    have hpow : Real.rpow τ (q - 1) = Real.rpow τ q / τ := by
      rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_sub hτpos, Real.rpow_one]
    have hpow' : Real.rpow y.1 (q - 1) = Real.rpow y.1 q / y.1 := by
      simpa [τ] using hpow
    have hpowd : HasDerivAt (fun v => Real.rpow (chartAlong P V curve v).1 q)
        (q * Real.rpow τ q * ℓ) u := by
      convert hpow0 using 1
      dsimp only [ℓ, τ]
      rw [hpow']
      field_simp [hτpos.ne']
    have hG := hpowd.mul hrestReal
    have hG0 : HasDerivAt G 0 u := by
      apply hG.congr_deriv
      dsimp [G, q, τ, y, w, wa]
      ring
    exact hG0
  have hcont : ContinuousOn G (Icc start finish) := fun u hu =>
    (hderiv u hu).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun u hu => (hderiv u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  have hEq : G s = G t := (hconst s hs).trans (hconst t ht).symm
  have hEq' := congrArg (fun z => N.amplitude p * z) hEq
  calc
    _ = N.amplitude p * G s := by dsimp [G]; ring
    _ = N.amplitude p * G t := hEq'
    _ = _ := by dsimp [G]; ring

end NonzeroLinearization

end Hilbert16.BoxKernels
