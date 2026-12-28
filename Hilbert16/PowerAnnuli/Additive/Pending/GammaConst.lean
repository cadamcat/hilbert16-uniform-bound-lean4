import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.Shift
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ComplexifyPath
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FderivDirection
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Pending.LogPowerDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.RealFactorCharts
/-!
# Residual path: `gamma_const`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)

private theorem complexify_mkArg_local {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) =
      Hilbert16.BoxKernels.mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  ext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) m <;>
      simp [mkArg, Hilbert16.BoxKernels.mkArgC, complexify]
  · simp [mkArg, Hilbert16.BoxKernels.mkArgC, complexify]

private theorem hasDerivAt_comp_complexify_local {n : ℕ} {F : ComplexSpace n → ℂ}
    {w : ℝ → Space n} {w' : Space n} {s : ℝ}
    (hF : DifferentiableAt ℂ F (complexify (w s))) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun t => F (complexify (w t)))
      (fderiv ℂ F (complexify (w s)) (complexify w')) s := by
  have hwc : HasDerivAt (fun t => complexify (w t)) (complexify w') s := by
    have h := (Hilbert16.TerminalModels.complexifyLinear n).hasFDerivAt.comp_hasDerivAt s hw
    simpa [Function.comp_def, Hilbert16.TerminalModels.complexifyLinear_apply] using h
  have hF' : HasFDerivAt F (fderiv ℂ F (complexify (w s))) (complexify (w s)) :=
    hF.hasFDerivAt
  have h := (hF'.restrictScalars (𝕜 := ℝ)).comp_hasDerivAt s hwc
  simpa [Function.comp_def] using h

private theorem hasDerivAt_re_local {f : ℝ → ℂ} {c : ℂ} {s : ℝ}
    (h : HasDerivAt f c s) : HasDerivAt (fun t => (f t).re) c.re s :=
  (Complex.reCLM.hasFDerivAt (x := f s)).comp_hasDerivAt s h

private theorem fderiv_mkArg_dir_local {k r : ℕ} (rt : Fin r → ℚ)
    {F : ComplexSpace (k + r + 1) → ℂ} {W : ComplexSpace (k + r + 1)}
    (X : Space r) (hX : argProfC W = complexify X)
    (ℓ : ℝ) :
    fderiv ℂ F W (complexify
      (mkArg (0 : Space k) (fun j => (rt j : ℝ) * X j * ℓ) 0)) =
      (ℓ : ℂ) * Hilbert16.BoxKernels.rateEuler rt F W := by
  let iProf : Fin r → Fin (k + r + 1) := fun j => Fin.castAdd 1 (Fin.natAdd k j)
  let c : Fin r → ℂ := fun j => (rt j : ℂ) * argProfC W j * (ℓ : ℂ)
  have hvec : complexify (mkArg (0 : Space k)
      (fun j => (rt j : ℝ) * X j * ℓ) 0) =
      ∑ j, c j • (Pi.single (iProf j) (1 : ℂ) : ComplexSpace (k + r + 1)) := by
    ext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
      · simp only [mkArg, complexify, Fin.append_left, Fin.append_right, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        apply Eq.symm
        rw [Finset.sum_eq_zero]
        · simp
        · intro j' hj'
          have hidx' : iProf j' ≠ Fin.castAdd 1 (Fin.castAdd r j) := by
            intro heq
            have heq' : Fin.natAdd k j' = Fin.castAdd r j :=
              Fin.castAdd_injective (k + r) 1 heq
            have hv := congrArg Fin.val heq'
            simp at hv
            omega
          have hidx : Fin.castAdd 1 (Fin.castAdd r j) ≠ iProf j' :=
            fun heq => hidx' heq.symm
          simp [hidx]
      · simp only [mkArg, complexify, Fin.append_left, Fin.append_right, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single j]
        · simp only [iProf, c, if_pos rfl, mul_one]
          rw [hX]
          simp only [complexify]
          push_cast
          ring
        · intro j' _ hj'
          have hidx : Fin.castAdd 1 (Fin.natAdd k j) ≠ iProf j' := by
            intro heq
            have hEq : j' = j :=
              (Fin.natAddEmb k).injective
                (Fin.castAdd_injective (k + r) 1 heq.symm)
            exact hj' hEq
          simp only [if_neg hidx, mul_zero]
        · simp
    · have hm : m = 0 := Fin.eq_zero m
      subst m
      simp only [mkArg, complexify, Fin.append_right, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      apply Eq.symm
      rw [Finset.sum_eq_zero]
      · simp
      · intro j hj'
        have hidx' : iProf j ≠ Fin.natAdd (k + r) 0 := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [iProf] at hv
          omega
        have hidx : Fin.natAdd (k + r) 0 ≠ iProf j := fun heq => hidx' heq.symm
        simp [hidx]
  calc
    fderiv ℂ F W (complexify
        (mkArg (0 : Space k) (fun j => (rt j : ℝ) * X j * ℓ) 0)) =
        fderiv ℂ F W (∑ j, c j • (Pi.single (iProf j) (1 : ℂ) : ComplexSpace (k + r + 1))) := by
          rw [hvec]
    _ = ∑ j, c j * fderiv ℂ F W (Pi.single (iProf j) (1 : ℂ)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = (ℓ : ℂ) * Hilbert16.BoxKernels.rateEuler rt F W := by
          unfold c iProf Hilbert16.BoxKernels.rateEuler
            Hilbert16.AdditivePrimitives.coordDeriv
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [hX]
          simp only [complexify]
          push_cast
          ring

/- Masking the fast profiles leaves a path with fixed ordinary block and only the
pure profiles varying. Their derivatives are their rates times `τ'/τ` times the
profile values. The chain rule and the Euler identity give derivative
`-(τ'/τ) · re(R)` for the real residual, so the derivative of `|A| τ re(R)` is
zero. The mean value theorem then makes this invariant constant on the interval. -/
/-- The invariant `γ = |A| T R` is constant along the path, because `D_p R = -R`.
Source: 10-terminal.tex:476-478. -/
theorem AnnularResidual.gamma_const (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ResidualPath Rd V curve start finish) :
    ∀ s ∈ Icc start finish, ∀ t ∈ Icc start finish,
      Rd.gammaAt V curve s = Rd.gammaAt V curve t := by
  let τfun : ℝ → ℝ := fun q => (chartAlong P V curve q).1
  let ufun : ℝ → ℝ := fun q => (chartAlong P V curve q).2
  let γ : ℝ → ℝ := fun q => Rd.gammaAt V curve q
  have hγderiv : ∀ s ∈ Icc start finish, HasDerivAt γ 0 s := by
    intro s hs
    let p : Space a := A.parameter V
    let x : Space (a + 2) := Fin.append p (planeCoordinates (curve s))
    have hx : x ∈ P.region := by
      simpa [x, p] using h.region s hs
    obtain ⟨hτ, -⟩ :=
      chartAlong_hasDerivAt P V h.degree curve s (h.solution s hs) hx
    have hτ' : HasDerivAt τfun (P.clockVelocity x) s := by
      simpa [τfun, x, p] using hτ
    have hτpos : 0 < τfun s := by
      simpa [τfun, chartAlong, x, p] using P.positive_clock x hx
    let ℓ : ℝ := P.clockVelocity x / τfun s
    have hprof : ∀ j, N.profiles.statePower j = 0 →
        HasDerivAt (fun q => N.profiles.value p (τfun q) (ufun q) j)
          ((N.profiles.clockPower j : ℝ) *
            N.profiles.value p (τfun s) (ufun s) j * ℓ) s := by
      intro j hb
      let α : ℝ := (N.profiles.clockPower j : ℝ)
      have hpow : HasDerivAt (fun q => τfun q ^ α)
          (P.clockVelocity x * α * τfun s ^ (α - 1)) s := by
        simpa [α] using hτ'.rpow_const (p := α) (Or.inl hτpos.ne')
      have hbase : HasDerivAt
          (fun q => N.profiles.coefficient j p * τfun q ^ α)
          (N.profiles.coefficient j p *
            (P.clockVelocity x * α * τfun s ^ (α - 1))) s := by
        convert (hasDerivAt_const s (N.profiles.coefficient j p)).mul hpow using 1 <;> simp
      have hvalue : N.profiles.value p (τfun s) (ufun s) j =
          N.profiles.coefficient j p * τfun s ^ α := by
        simp [ScalarProfiles.value, hb, α]
      have hderiv : N.profiles.coefficient j p *
            (P.clockVelocity x * α * τfun s ^ (α - 1)) =
          α * N.profiles.value p (τfun s) (ufun s) j * ℓ := by
        rw [hvalue, Real.rpow_sub_one hτpos.ne']
        dsimp [ℓ]
        field_simp [hτpos.ne'] <;> ring
      simpa [ScalarProfiles.value, hb, α] using hbase.congr_deriv hderiv
    let Xpath : ℝ → Space N.profiles.count := fun q j =>
      if N.profiles.statePower j = 0 then
        N.profiles.value p (τfun q) (ufun q) j else 0
    let Wpath : ℝ → Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
      fun q => mkArg (N.factor.ordinary p) (Xpath q) 0
    let vel : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
      mkArg (0 : Space N.factor.ordinaryCount)
        (fun j => (diagRates N.profiles.clockPower N.profiles.statePower j : ℝ) *
          Xpath s j * ℓ) 0
    have hWp : HasDerivAt Wpath vel s := by
      apply hasDerivAt_pi.mpr
      intro i
      refine Fin.addCases (fun m => ?_) (fun m => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) m
        · simpa [Wpath, vel, mkArg] using
            (hasDerivAt_const s (N.factor.ordinary p j))
        · by_cases hb : N.profiles.statePower j = 0
          · simpa [Wpath, vel, Xpath, mkArg, diagRates, ℓ, hb] using hprof j hb
          · simpa [Wpath, vel, Xpath, mkArg, diagRates, hb] using
              (hasDerivAt_const s (0 : ℝ))
      · simpa [Wpath, vel, mkArg] using (hasDerivAt_const s (0 : ℝ))
    have harg : ∀ q, argAt N V curve q = complexify
        (mkArg (N.factor.ordinary p)
          (N.profiles.value p (τfun q) (ufun q)) 0) := by
      intro q
      simp [argAt, annArgC, complexify_mkArg_local, p, τfun, ufun]
    have hmasked : ∀ q, pureMask N.profiles.statePower (argAt N V curve q) =
        complexify (Wpath q) := by
      intro q
      have hOrd : argOrdC (complexify
          (mkArg (N.factor.ordinary p)
            (N.profiles.value p (τfun q) (ufun q)) 0)) =
          complexify (N.factor.ordinary p) := by
        rw [complexify_mkArg_local]
        exact ordA_mkArgC _ _ _
      have hProf : argProfC (complexify
          (mkArg (N.factor.ordinary p)
            (N.profiles.value p (τfun q) (ufun q)) 0)) =
          complexify (N.profiles.value p (τfun q) (ufun q)) := by
        rw [complexify_mkArg_local]
        exact profA_mkArgC _ _ _
      have hLast : (complexify
          (mkArg (N.factor.ordinary p)
            (N.profiles.value p (τfun q) (ufun q)) 0))
          (Fin.last _) = 0 := by
        rw [complexify_mkArg_local]
        simp [lastA_mkArgC]
      have hmaskProf : maskProf N.profiles.statePower
          (complexify (N.profiles.value p (τfun q) (ufun q))) = complexify (Xpath q) := by
        funext j
        by_cases hb : N.profiles.statePower j = 0 <;>
          simp [maskProf, Xpath, complexify, hb]
      rw [harg q, pureMask_eq, hOrd, hProf, hLast, complexify_mkArg_local, hmaskProf]
      simp
    have hWmem : complexify (Wpath s) ∈ baseBoxC (complexify ω₀) ρ₁ := by
      have h := pureMask_mem_baseBox N.profiles.statePower (h.box s hs)
      rwa [hmasked s] at h
    have hX : argProfC (complexify (Wpath s)) = complexify (Xpath s) := by
      funext j
      simp [argProfC, Wpath, Xpath, mkArg, complexify]
    have hF : DifferentiableAt ℂ Rd.rest (complexify (Wpath s)) :=
      (Rd.rest_analytic _ hWmem).differentiableAt
    have hrestC : HasDerivAt (fun q => Rd.rest (complexify (Wpath q)))
        (fderiv ℂ Rd.rest (complexify (Wpath s)) (complexify vel)) s :=
      hasDerivAt_comp_complexify_local hF hWp
    have hdir : fderiv ℂ Rd.rest (complexify (Wpath s)) (complexify vel) =
        (ℓ : ℂ) * Hilbert16.BoxKernels.rateEuler
          (diagRates N.profiles.clockPower N.profiles.statePower) Rd.rest
          (complexify (Wpath s)) := by
      change fderiv ℂ Rd.rest (complexify (Wpath s))
          (complexify (mkArg (0 : Space N.factor.ordinaryCount)
            (fun j => (diagRates N.profiles.clockPower N.profiles.statePower j : ℝ) *
              Xpath s j * ℓ) 0)) = _
      exact fderiv_mkArg_dir_local (F := Rd.rest)
        (W := complexify (Wpath s))
        (diagRates N.profiles.clockPower N.profiles.statePower) (Xpath s) hX ℓ
    have hrestC' := hrestC
    rw [hdir, Rd.rest_euler (complexify (Wpath s)) hWmem] at hrestC'
    have hRestEq : (fun q => (Rd.rest (argAt N V curve q)).re) =
        (fun q => (Rd.rest (complexify (Wpath q))).re) := by
      funext q
      rw [Rd.rest_pure (argAt N V curve q), hmasked q]
    have hRvalue : Rd.rest (argAt N V curve s) =
        Rd.rest (complexify (Wpath s)) := by
      calc
        Rd.rest (argAt N V curve s) =
            Rd.rest (pureMask N.profiles.statePower (argAt N V curve s)) :=
              Rd.rest_pure (argAt N V curve s)
        _ = Rd.rest (complexify (Wpath s)) := congrArg Rd.rest (hmasked s)
    have hrestRe0 := hasDerivAt_re_local hrestC'
    rw [← hRestEq] at hrestRe0
    have hrestRe : HasDerivAt (fun q => (Rd.rest (argAt N V curve q)).re)
        (-(ℓ * (Rd.rest (argAt N V curve s)).re)) s := by
      apply hrestRe0.congr_deriv
      rw [hRvalue]
      simp [Complex.mul_re]
    let amp : ℝ := |N.amplitude p|
    have hampτ : HasDerivAt (fun q => amp * τfun q)
        (amp * P.clockVelocity x) s := by
      convert (hasDerivAt_const s amp).mul hτ' using 1 <;> simp
    have hgammaRaw : HasDerivAt
        (fun q => amp * τfun q * (Rd.rest (argAt N V curve q)).re)
        (amp * P.clockVelocity x * (Rd.rest (argAt N V curve s)).re +
          (amp * τfun s) * (-(ℓ * (Rd.rest (argAt N V curve s)).re))) s :=
      hampτ.mul hrestRe
    have hzero : amp * P.clockVelocity x * (Rd.rest (argAt N V curve s)).re +
          (amp * τfun s) * (-(ℓ * (Rd.rest (argAt N V curve s)).re)) = 0 := by
      dsimp [ℓ]
      field_simp [hτpos.ne']
      ring
    have hgamma := hgammaRaw.congr_deriv hzero
    simpa [γ, AnnularResidual.gammaAt, amp, τfun, p] using hgamma
  have hcont : ContinuousOn γ (Icc start finish) := fun s hs =>
    (hγderiv s hs).continuousAt.continuousWithinAt
  have hright : ∀ s ∈ Ico start finish, HasDerivWithinAt γ 0 (Ici s) s := by
    intro s hs
    exact (hγderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont hright
  intro s hs t ht
  exact (hconst s hs).trans (hconst t ht).symm

end Hilbert16.PowerAnnuli
