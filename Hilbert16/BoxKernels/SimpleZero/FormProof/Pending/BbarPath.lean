import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.ReadingsAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.SuppPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Branch readings: `brBbar_path`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-
Proof sketch:
Along the path the ordinary block is constant and the profiles are
`X_j(s) = b_j τ(s)^{r_j}`; `s ↦ rBbar(arg(s))` has derivative
`re (rateEuler rt bbar w) · (log τ)'(s) = 0` (`bbar_euler`; chain rule through `complexify`,
`fderiv_re_comp_basis`, `d/ds X_j = r_j X_j (log τ)'`; the state slot does not enter by
`bbar_read`; chart derivatives along solutions: TerminalAnnuli/ChartDynamics.lean). Conclude with
`constant_of_derivWithin_zero` (or `is_const_of_deriv_eq_zero` on the interval).
-/
/-- The invariant is constant along actual paths of the branch: its
derivative is `D_r b̄ · (log τ)' = 0`. Source: 10-terminal.tex:100–121. -/
theorem brBbar_path (hρ₁ : 0 < ρ₁) (hC₁ : 1 ≤ C₁) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ L.brSupp) :
    ∀ s ∈ Icc start finish,
      L.rBbar (boxArg N (A.parameter V) (chartAlong P V curve s)) =
        L.rBbar (boxArg N (A.parameter V) (chartAlong P V curve start)) := by
  classical
  let k := N.factor.ordinaryCount
  let r := N.profiles.count
  let p := A.parameter V
  let τ : ℝ → ℝ := fun t => (chartAlong P V curve t).1
  let prof : ℝ → Space r := fun t => N.profiles.value p (τ t) 1
  let q : ℝ → Space (k + r + 1) := fun t => mkArg (N.factor.ordinary p) (prof t) 0
  let actual : ℝ → Space (k + r + 1) := fun t => boxArg N p (chartAlong P V curve t)
  let R : Space (k + r + 1) → ℝ := fun y => (L.bbar (complexify y)).re
  have hqOrd : ∀ t, argOrd (q t) = N.factor.ordinary p := by
    intro t
    funext i
    simp [q, mkArg, argOrd, Fin.append_left, Fin.append_right]
  have hactualOrd : ∀ t, argOrd (actual t) = N.factor.ordinary p := by
    intro t
    simpa [actual, p] using boxArg_ord p (chartAlong P V curve t)
  have hqProf : ∀ t, argProf (q t) = prof t := by
    intro t
    funext j
    change q t (Fin.castAdd 1 (Fin.natAdd k j)) = prof t j
    dsimp [q, mkArg]
    rw [Fin.append_left, Fin.append_right]
  have hactualProf : ∀ t, argProf (actual t) = prof t := by
    intro t
    funext j
    change actual t (Fin.castAdd 1 (Fin.natAdd k j)) = prof t j
    dsimp [actual, prof, τ, p, boxArg, ScalarFactor.arguments]
    rw [Fin.append_left, Fin.append_right]
  have hread : ∀ t, L.rBbar (actual t) = R (q t) := by
    intro t
    change (L.bbar (complexify (actual t))).re = (L.bbar (complexify (q t))).re
    apply congrArg Complex.re
    apply L.bbar_read
    · rw [argOrdC_complexify, argOrdC_complexify]
      exact (congrArg complexify ((hqOrd t).trans (hactualOrd t).symm)).symm
    · rw [argProfC_complexify, argProfC_complexify]
      exact (congrArg complexify ((hqProf t).trans (hactualProf t).symm)).symm
  have hderivAll : ∀ s ∈ Icc start finish,
      HasDerivAt (fun t => L.rBbar (actual t)) 0 s := by
    intro s hs
    have hsupp' : Fin.append p (planeCoordinates (curve s)) ∈ P.region ∧
        actual s ∈ L.tube (3 * ρ₁ / 4) := by
      have h := hsupp s hs
      simp only [brSupp, Set.mem_setOf_eq] at h
      refine ⟨?_, ?_⟩
      · simpa [p] using h.1
      · simpa [actual, p, chartAlong, append_castAdd_param] using h.2
    have hx : Fin.append p (planeCoordinates (curve s)) ∈ P.region := hsupp'.1
    have htube : actual s ∈ L.tube (3 * ρ₁ / 4) := hsupp'.2
    change ‖argOrd (actual s) - ω₀‖ < 3 * ρ₁ / 4 ∧
      ‖argProf (actual s)‖ < profRad ρ₁ ρ₂ C₁ ∧
      |(actual s) (Fin.last _) - L.rRoot (actual s)| < ρ₂ / 2 at htube
    have hωactual : ‖argOrd (actual s) - ω₀‖ < ρ₁ := by
      have h := htube.1
      nlinarith [hρ₁]
    have hX : ‖prof s‖ < ρ₁ := by
      have h := htube.2.1
      rw [hactualProf s] at h
      have hrad : profRad ρ₁ ρ₂ C₁ ≤ ρ₁ := by
        unfold profRad
        exact (min_le_left _ _).trans (by linarith)
      exact h.trans_le hrad
    have hωactual' : ‖N.factor.ordinary p - ω₀‖ < ρ₁ := by
      simpa only [hactualOrd s] using hωactual
    have hω : ‖argOrd (q s) - ω₀‖ < ρ₁ := by
      simpa only [hqOrd s] using hωactual'
    have hbase : complexify (q s) ∈ baseBoxC (complexify ω₀) ρ₁ := by
      exact complexify_mem_baseBoxC hω (by rw [hqProf s]; exact hX)
    have hτpos : 0 < τ s := by
      have h := P.positive_clock (Fin.append p (planeCoordinates (curve s))) hx
      simpa [τ, chartAlong] using h
    obtain ⟨hτd, -⟩ := chartAlong_hasDerivAt P V hV curve s (hγ s hs) hx
    have hτd' : HasDerivAt τ (P.clockVelocity (Fin.append p (planeCoordinates (curve s)))) s := by
      simpa [τ, p] using hτd
    let logRate := P.clockVelocity (Fin.append p (planeCoordinates (curve s))) / τ s
    have hlog : HasDerivAt (fun t => Real.log (τ t)) logRate s := by
      simpa [logRate] using hτd'.log hτpos.ne'
    let profRate : Space r := fun j =>
      ((N.profiles.clockPower j : ℝ) * prof s j) * logRate
    have hprofD : HasDerivAt prof profRate s := by
      rw [hasDerivAt_pi]
      intro j
      have hτevent : ∀ᶠ t in nhds s, 0 < τ t := by
        have hopen : Set.Ioi (0 : ℝ) ∈ nhds (τ s) := Ioi_mem_nhds hτpos
        exact hτd'.continuousAt.preimage_mem_nhds hopen
      have hprofile_eq : (fun t => prof t j) =ᶠ[nhds s]
          fun t => N.profiles.coefficient j p *
            Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (τ t)) := by
        filter_upwards [hτevent] with t ht
        have hval := Hilbert16.TerminalAnnuli.profiles_value_eq_exp
          N.profiles p (τ t) 1 ht (by norm_num) j
        have hstate : (N.profiles.statePower j : ℝ) = 0 := by
          rw [N.pure_time j]
          norm_num
        rw [hstate] at hval
        simpa [prof] using hval
      have hval : prof s j = N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (τ s)) := by
        have h := Hilbert16.TerminalAnnuli.profiles_value_eq_exp
          N.profiles p (τ s) 1 hτpos (by norm_num) j
        have hstate : (N.profiles.statePower j : ℝ) = 0 := by
          rw [N.pure_time j]
          norm_num
        rw [hstate] at h
        simpa [prof] using h
      have hexp : HasDerivAt (fun t => N.profiles.coefficient j p *
          Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (τ t)))
          (N.profiles.coefficient j p *
            Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (τ s)) *
              ((N.profiles.clockPower j : ℝ) * logRate)) s := by
        convert (hlog.const_mul (N.profiles.clockPower j : ℝ)).exp.const_mul
          (N.profiles.coefficient j p) using 1 <;> ring
      have hj := hexp.congr_of_eventuallyEq hprofile_eq
      have hrateEq : profRate j =
          N.profiles.coefficient j p * Real.exp
            ((N.profiles.clockPower j : ℝ) * Real.log (τ s)) *
              ((N.profiles.clockPower j : ℝ) * logRate) := by
        dsimp [profRate]
        rw [hval]
        ring
      exact hj.congr_deriv hrateEq.symm
    let qRate : Space (k + r + 1) :=
      Fin.append (Fin.append (fun _ : Fin k => (0 : ℝ)) profRate)
        (fun _ : Fin 1 => (0 : ℝ))
    have hqD : HasDerivAt q qRate s := by
      rw [hasDerivAt_pi]
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simpa [q, qRate, mkArg, Fin.append_left, Fin.append_right] using
            (hasDerivAt_const s (N.factor.ordinary p i))
        · simpa [q, qRate, mkArg, Fin.append_left, Fin.append_right] using
            (hasDerivAt_pi.mp hprofD j)
      · simpa [q, qRate, mkArg, Fin.append_left, Fin.append_right] using
          (hasDerivAt_const s (0 : ℝ))
    have hR : HasFDerivAt R
        (Complex.reCLM ∘L
          (fderiv ℂ L.bbar (complexify (q s))).restrictScalars ℝ ∘L
            Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)) (q s) := by
      have hB : AnalyticAt ℂ L.bbar (complexify (q s)) := L.bbar_analytic _ hbase
      have hB' : HasFDerivAt L.bbar (fderiv ℂ L.bbar (complexify (q s)))
          (complexify (q s)) := hB.differentiableAt.hasFDerivAt
      have hBr := hB'.restrictScalars (𝕜 := ℝ)
      have hC' : HasFDerivAt (Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1))
          (Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)) (q s) :=
        (Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)).hasFDerivAt
      have hC : HasFDerivAt (fun y : Space (k + r + 1) => complexify y)
          (Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)) (q s) := by
        apply hC'.congr_of_eventuallyEq
        exact Filter.Eventually.of_forall fun y =>
          (Hilbert16.TerminalAnnuli.complexifyLinear_apply y).symm
      dsimp [R]
      exact (Complex.reCLM.hasFDerivAt.comp (q s) (hBr.comp (q s) hC))
    have hchain := hR.comp_hasDerivAt s hqD
    have hchain_eq : deriv (fun t => R (q t)) s =
        ((fderiv ℂ L.bbar (complexify (q s))) (complexify qRate)).re := by
      calc
        deriv (fun t => R (q t)) s =
            (Complex.reCLM ∘L
              (fderiv ℂ L.bbar (complexify (q s))).restrictScalars ℝ ∘L
                Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)) qRate := hchain.deriv
        _ = ((fderiv ℂ L.bbar (complexify (q s))) (complexify qRate)).re := by
          simp [ContinuousLinearMap.comp_apply,
            Hilbert16.TerminalAnnuli.complexifyLinear_apply]
    have hargProf : argProfC (complexify (q s)) = complexify (prof s) := by
      rw [argProfC_complexify]
      exact congrArg complexify (hqProf s)
    have hEuler : (rateEuler (N.profiles.clockPower) L.bbar (complexify (q s))).re =
        ∑ j, (N.profiles.clockPower j : ℝ) * prof s j *
          (Hilbert16.AdditivePrimitives.coordDeriv
            (Fin.castAdd 1 (Fin.natAdd (N.factor.ordinaryCount) j)) L.bbar
            (complexify (q s))).re := by
      simp [rateEuler, hargProf, Hilbert16.AdditivePrimitives.coordDeriv,
        complexify, Complex.mul_re, mul_assoc]
    have hEuler0 : (rateEuler (N.profiles.clockPower) L.bbar (complexify (q s))).re = 0 := by
      exact congrArg Complex.re (L.bbar_euler (complexify (q s)) hbase)
    have hqRateOrd (i : Fin k) :
        qRate (Fin.castAdd 1 (Fin.castAdd r i)) = 0 := by
      simp [qRate, Fin.append_left, Fin.append_right]
    have hqRateProf (j : Fin r) :
        qRate (Fin.castAdd 1 (Fin.natAdd k j)) = profRate j := by
      simp [qRate, Fin.append_left, Fin.append_right]
    have hqRateState : qRate (Fin.natAdd (k + r) (0 : Fin 1)) = 0 := by
      simp [qRate, Fin.append_left, Fin.append_right]
    dsimp [k, r] at hqRateOrd hqRateProf hqRateState
    have hchain_zero : deriv (fun t => R (q t)) s = 0 := by
      rw [hchain_eq, Hilbert16.AdditivePrimitives.fderiv_apply_eq_sum,
        Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [complexify, hqRateOrd, hqRateProf, hqRateState,
        zero_mul, Finset.sum_const_zero, Fin.sum_univ_one, zero_add, add_zero]
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub,
        sub_self, Finset.sum_const_zero, Fin.sum_univ_one, zero_add, add_zero]
      calc
        (∑ j : Fin r,
            profRate j *
              (Hilbert16.AdditivePrimitives.coordDeriv
                (Fin.castAdd 1 (Fin.natAdd k j)) L.bbar (complexify (q s))).re) =
            (∑ j : Fin r,
              (N.profiles.clockPower j : ℝ) * prof s j *
                (Hilbert16.AdditivePrimitives.coordDeriv
                  (Fin.castAdd 1 (Fin.natAdd k j)) L.bbar (complexify (q s))).re) * logRate := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [profRate]
          ring
        _ = 0 := by rw [← hEuler, hEuler0]; ring
    have hchain_zero' :
        (Complex.reCLM ∘L
          (fderiv ℂ L.bbar (complexify (q s))).restrictScalars ℝ ∘L
            Hilbert16.TerminalAnnuli.complexifyLinear (k + r + 1)) qRate = 0 := by
      rw [← hchain.deriv]
      exact hchain_zero
    have hcanon : HasDerivAt (fun t => R (q t)) 0 s := hchain.congr_deriv hchain_zero'
    have hderiv : HasDerivAt (fun t => L.rBbar (actual t)) 0 s :=
      hcanon.congr_of_eventuallyEq (Filter.Eventually.of_forall hread)
    exact hderiv
  have hcont : ContinuousOn (fun t => L.rBbar (actual t)) (Icc start finish) := by
    intro t ht
    exact (hderivAll t ht).continuousAt.continuousWithinAt
  have hderivZero : ∀ t ∈ Ico start finish,
      HasDerivWithinAt (fun t => L.rBbar (actual t)) 0 (Ici t) t := by
    intro t ht
    exact (hderivAll t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  intro s hs
  exact constant_of_has_deriv_right_zero hcont hderivZero s hs

end ZeroLinearization

end Hilbert16.BoxKernels
