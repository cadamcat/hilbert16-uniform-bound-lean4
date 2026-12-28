import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.AnnularDiagonal
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Real readings of residual data: `read_analytic`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC mkArg mkArgC)

variable {k r : ℕ}
variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k} {ρ₁ ρ₃ M C : ℝ}

private lemma norm_coord_sub_center_lt {ω₀ : Space k} {ρ₁ : ℝ} {y : Space (k + r)}
    (hy : y ∈ ball (readCenter (r := r) ω₀) ρ₁) :
    (∀ l : Fin k, ‖y (Fin.castAdd r l) - ω₀ l‖ < ρ₁) ∧
    (∀ j : Fin r, ‖y (Fin.natAdd k j)‖ < ρ₁) := by
  have hydist : ‖y - readCenter (r := r) ω₀‖ < ρ₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  constructor
  · intro l
    have hle := norm_le_pi_norm (y - readCenter (r := r) ω₀) (Fin.castAdd r l)
    have heq : (y - readCenter (r := r) ω₀) (Fin.castAdd r l) = y (Fin.castAdd r l) - ω₀ l := by
      simp [readCenter, Fin.append_left]
    rw [heq] at hle
    exact lt_of_le_of_lt hle hydist
  · intro j
    have hle := norm_le_pi_norm (y - readCenter (r := r) ω₀) (Fin.natAdd k j)
    have heq : (y - readCenter (r := r) ω₀) (Fin.natAdd k j) = y (Fin.natAdd k j) := by
      simp [readCenter, Fin.append_right]
    rw [heq] at hle
    exact lt_of_le_of_lt hle hydist

private lemma readArgC_mem_baseBoxC {ω₀ : Space k} {ρ₁ : ℝ} {y : Space (k + r)}
    (hy : y ∈ ball (readCenter (r := r) ω₀) ρ₁) :
    readArgC y ∈ baseBoxC (complexify ω₀) ρ₁ := by
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _)
    (show ‖y - readCenter (r := r) ω₀‖ < ρ₁ from by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  obtain ⟨hl, hj⟩ := norm_coord_sub_center_lt hy
  refine ⟨?_, ?_⟩
  · have heq : argOrdC (readArgC y) - complexify ω₀ =
        complexify (fun l => y (Fin.castAdd r l) - ω₀ l) := by
      ext l
      simp [readArgC, argOrdC, mkArg, complexify]
    rw [heq, Hilbert16.TerminalAnnuli.norm_complexify, pi_norm_lt_iff hρ₁]
    intro l
    exact hl l
  · have heq : argProfC (readArgC y) = complexify (fun j => y (Fin.natAdd k j)) := by
      ext j
      simp [readArgC, argProfC, mkArg, complexify]
    rw [heq, Hilbert16.TerminalAnnuli.norm_complexify, pi_norm_lt_iff hρ₁]
    intro j
    exact hj j

private lemma zeroProfA_readArgC_mem_baseBoxC {ω₀ : Space k} {ρ₁ : ℝ} {y : Space (k + r)}
    (hy : y ∈ ball (readCenter (r := r) ω₀) ρ₁) :
    zeroProfA (readArgC y) ∈ baseBoxC (complexify ω₀) ρ₁ := by
  have hmem := readArgC_mem_baseBoxC hy
  have hρ₁ : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg _)
    (show ‖y - readCenter (r := r) ω₀‖ < ρ₁ from by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  exact zeroProfA_mem hρ₁ hmem

private lemma half_le_re_of_norm_sub_one_le {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 2) : 1 / 2 ≤ z.re := by
  have h1 : 1 - z.re = (1 - z).re := by simp
  have h2 : (1 - z).re ≤ ‖(1 - z : ℂ)‖ := Complex.re_le_norm (1 - z)
  rw [norm_sub_rev] at h2
  linarith

private def readArgCLM (k r : ℕ) : Space (k + r) →L[ℝ] ComplexSpace (k + r + 1) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (fun m => Complex.ofRealCLM.comp (ContinuousLinearMap.proj m))
      (fun _ => 0)
      i

private lemma readArgCLM_apply (y : Space (k + r)) :
    readArgCLM k r y = readArgC y := by
  ext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [readArgCLM, readArgC, mkArg, complexify]
    · simp [readArgCLM, readArgC, mkArg, complexify]
  · simp [readArgCLM, readArgC, mkArg, complexify]

private def readZeroProfCLM (k r : ℕ) : Space (k + r) →L[ℝ] ComplexSpace (k + r + 1) :=
  ContinuousLinearMap.pi fun i =>
    Fin.addCases
      (fun m =>
        Fin.addCases
          (fun l => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd r l)))
          (fun _ => 0)
          m)
      (fun _ => 0)
      i

private lemma readZeroProfCLM_apply (y : Space (k + r)) :
    readZeroProfCLM k r y = zeroProfA (readArgC y) := by
  ext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [readZeroProfCLM, zeroProfA, readArgC, argOrdC, mkArg, mkArgC, complexify]
    · simp [readZeroProfCLM, zeroProfA, readArgC, mkArg, mkArgC, complexify]
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    have hlast : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) := rfl
    simp [readZeroProfCLM, zeroProfA, readArgC, mkArg, mkArgC, complexify, hlast, Fin.append_right]

private lemma analyticAt_re_comp_readArgC (H : ComplexSpace (k + r + 1) → ℂ)
    {U : Set (ComplexSpace (k + r + 1))} (hH : AnalyticOnNhd ℂ H U)
    {y : Space (k + r)} (hy : readArgC y ∈ U) :
    AnalyticAt ℝ (fun x : Space (k + r) => (H (readArgC x)).re) y := by
  have hH' : AnalyticAt ℝ (H ∘ readArgCLM k r) y :=
    ((hH _ (by rwa [readArgCLM_apply])).restrictScalars).comp
      ((readArgCLM k r).analyticAt y)
  have heq : H ∘ readArgCLM k r = (fun x => H (readArgC x)) := by
    funext x
    simp only [Function.comp_apply, readArgCLM_apply]
  rw [heq] at hH'
  exact (Complex.reCLM.analyticAt _).comp hH'

private lemma analyticAt_re_comp_readZeroProf (H : ComplexSpace (k + r + 1) → ℂ)
    {U : Set (ComplexSpace (k + r + 1))} (hH : AnalyticOnNhd ℂ H U)
    {y : Space (k + r)} (hy : zeroProfA (readArgC y) ∈ U) :
    AnalyticAt ℝ (fun x : Space (k + r) => (H (zeroProfA (readArgC x))).re) y := by
  have hH' : AnalyticAt ℝ (H ∘ readZeroProfCLM k r) y :=
    ((hH _ (by rwa [readZeroProfCLM_apply])).restrictScalars).comp
      ((readZeroProfCLM k r).analyticAt y)
  have heq : H ∘ readZeroProfCLM k r = (fun x => H (zeroProfA (readArgC x))) := by
    funext x
    simp only [Function.comp_apply, readZeroProfCLM_apply]
  rw [heq] at hH'
  exact (Complex.reCLM.analyticAt _).comp hH'

private lemma analyticAt_shPowRe (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C)
    (c : ℚ) {y : Space (k + r)} (hy : y ∈ ball (readCenter (r := r) ω₀) ρ₁) :
    AnalyticAt ℝ (Rd.shPowRe c) y := by
  have hmem : readArgC y ∈ baseBoxC (complexify ω₀) ρ₁ := readArgC_mem_baseBoxC hy
  have hshift_an : AnalyticAt ℂ Rd.shift (readArgC y) := Rd.shift_analytic _ hmem
  have hconst_an : AnalyticAt ℂ (fun _ : ComplexSpace (k + r + 1) => ((c : ℚ) : ℂ)) (readArgC y) :=
    analyticAt_const
  have hnear := Rd.shift_near _ hmem
  have hre : 1 / 2 ≤ (Rd.shift (readArgC y)).re := half_le_re_of_norm_sub_one_le hnear
  have hslit : Rd.shift (readArgC y) ∈ Complex.slitPlane := Or.inl (by linarith)
  have hpow_an : AnalyticAt ℂ (fun w => Rd.shift w ^ ((c : ℚ) : ℂ)) (readArgCLM k r y) := by
    rw [readArgCLM_apply]
    exact hshift_an.cpow hconst_an hslit
  have hpow_re : AnalyticAt ℝ ((fun w => Rd.shift w ^ ((c : ℚ) : ℂ)) ∘ readArgCLM k r) y :=
    (hpow_an.restrictScalars (𝕜 := ℝ)).comp ((readArgCLM k r).analyticAt y)
  have heq : ((fun w => Rd.shift w ^ ((c : ℚ) : ℂ)) ∘ readArgCLM k r) =
      (fun x => Rd.shift (readArgC x) ^ ((c : ℚ) : ℂ)) := by
    funext x
    simp only [Function.comp_apply, readArgCLM_apply]
  rw [heq] at hpow_re
  exact (Complex.reCLM.analyticAt _).comp hpow_re

/- Proof sketch. For `y ∈ ball (readCenter ω₀) ρ₁` (sup norm): `argOrdC (readArgC y) =
complexify (ordinary block of y)` and `argProfC (readArgC y) = complexify (profile block)`, so
`readArgC y ∈ baseBoxC (complexify ω₀) ρ₁` (`norm_complexify`, `norm_le_pi_norm` on the
`Fin.append` blocks), and `zeroProfA (readArgC y)` too (`zeroProfA_mem`). Each of `pot ∘ zeroProfA`,
`shift`, `rest` is complex analytic on `baseBoxC` (`pot_analytic`, `shift_analytic`,
`rest_analytic`; `zeroProfA` is linear), `readArgC` is real affine-linear (`complexify` of `mkArg`),
so the real parts are real analytic (pattern `analyticAt_re_complexify` in
BoxKernels/SimpleZero/FormProof/Pending/ReadingsAnalytic.lean: restrictScalars, compose,
`Complex.reCLM`). Bounds: `pot (zeroProfA w) = diagInput f b (zeroProfA w)` (`base_eq`) with
`‖diagInput - 1‖ ≤ 1/2` (`diag_near`) and `‖shift - 1‖ ≤ 1/2` (`shift_near`) give real parts
`≥ 1/2`, so `actRe ≥ 1/4`; then `logActRe` is `Real.log` of a positive analytic function
(`analyticAt_log`), and `shift (readArgC y)` lies in the slit plane (positive real part), so
`w ↦ shift w ^ (c : ℂ)` is analytic there (`analyticAt_cpow_const` / `AnalyticAt.cpow`). -/
/-- On the ball of radius `ρ₁` around `(ω₀, 0)` the real readings of residual
data are real analytic and `H₀ h ≥ 1/4`. -/
theorem AnnularResidual.read_analytic (Rd : AnnularResidual f a b (complexify ω₀) ρ₁ ρ₃ M C) :
    (∀ y ∈ ball (readCenter (r := r) ω₀) ρ₁, 1 / 4 ≤ Rd.actRe y) ∧
      AnalyticOnNhd ℝ Rd.actRe (ball (readCenter (r := r) ω₀) ρ₁) ∧
      AnalyticOnNhd ℝ Rd.restRe (ball (readCenter (r := r) ω₀) ρ₁) ∧
      AnalyticOnNhd ℝ Rd.logActRe (ball (readCenter (r := r) ω₀) ρ₁) ∧
      ∀ c : ℚ, AnalyticOnNhd ℝ (Rd.shPowRe c) (ball (readCenter (r := r) ω₀) ρ₁) := by
  have hbound : ∀ y ∈ ball (readCenter (r := r) ω₀) ρ₁, 1 / 4 ≤ Rd.actRe y := by
    intro y hy
    have hmem_arg := readArgC_mem_baseBoxC hy
    have hmem_zero := zeroProfA_readArgC_mem_baseBoxC hy
    have hpot_eq := Rd.base_eq (readArgC y) hmem_arg
    have hdiag := Rd.diag_near _ hmem_zero
    rw [← hpot_eq] at hdiag
    have hpot_re := half_le_re_of_norm_sub_one_le hdiag
    have hsh_re := half_le_re_of_norm_sub_one_le (Rd.shift_near _ hmem_arg)
    unfold AnnularResidual.actRe
    nlinarith
  have hact_an : AnalyticOnNhd ℝ Rd.actRe (ball (readCenter (r := r) ω₀) ρ₁) := by
    intro y hy
    have h1 := analyticAt_re_comp_readZeroProf Rd.pot Rd.pot_analytic
      (zeroProfA_readArgC_mem_baseBoxC hy)
    have h2 := analyticAt_re_comp_readArgC Rd.shift Rd.shift_analytic
      (readArgC_mem_baseBoxC hy)
    change AnalyticAt ℝ (fun x => (Rd.pot (zeroProfA (readArgC x))).re *
      (Rd.shift (readArgC x)).re) y
    exact h1.mul h2
  have hrest_an : AnalyticOnNhd ℝ Rd.restRe (ball (readCenter (r := r) ω₀) ρ₁) := by
    intro y hy
    exact analyticAt_re_comp_readArgC Rd.rest Rd.rest_analytic (readArgC_mem_baseBoxC hy)
  have hlog_an : AnalyticOnNhd ℝ Rd.logActRe (ball (readCenter (r := r) ω₀) ρ₁) := by
    intro y hy
    have hpos : 0 < Rd.actRe y := by linarith [hbound y hy]
    exact (analyticAt_log hpos).comp (hact_an y hy)
  have hshpow_an : ∀ c : ℚ, AnalyticOnNhd ℝ (Rd.shPowRe c) (ball (readCenter (r := r) ω₀) ρ₁) := by
    intro c y hy
    exact analyticAt_shPowRe Rd c hy
  exact ⟨hbound, hact_an, hrest_an, hlog_an, hshpow_an⟩

end Hilbert16.PowerAnnuli
