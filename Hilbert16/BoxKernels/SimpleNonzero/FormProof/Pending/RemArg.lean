import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchDynamics
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Additive action readings: `nz_remA_arg`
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
Put `w = boxArg N p y`, `W = complexify w`. `x ∈ L.brSupp` gives `W ∈ baseBoxC (complexify ω₀) ρ₁`
(tube radius `3ρ₁/4`, profile radius `≤ ρ₁/2`, `complexify_mem_baseBoxC`). Then
`Z.shift W = (h : ℂ)` with `h = Z.rShift w`, `1/2 ≤ h` (`Z.shift_real`, `Z.shift_near`),
`Z.rest W = (Z.rRest w : ℂ)`, and `Z.pot (zeroProfC W) = (Z.rBase w : ℂ)` (`Z.pot_real` at the real
point `mkArg (argOrd w) 0 (w last)`, whose complexification is `zeroProfC W`, `complexify_mkArg`).
Coordinates (`complexify_mkArg`, `Fin.snoc` cases via `Fin.lastCases`): ordinary block
`argOrdC_complexify`, `boxArg_ord`; profile `j`: `argProfC W j = (X_j : ℂ)` with
`X_j = b_j τ^{r_j}` (`ScalarProfiles.value`, `Real.one_rpow`), and
`(X_j : ℂ) * (h : ℂ) ^ (r_j : ℂ) = ((b_j * (τ h)^{r_j} : ℝ) : ℂ)` (`Complex.ofReal_cpow`,
`Real.mul_rpow`, `0 < τ` by `P.positive_clock`); last profile slot: the ratio, by
`Complex.ofReal_cpow` and `push_cast`; state slot: `v`.
-/
/-- At a realized point of the branch, the complexified real remainder
argument `(ω, (b_j (τ h)^{r_j})_j, R / (λ H₀ h^λ), v)` is the complex
remainder argument of the additive action data. -/
theorem nz_remA_arg (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) {x : Space (a + 2)} (hx : x ∈ L.brSupp)
    (v : ℝ) :
    let p := fun i => x (Fin.castAdd 2 i)
    let w := boxArg N p (P.coordinate x)
    complexify (mkArg (N.factor.ordinary p)
        (Fin.snoc (fun j => N.profiles.coefficient j p *
            ((P.coordinate x).1 * Z.rShift w) ^ (N.profiles.clockPower j : ℝ))
          (Z.rRest w / (N.clockPower * Z.rBase w * Z.rShift w ^ (N.clockPower : ℝ)))) v) =
      mkArgC (argOrdC (complexify w))
        (Fin.snoc (shiftProf N.profiles.clockPower Z.shift (complexify w))
          (ratioC N.clockPower Z.pot Z.rest Z.shift (complexify w))) (v : ℂ) := by
  intro p w
  have _ := hε₁
  have _ := hC₁
  set W := complexify w with hWdef
  have hreg : x ∈ P.region := hx.1
  have htube : w ∈ L.tube (3 * ρ₁ / 4) := hx.2
  obtain ⟨hωt, hXt, -⟩ := htube
  have hprofRad : ZeroLinearization.profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
  have hρ₁ : 0 < ρ₁ := by
    have := norm_nonneg (argProf w)
    linarith [hXt.trans_le hprofRad]
  have hω' : ‖argOrd w - ω₀‖ < ρ₁ := by linarith [hωt]
  have hX' : ‖argProf w‖ < ρ₁ := hXt.trans_le (hprofRad.trans (by linarith))
  have hW : W ∈ baseBoxC (complexify ω₀) ρ₁ := ZeroLinearization.complexify_mem_baseBoxC hω' hX'
  have hshR : Z.shift W = (Z.rShift w : ℂ) := eq_ofReal_re_of_im (Z.shift_real w hW)
  have hRR : Z.rest W = (Z.rRest w : ℂ) := eq_ofReal_re_of_im (Z.rest_real w hW)
  have hzp : zeroProfC W = complexify (mkArg (argOrd w) 0 (w (Fin.last _))) := by
    rw [complexify_mkArg, zeroProfC, hWdef, argOrdC_complexify]
    congr 1
  have hbaseR : Z.pot (zeroProfC W) = (Z.rBase w : ℂ) := by
    refine eq_ofReal_re_of_im ?_
    have hm := zeroProfC_mem hρ₁ hW
    rw [hzp] at hm ⊢
    exact Z.pot_real _ hm
  have hh1 : |Z.rShift w - 1| ≤ 1 / 2 := by
    have := Z.shift_near W hW
    rw [hshR, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  have hhpos : 0 < Z.rShift w := by linarith [(abs_le.mp hh1).1]
  have hτpos : 0 < (P.coordinate x).1 := P.positive_clock x hreg
  have hcp : (Z.shift W) ^ ((N.clockPower : ℚ) : ℂ) =
      ((Z.rShift w ^ (N.clockPower : ℝ) : ℝ) : ℂ) := by
    rw [hshR, Complex.ofReal_cpow hhpos.le, Complex.ofReal_ratCast]
  have hcp_j : ∀ j, (Z.shift W) ^ ((N.profiles.clockPower j : ℚ) : ℂ) =
      ((Z.rShift w ^ (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) := by
    intro j
    rw [hshR, Complex.ofReal_cpow hhpos.le, Complex.ofReal_ratCast]
  have hprof_eq :
      complexify (Fin.snoc (fun j => N.profiles.coefficient j p *
          ((P.coordinate x).1 * Z.rShift w) ^ (N.profiles.clockPower j : ℝ))
        (Z.rRest w / (N.clockPower * Z.rBase w * Z.rShift w ^ (N.clockPower : ℝ)))) =
      Fin.snoc (shiftProf N.profiles.clockPower Z.shift W)
        (ratioC N.clockPower Z.pot Z.rest Z.shift W) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [complexify, Fin.snoc_last, ratioC, hRR, hbaseR, hcp]
      push_cast
      rfl
    · simp only [complexify, Fin.snoc_castSucc, shiftProf, hcp_j]
      have hXCj : argProfC W j = (argProf w j : ℂ) := by
        rw [hWdef, argProfC_complexify]; rfl
      have hval : argProf w j = N.profiles.coefficient j p *
          (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) := by
        have e : argProf w j = N.profiles.value p (P.coordinate x).1 1 j := by
          simp [argProf, w, boxArg, ScalarFactor.arguments]
        rw [e]
        simp [ScalarProfiles.value, Real.one_rpow, Real.rpow_eq_pow]
      rw [hXCj, hval, ← Complex.ofReal_mul]
      congr 1
      rw [mul_assoc, ← Real.mul_rpow hτpos.le hhpos.le]
  rw [complexify_mkArg, hprof_eq, argOrdC_complexify, boxArg_ord]

end NonzeroLinearization

end Hilbert16.BoxKernels

