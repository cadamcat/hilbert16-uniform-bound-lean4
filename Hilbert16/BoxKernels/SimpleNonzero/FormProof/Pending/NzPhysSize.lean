import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Readings
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Additive action readings: `nz_phys_size`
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

private theorem eq_ofReal_re_of_im {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [h])

private theorem complexify_mkArg {k r : ℕ} (ω : Space k) (X : Space r) (z : ℝ) :
    complexify (mkArg ω X z) = mkArgC (complexify ω) (complexify X) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [mkArg, mkArgC, complexify]
  · simp [mkArg, mkArgC, complexify]

private theorem rShift_cpow
    {w : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hsh : Z.shift (complexify w) = (Z.rShift w : ℂ)) (hh : 0 ≤ Z.rShift w) (q : ℚ) :
    Z.shift (complexify w) ^ (q : ℂ) = ((Z.rShift w ^ (q : ℝ) : ℝ) : ℂ) := by
  rw [hsh, Complex.ofReal_cpow hh, Complex.ofReal_ratCast]

/-- Real readings of the shift, the base value and the resonant part at a
realized argument of the branch. -/
private theorem nz_phys_readings {x : Space (a + 2)} (hx : x ∈ L.brSupp) :
    let q := boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)
    let W := complexify q
    W ∈ baseBoxC (complexify ω₀) ρ₁ ∧
      0 < (P.coordinate x).1 ∧
      Z.shift W = (Z.rShift q : ℂ) ∧
      Z.rest W = (Z.rRest q : ℂ) ∧
      Z.pot (zeroProfC W) = (Z.rBase q : ℂ) ∧
      0 < Z.rShift q := by
  intro q W
  have hreg : x ∈ P.region := hx.1
  have htube : q ∈ L.tube (3 * ρ₁ / 4) := hx.2
  obtain ⟨hωt, hXt, -⟩ := htube
  have hprofRad : ZeroLinearization.profRad ρ₁ ρ₂ C₁ ≤ ρ₁ / 2 := min_le_left _ _
  have hρ₁ : 0 < ρ₁ := by
    have := norm_nonneg (argProf q)
    linarith [hXt.trans_le hprofRad]
  have hω' : ‖argOrd q - ω₀‖ < ρ₁ := by linarith [hωt]
  have hX' : ‖argProf q‖ < ρ₁ := hXt.trans_le (hprofRad.trans (by linarith))
  have hW : W ∈ baseBoxC (complexify ω₀) ρ₁ :=
    ZeroLinearization.complexify_mem_baseBoxC hω' hX'
  have hshR : Z.shift W = (Z.rShift q : ℂ) := eq_ofReal_re_of_im (Z.shift_real q hW)
  have hRR : Z.rest W = (Z.rRest q : ℂ) := eq_ofReal_re_of_im (Z.rest_real q hW)
  have hzero :
      (0 : ComplexSpace N.profiles.count) = complexify (0 : Space N.profiles.count) := by
    funext j
    simp [complexify]
  have hlast : W (Fin.last _) = (q (Fin.last _) : ℂ) := rfl
  have hzp : zeroProfC W = complexify (mkArg (argOrd q) 0 (q (Fin.last _))) := by
    rw [complexify_mkArg, zeroProfC, argOrdC_complexify, hzero, hlast]
  have hbaseR : Z.pot (zeroProfC W) = (Z.rBase q : ℂ) := by
    refine eq_ofReal_re_of_im ?_
    have hm := zeroProfC_mem hρ₁ hW
    rw [hzp] at hm ⊢
    exact Z.pot_real _ hm
  have hh1 : |Z.rShift q - 1| ≤ 1 / 2 := by
    have := Z.shift_near W hW
    rw [hshR, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  have hhpos : 0 < Z.rShift q := by linarith [(abs_le.mp hh1).1]
  have hτpos : 0 < (P.coordinate x).1 := P.positive_clock x hreg
  exact ⟨hW, hτpos, hshR, hRR, hbaseR, hhpos⟩

/-
Proof sketch:
For `x ∈ L.brSupp` with `w = boxArg N p (P.coordinate x)`, `W = complexify w ∈ baseBoxC`
(as in `brPhys_size`; realized profiles have sup norm `< ε`, `realized_prof_norm`, and
`ε < ρ₁/2`). Profiles: `X_j = b_j τ^{r_j}` (`ScalarProfiles.value`, `Real.one_rpow`), and with
`h = rShift w > 0` real (`Z.shift_real`, `Z.shift_near`), `b_j (τ h)^{r_j} = X_j h^{r_j}`
(`Real.mul_rpow`), which is the real part (indeed the value) of `shiftProf rt Z.shift W j`
(`Complex.ofReal_cpow`); so its absolute value is `≤ C₂ ‖X‖ < C₂ ε` (`Z.prof_size`).
Ratio: likewise the displayed real quotient is `ratioC λ Z.pot Z.rest Z.shift W`
(`Z.pot_real` at the real point `zeroProfC W`, `Z.rest_real`), bounded by `Z.ratio_size`.
-/
/-- The realized slow profiles `Y_j = b_j (τ h)^{r_j}` and the realized ratio
`R / (λ H₀ h^λ)` of the branch are below `C₂ ε`. -/
theorem nz_phys_size (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    (∀ x ∈ L.brSupp, ∀ j,
      |N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
        ((P.coordinate x).1 * Z.rShift (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))) ^
          (N.profiles.clockPower j : ℝ)| ≤ C₂ * ε) ∧
    ∀ x ∈ L.brSupp,
      |Z.rRest (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) /
        (N.clockPower * Z.rBase (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) *
          Z.rShift (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x)) ^
            (N.clockPower : ℝ))| ≤ C₂ * ε := by
  have _ := hε
  have _ := hε₁
  have _ := hC₁
  rcases hsimple with ⟨_root, hroot, _⟩
  have hC₂pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂
  constructor
  · intro x hx j
    obtain ⟨_, _, hnear, _, _⟩ := hroot x hx.1
    have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hnear
    let p : Space a := fun i => x (Fin.castAdd 2 i)
    let q := boxArg N p (P.coordinate x)
    let W := complexify q
    obtain ⟨hW, hτpos, hshR, _, _, hhpos⟩ := nz_phys_readings Z hx
    have hX : ‖argProf q‖ < ε := realized_prof_norm (N := N) hx.1 hεpos
    have hcp := rShift_cpow Z hshR hhpos.le (N.profiles.clockPower j)
    have hY : shiftProf N.profiles.clockPower Z.shift W j =
        ((N.profiles.coefficient j p *
            ((P.coordinate x).1 * Z.rShift q) ^ (N.profiles.clockPower j : ℝ) : ℝ) : ℂ) := by
      have hXCj : argProfC W j = (argProf q j : ℂ) := by
        rw [argProfC_complexify]
        rfl
      have hval : argProf q j = N.profiles.coefficient j p *
          (P.coordinate x).1 ^ (N.profiles.clockPower j : ℝ) := by
        have e : argProf q j = N.profiles.value p (P.coordinate x).1 1 j := by
          simp [argProf, q, p, boxArg, ScalarFactor.arguments]
        rw [e]
        simp [ScalarProfiles.value, Real.one_rpow, Real.rpow_eq_pow]
      rw [shiftProf, hXCj, hval, hcp, ← Complex.ofReal_mul]
      congr 1
      rw [mul_assoc, ← Real.mul_rpow hτpos.le hhpos.le]
    refine le_of_lt ?_
    calc
      |N.profiles.coefficient j p *
          ((P.coordinate x).1 * Z.rShift q) ^ (N.profiles.clockPower j : ℝ)|
          = ‖shiftProf N.profiles.clockPower Z.shift W j‖ := by
            rw [hY, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖shiftProf N.profiles.clockPower Z.shift W‖ := norm_le_pi_norm _ _
      _ ≤ C₂ * ‖argProfC W‖ := Z.prof_size W hW
      _ = C₂ * ‖argProf q‖ := by
            rw [argProfC_complexify, norm_complexify]
      _ < C₂ * ε := mul_lt_mul_of_pos_left hX hC₂pos
  · intro x hx
    obtain ⟨_, _, hnear, _, _⟩ := hroot x hx.1
    have hεpos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hnear
    let p : Space a := fun i => x (Fin.castAdd 2 i)
    let q := boxArg N p (P.coordinate x)
    let W := complexify q
    obtain ⟨hW, _, hshR, hRR, hbaseR, hhpos⟩ := nz_phys_readings Z hx
    have hX : ‖argProf q‖ < ε := realized_prof_norm (N := N) hx.1 hεpos
    have hcp := rShift_cpow Z hshR hhpos.le N.clockPower
    have hquot : ratioC N.clockPower Z.pot Z.rest Z.shift W =
        Complex.ofReal (Z.rRest q / (N.clockPower * Z.rBase q *
          Z.rShift q ^ (N.clockPower : ℝ))) := by
      rw [ratioC, hRR, hbaseR, hcp, ← Complex.ofReal_ratCast N.clockPower,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    refine le_of_lt ?_
    calc
      |Z.rRest q / (N.clockPower * Z.rBase q * Z.rShift q ^ (N.clockPower : ℝ))|
          = ‖ratioC N.clockPower Z.pot Z.rest Z.shift W‖ := by
            rw [hquot, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C₂ * ‖argProfC W‖ := Z.ratio_size W hW
      _ = C₂ * ‖argProf q‖ := by
            rw [argProfC_complexify, norm_complexify]
      _ < C₂ * ε := mul_lt_mul_of_pos_left hX hC₂pos

end NonzeroLinearization

end Hilbert16.BoxKernels
