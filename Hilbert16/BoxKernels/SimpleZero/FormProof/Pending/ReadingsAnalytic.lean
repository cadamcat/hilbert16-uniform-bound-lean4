import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Branch readings: `readings_analytic`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

private theorem analyticAt_re_complexify {n : ℕ} (H : ComplexSpace n → ℂ)
    {U : Set (ComplexSpace n)} (hH : AnalyticOnNhd ℂ H U)
    {a : Space n} (ha : complexify a ∈ U) :
    AnalyticAt ℝ (fun x : Space n => (H (complexify x)).re) a := by
  have hH' : AnalyticAt ℝ (H ∘ Hilbert16.TerminalAnnuli.complexifyLinear n) a :=
    ((hH _ ha).restrictScalars).comp
      ((Hilbert16.TerminalAnnuli.complexifyLinear n).analyticAt a)
  have heq : H ∘ Hilbert16.TerminalAnnuli.complexifyLinear n =
      (fun x : Space n => H (complexify x)) := by
    funext x
    simp only [Function.comp_apply, Hilbert16.TerminalAnnuli.complexifyLinear_apply]
  rw [heq] at hH'
  exact (Complex.reCLM.analyticAt _).comp hH'

/-
Proof sketch:
For `w ∈ tube (7ρ₁/8)`: `complexify w ∈ baseBoxC (complexify ω₀) ρ₁`
(`complexify_mem_baseBoxC`), and `‖complexify w (last) - L.root (complexify w)‖ < ρ₂`
because the root is real (`root_real`) and `|w last - rRoot w| < ρ₂/2`.
Apply `analyticAt_re_comp` (UniformCauchyBounds.lean) to `L.bbar`, `L.pot`
(`bbar_analytic`, `pot_analytic` on `baseBoxC`) and to `L.lin` (`lin_analytic` on the tube).
-/
/-- The real readings are analytic on the reading domain. -/
theorem readings_analytic (hC₁ : 1 ≤ C₁) (hρ₁ : 0 < ρ₁) :
    AnalyticOnNhd ℝ L.rBbar (L.tube (7 * ρ₁ / 8)) ∧ AnalyticOnNhd ℝ L.rPot (L.tube (7 * ρ₁ / 8)) ∧
      AnalyticOnNhd ℝ L.rLin (L.tube (7 * ρ₁ / 8)) := by
  have hmem : ∀ w ∈ L.tube (7 * ρ₁ / 8),
      complexify w ∈ baseBoxC (complexify ω₀) ρ₁ ∧
        ‖complexify w (Fin.last _) - L.root (complexify w)‖ < ρ₂ := by
    intro w hw
    rcases hw with ⟨hω, hX, hz⟩
    have hρ₂ : 0 < ρ₂ := by
      have habs : 0 ≤ |w (Fin.last _) - L.rRoot w| := abs_nonneg _
      linarith
    have hω' : ‖argOrd w - ω₀‖ < ρ₁ := by
      calc
        ‖argOrd w - ω₀‖ < 7 * ρ₁ / 8 := hω
        _ ≤ ρ₁ := by nlinarith [hρ₁]
    have hX' : ‖argProf w‖ < ρ₁ := by
      calc
        ‖argProf w‖ < profRad ρ₁ ρ₂ C₁ := hX
        _ ≤ ρ₁ / 2 := min_le_left _ _
        _ < ρ₁ := by linarith
    have hbox : complexify w ∈ baseBoxC (complexify ω₀) ρ₁ :=
      complexify_mem_baseBoxC hω' hX'
    refine ⟨hbox, ?_⟩
    have hroot_im : (L.root (complexify w)).im = 0 := L.root_real w hbox
    have hdiff : complexify w (Fin.last _) - L.root (complexify w) =
        ((w (Fin.last _) - L.rRoot w : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [complexify, rRoot, hroot_im]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    change AnalyticAt ℝ (fun x : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      (L.bbar (complexify x)).re) w
    exact analyticAt_re_complexify L.bbar L.bbar_analytic (hmem w hw).1
  · intro w hw
    change AnalyticAt ℝ (fun x : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      (L.pot (complexify x)).re) w
    exact analyticAt_re_complexify L.pot L.pot_analytic (hmem w hw).1
  · intro w hw
    change AnalyticAt ℝ (fun x : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      (L.lin (complexify x)).re) w
    exact analyticAt_re_complexify L.lin L.lin_analytic (hmem w hw)

end ZeroLinearization

end Hilbert16.BoxKernels
