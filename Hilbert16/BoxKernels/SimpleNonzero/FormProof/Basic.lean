import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Restriction of linearized data and the base value of the potential

Linearized data on a base box restrict to every smaller base box. At zero
profiles the rate Euler operator vanishes, so a resonant part vanishing at
zero profiles gives `λ H(ω, 0) = b(ω, 0)`.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

variable {k r : ℕ}

theorem baseBoxC_mono {ω₀ : ComplexSpace k} {s t : ℝ} (h : s ≤ t) :
    baseBoxC (r := r) ω₀ s ⊆ baseBoxC ω₀ t :=
  fun _ hw => ⟨hw.1.trans_le h, hw.2.trans_le h⟩

/-- Linearized data restricted to a smaller base box. -/
def ZeroLinearization.restrict {g : ComplexSpace (k + r + 1) → ℂ} {rt : Fin r → ℚ}
    {ω₀ : ComplexSpace k} {ζ₀ : ℂ} {ρ₁ ρ₂ M₁ C₁ : ℝ}
    (L : ZeroLinearization g rt ω₀ ζ₀ ρ₁ ρ₂ M₁ C₁) {ρ : ℝ} (h : ρ ≤ ρ₁) :
    ZeroLinearization g rt ω₀ ζ₀ ρ ρ₂ M₁ C₁ where
  root := L.root
  root_read := L.root_read
  root_analytic := fun w hw => L.root_analytic w (baseBoxC_mono h hw)
  root_eq := fun w hw => L.root_eq w (baseBoxC_mono h hw)
  root_near := fun w hw => L.root_near w (baseBoxC_mono h hw)
  root_unique := fun w hw => L.root_unique w (baseBoxC_mono h hw)
  bbar := L.bbar
  pot := L.pot
  bbar_read := L.bbar_read
  pot_read := L.pot_read
  bbar_analytic := fun w hw => L.bbar_analytic w (baseBoxC_mono h hw)
  pot_analytic := fun w hw => L.pot_analytic w (baseBoxC_mono h hw)
  bbar_ne := fun w hw => L.bbar_ne w (baseBoxC_mono h hw)
  bbar_euler := fun w hw => L.bbar_euler w (baseBoxC_mono h hw)
  pot_euler := fun w hw => L.pot_euler w (baseBoxC_mono h hw)
  lin := L.lin
  lin_analytic := fun w hw => L.lin_analytic w ⟨baseBoxC_mono h hw.1, hw.2⟩
  lin_eq := fun w hw => L.lin_eq w (baseBoxC_mono h hw)
  lin_regular := fun w hw => L.lin_regular w (baseBoxC_mono h hw)
  lin_size := fun w hw => L.lin_size w (baseBoxC_mono h hw)
  prof_size := fun w hw => L.prof_size w (baseBoxC_mono h hw)
  rem := L.rem
  rem_bound := L.rem_bound
  rem_room := fun w hw => L.rem_room ⟨⟨hw.1.1.trans_le h, hw.1.2.1.trans_le h,
    hw.1.2.2.trans_le h⟩, hw.2⟩
  rem_zero := L.rem_zero
  rem_eq := fun w hw => L.rem_eq w (baseBoxC_mono h hw)
  root_real := fun x hx => L.root_real x (baseBoxC_mono h hx)
  bbar_real := fun x hx => L.bbar_real x (baseBoxC_mono h hx)
  pot_real := fun x hx => L.pot_real x (baseBoxC_mono h hx)
  lin_real := fun x hx => L.lin_real x (baseBoxC_mono h hx)

theorem argOrdC_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argOrdC (mkArgC ω X z) = ω := by
  funext i; simp [argOrdC, mkArgC]

theorem argProfC_mkArgC (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    argProfC (mkArgC ω X z) = X := by
  funext i; simp [argProfC, mkArgC]

theorem zeroProfC_mem {ω₀ : ComplexSpace k} {ρ : ℝ} (hρ : 0 < ρ) {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ baseBoxC ω₀ ρ) : zeroProfC w ∈ baseBoxC ω₀ ρ := by
  refine ⟨?_, ?_⟩
  · rw [zeroProfC, argOrdC_mkArgC]; exact hw.1
  · rw [zeroProfC, argProfC_mkArgC, norm_zero]; exact hρ

/-- The rate Euler operator vanishes at zero profiles. -/
theorem rateEuler_zeroProfC (rt : Fin r → ℚ) (F : ComplexSpace (k + r + 1) → ℂ)
    (w : ComplexSpace (k + r + 1)) : rateEuler rt F (zeroProfC w) = 0 := by
  unfold rateEuler
  refine Finset.sum_eq_zero fun j _ => ?_
  have : argProfC (zeroProfC w) j = 0 := by rw [zeroProfC, argProfC_mkArgC]; rfl
  rw [this, mul_zero, zero_mul]

/-- `λ H(ω, 0) = b(ω, 0)` when `(λ + D_r) H + R = b` and `R` vanishes at zero
profiles. -/
theorem pot_base_eq {rt : Fin r → ℚ} {lam : ℚ} {ω₀ : ComplexSpace k} {ρ Kh : ℝ} (hρ : 0 < ρ)
    {pot rest b : ComplexSpace (k + r + 1) → ℂ}
    (heq : ∀ w ∈ baseBoxC ω₀ ρ, (lam : ℂ) * pot w + rateEuler rt pot w + rest w = b w)
    (hrest : ∀ w ∈ baseBoxC ω₀ ρ, ‖rest w‖ ≤ Kh * ‖argProfC w‖)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ baseBoxC ω₀ ρ) :
    (lam : ℂ) * pot (zeroProfC w) = b (zeroProfC w) := by
  have hz := zeroProfC_mem hρ hw
  have h1 := heq _ hz
  have h2 := hrest _ hz
  rw [zeroProfC, argProfC_mkArgC, norm_zero, mul_zero] at h2
  have h3 : rest (zeroProfC w) = 0 := norm_le_zero_iff.mp h2
  rw [rateEuler_zeroProfC, h3, add_zero, add_zero] at h1
  exact h1

end Hilbert16.BoxKernels
