import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.AdditiveRemainder
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.DiagonalInversion
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.Shift
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.LinearizationProof
/-!
# Uniform additive action data: assembly

The linearized clock data with bounds on the transverse coefficient, the
diagonal inversion `b = (λ + D_r) H + R`, the shift `h` and the additive
remainder `ĝ`, all restricted to a common base box, give the uniform additive
action data next to the linearized clock data.
Source: 10-terminal.tex:100–121, 196–218, 266–316.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-- A bounded holomorphic function near a simple zero has uniform
linearized data and, for every nonzero time exponent of a finite list,
uniform additive action data on the same base box; the radii and bounds
depend only on the dimension bound, the finite rate and exponent lists, the
bound, the radius and the margin. Source: 10-terminal.tex:196–218, 266–316. -/
theorem exists_nonzero_linearization (D : ℕ) (Q Λ : Finset ℚ) (M₀ ρ m : ℝ)
    (hM₀ : 0 < M₀) (hρ : 0 < ρ) (hm : 0 < m) :
    ∃ ρ₁ ρ₂ ρ₃ M₁ C₁ M₂ C₂ : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < ρ₃ ∧ 0 < M₁ ∧ 1 ≤ C₁ ∧ 0 < M₂ ∧ 1 ≤ C₂ ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ lam : ℚ, lam ∈ Λ → lam ≠ 0 →
      ∀ (E : BoundedAnalyticField (k + r + 1)), E.bound ≤ M₀ →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ), polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain →
        E.value (mkArgC (complexify ω₀) 0 ζ₀) = 0 →
        m ≤ ‖stateDeriv E.value (mkArgC (complexify ω₀) 0 ζ₀)‖ →
        ∃ L : ZeroLinearization E.value rt (complexify ω₀) ζ₀ ρ₁ ρ₂ M₁ C₁,
          Nonempty (NonzeroLinearization E.value rt lam (complexify ω₀) L.root L.lin
            ρ₁ ρ₃ M₂ C₂) := by
  obtain ⟨ρ₀, ρ₂, M₁, C₁, Kb, hρ₀, hρ₂, hM₁, hC₁, hKb, hz⟩ :=
    exists_zero_linearization_bounds D Q M₀ ρ m hM₀ hρ hm
  obtain ⟨ρb, Kh, hρb, hρb0, hKh, hdiag⟩ :=
    exists_diagonal_inversion D Q Λ ρ₀ Kb (m / 2) hρ₀ hKb (by positivity)
  obtain ⟨ρc, Ks, hρc, hρcb, hKs, hKsρ, hshift⟩ :=
    exists_shift Λ ρb Kh (m / 2) hρb hKh (by positivity)
  obtain ⟨ρ₄, ρ₃, M₂, C₂, hρ₄, hρ₄c, hρ₃, hM₂, hC₂, hrem⟩ :=
    exists_additive_remainder D Q Λ ρc ρ₂ M₁ C₁ Kb m Kh Ks (m / 2) hρc hρ₂ hM₁ hC₁ hKb hm hKh
      hKs (by positivity) hKsρ
  refine ⟨ρ₄, ρ₂, ρ₃, M₁, C₁, M₂, C₂, hρ₄, hρ₂, hρ₃, hM₁, hC₁, hM₂, hC₂, ?_⟩
  intro k r hk rt hrt lam hlam hlam0 E hE ω₀ ζ₀ hpoly hzero hmargin
  obtain ⟨L, hbread, hban, hbreal, hbconj, hbounds⟩ :=
    hz k r hk rt hrt E hE ω₀ ζ₀ hpoly hzero hmargin
  have hcb : ρc ≤ ρ₀ := hρcb.trans hρb0
  have h4b : ρ₄ ≤ ρb := hρ₄c.trans hρcb
  obtain ⟨pot, rest, hpr, hrr, hpan, hran, hpeq, hreul, hpb, hpdiff, hrb, hprreal⟩ :=
    hdiag k r hk rt hrt lam hlam hlam0 ω₀ (fun w => stateDeriv E.value (setStateC w (L.root w)))
      hbread hban (fun w hw => (hbounds w hw).1) hbreal hbconj
  have hmb : ∀ w ∈ baseBoxC (complexify ω₀) ρb, m / 2 ≤ ‖(lam : ℂ) * pot (zeroProfC w)‖ := by
    intro w hw
    rw [pot_base_eq (b := fun w => stateDeriv E.value (setStateC w (L.root w))) hρb hpeq hrb hw]
    exact (hbounds _ (baseBoxC_mono hρb0 (zeroProfC_mem hρb hw))).1.1
  obtain ⟨shift, hsr, hsan, hseq, hsnear, hsreal⟩ :=
    hshift k r lam hlam hlam0 ω₀ pot rest hpr hrr hpan hran hpb hpdiff hrb hmb hprreal
  obtain ⟨remA, hrbd, hroom, hrzero, hprofsz, hratsz, hreq⟩ :=
    hrem k r hk rt hrt lam hlam hlam0 E.value ω₀ ζ₀ (L.restrict hcb)
      (fun w hw => (hbounds w (baseBoxC_mono hcb hw)).2)
      (fun w hw => (hbounds w (baseBoxC_mono hcb hw)).1)
      pot rest shift hpr hrr hsr
      (fun w hw => hpan w (baseBoxC_mono hρcb hw)) (fun w hw => hran w (baseBoxC_mono hρcb hw))
      hsan (fun w hw => hpb w (baseBoxC_mono hρcb hw)) (fun w hw => hrb w (baseBoxC_mono hρcb hw))
      (fun w hw => hmb w (baseBoxC_mono hρcb hw)) hsnear
      (fun x hx => ⟨(hprreal x (baseBoxC_mono hρcb hx)).1, (hprreal x (baseBoxC_mono hρcb hx)).2,
        hsreal x hx⟩)
  refine ⟨L.restrict (hρ₄c.trans hcb), ⟨{
    pot := pot
    rest := rest
    shift := shift
    pot_read := hpr
    rest_read := hrr
    shift_read := hsr
    pot_analytic := fun w hw => hpan w (baseBoxC_mono h4b hw)
    rest_analytic := fun w hw => hran w (baseBoxC_mono h4b hw)
    shift_analytic := fun w hw => hsan w (baseBoxC_mono hρ₄c hw)
    pot_eq := fun w hw => hpeq w (baseBoxC_mono h4b hw)
    rest_euler := fun w hw => hreul w (baseBoxC_mono h4b hw)
    base_ne := fun w hw h0 => by
      have := hmb w (baseBoxC_mono h4b hw)
      rw [h0, mul_zero, norm_zero] at this
      linarith
    shift_eq := fun w hw => hseq w (baseBoxC_mono hρ₄c hw)
    shift_near := fun w hw => by
      refine (hsnear w (baseBoxC_mono hρ₄c hw)).trans ?_
      have h1 : ‖argProfC w‖ ≤ ρc := hw.2.le.trans hρ₄c
      nlinarith
    prof_size := hprofsz
    ratio_size := hratsz
    remA := remA
    remA_bound := hrbd
    remA_room := hroom
    remA_zero := hrzero
    remA_eq := hreq
    pot_real := fun x hx => (hprreal x (baseBoxC_mono h4b hx)).1
    rest_real := fun x hx => (hprreal x (baseBoxC_mono h4b hx)).2
    shift_real := fun x hx => hsreal x (baseBoxC_mono hρ₄c hx) }⟩⟩

end Hilbert16.BoxKernels
