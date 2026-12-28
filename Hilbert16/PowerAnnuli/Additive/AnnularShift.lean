import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.Shift
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.AnnularDiagonal
/-!
# The clock shift of the annular diagonal

For the annular diagonal `F⁰ = (1 + D_p) H + R`, the shift `h` solving
`H = H₀ h + R log h` near `1`, with `H₀ = H(ω, 0)`, exists on a smaller common
box, with radius and bounds depending only on the room, the bounds of `H` and
`R` and the lower bound of `H₀`. Then `w = w₀ H₀ h` satisfies
`w₀ H + γ log w₀ = w + γ log w + const` with `γ = w₀ R`.
Source: 10-terminal.tex:470-480.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC)

/-- The shift `h` solving `H = H₀ h + R log h` near `1`. This is the case
`λ = 1` of the shift of the simple-root boxes with nonzero time exponent
(`Hilbert16.BoxKernels.exists_shift`).
Source: 10-terminal.tex:470-480. -/
theorem annular_shift (ρb Kh mb : ℝ) (hρb : 0 < ρb) (hKh : 0 < Kh) (hmb : 0 < mb) :
    ∃ ρc Ks : ℝ, 0 < ρc ∧ ρc ≤ ρb ∧ 0 < Ks ∧ Ks * ρc ≤ 1 / 2 ∧
      ∀ (k r : ℕ) (ω₀ : Space k) (pot rest : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) →
        AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb,
          ‖pot w - pot (zeroProfA w)‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, mb ≤ ‖pot (zeroProfA w)‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
          (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0) →
        ∃ shift : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → shift w = shift w') ∧
          AnalyticOnNhd ℂ shift (baseBoxC (complexify ω₀) ρc) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρc,
            pot w = pot (zeroProfA w) * shift w + rest w * Complex.log (shift w)) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρc, ‖shift w - 1‖ ≤ Ks * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρc →
            (shift (complexify x)).im = 0) := by
  obtain ⟨ρc, Ks, hρc, hρcle, hKs, hKsρ, H⟩ :=
    Hilbert16.BoxKernels.exists_shift {1} ρb Kh mb hρb hKh hmb
  refine ⟨ρc, Ks, hρc, hρcle, hKs, hKsρ, ?_⟩
  intro k r ω₀ pot rest hpot hrest hpa hra hpb hpd hrb hm hreal
  obtain ⟨shift, h1, h2, h3, h4, h5⟩ :=
    H k r 1 (Finset.mem_singleton_self 1) one_ne_zero ω₀ pot rest hpot hrest hpa hra hpb hpd hrb
      (fun w hw => by rw [Rat.cast_one, one_mul]; exact hm w hw) hreal
  refine ⟨shift, h1, h2, fun w hw => ?_, h4, h5⟩
  have h := h3 w hw
  simp only [Rat.cast_one, Complex.cpow_one] at h
  exact h

end Hilbert16.PowerAnnuli
