import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Pending.DiagonalInversion
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# The annular diagonal with frame-uniform room

For the pure part `F⁰(ω, X⁰)` of the factor of a large-weight logarithmic
annulus, the rational diagonal primitive with weight one,
`F⁰ = (1 + D_p) H + R` with `D_p R = -R`, holds on a smaller common box whose
radius and bounds depend only on the argument count, the finite set of rates,
the analytic room and the bounds of `F⁰`. Since `R` vanishes at zero profiles
and `D_p H` does too, `H(ω, 0) = F⁰(ω, 0)`. The action of the large-weight
passages is `w = w₀ H`, with the invariant `γ = w₀ R`.
Source: 10-terminal.tex:97-122, 470-485.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint
open Hilbert16.BoxKernels (argOrdC argProfC baseBoxC rateEuler conjC mkArgC)

variable {k r : ℕ}

/-- The argument with the same ordinary block and state and zero profiles. -/
def zeroProfA (w : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  mkArgC (argOrdC w) 0 (w (Fin.last _))

/-- The annular diagonal `b = (1 + D_r) H + R`, `D_r R = -R`, of a coefficient
`b(ω, X)` with frame-uniform room. This is the case `λ = 1` of the diagonal
inversion of the simple-root boxes with nonzero time exponent
(`Hilbert16.BoxKernels.exists_diagonal_inversion`), and is to be obtained from
it. Source: 10-terminal.tex:97-122, 470-485. -/
theorem annular_diagonal (D : ℕ) (Q : Finset ℚ) (ρa Kb m' : ℝ) (hρa : 0 < ρa)
    (hKb : 0 < Kb) (hm' : 0 < m') :
    ∃ ρb Kh : ℝ, 0 < ρb ∧ ρb ≤ ρa ∧ 0 < Kh ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (ω₀ : Space k) (b : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → b w = b w') →
        AnalyticOnNhd ℂ b (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, m' ≤ ‖b w‖ ∧ ‖b w‖ ≤ Kb) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          (b (complexify x)).im = 0) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, b (conjC w) = star (b w)) →
        ∃ pot rest : ComplexSpace (k + r + 1) → ℂ,
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') ∧
          (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → rest w = rest w') ∧
          AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) ∧
          AnalyticOnNhd ℂ rest (baseBoxC (complexify ω₀) ρb) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, pot w + rateEuler rt pot w + rest w = b w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, rateEuler rt rest w = -rest w) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb,
            ‖pot w - pot (zeroProfA w)‖ ≤ Kh * ‖argProfC w‖) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖rest w‖ ≤ Kh * ‖argProfC w‖) ∧
          (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
            (pot (complexify x)).im = 0 ∧ (rest (complexify x)).im = 0) := by
  obtain ⟨ρb, Kh, hρb, hρble, hKh, H⟩ :=
    Hilbert16.BoxKernels.exists_diagonal_inversion D Q {1} ρa Kb m' hρa hKb hm'
  refine ⟨ρb, Kh, hρb, hρble, hKh, ?_⟩
  intro k r hk rt hrt ω₀ b hread hb hbnd hreal hsymm
  obtain ⟨pot, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    H k r hk rt hrt 1 (Finset.mem_singleton_self 1) one_ne_zero ω₀ b hread hb hbnd hreal hsymm
  refine ⟨pot, rest, h1, h2, h3, h4, ?_, ?_, h7, h8, h9, h10⟩
  · intro w hw
    simpa using h5 w hw
  · intro w hw
    simpa using h6 w hw

end Hilbert16.PowerAnnuli
