import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FramedSimpleRootLinearizerScaled
/-!
# Clock coefficient in a framed simple-root state contribution

Near the constant root state, the state contribution of the linearizer
scales by the box clock coefficient `amplitude * τ ^ clockPower`.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Near a framed simple root, the state contribution carries the box
clock coefficient. -/
theorem exists_framed_simple_root_linearizer_clock
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (F : TerminalAnalyticFrame)
    (N : TerminalBoxForm P ε)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin) :
    ∃ (root : Space a → Space N.profiles.count → ℝ) (radius : ℝ),
      0 < radius ∧
        ∀ (p : Space a) (Y : Space N.profiles.count),
          (∃ x ∈ P.region,
            (fun j : Fin a => x (Fin.castAdd 2 j)) = p ∧
            ‖Y - N.profiles.value p (P.coordinate x).1 1‖ < radius) →
          complexify (N.factor.arguments p Y (root p Y)) ∈ N.factor.field.domain →
          ∃ chartRoot ψ : Space 1 → ℝ,
            AnalyticAt ℝ chartRoot (fun _ : Fin 1 => root p Y) ∧
              AnalyticAt ℝ ψ (fun _ : Fin 1 => root p Y) ∧
              chartRoot (fun _ : Fin 1 => root p Y) = root p Y ∧
              (∀ᶠ x in 𝓝 (fun _ : Fin 1 => root p Y),
                N.factor.value p Y (chartRoot x) = 0) ∧
              (∀ᶠ x in 𝓝 (fun _ : Fin 1 => root p Y),
                x (0 : Fin 1) = chartRoot x →
                  fderiv ℝ ψ x (Pi.single (0 : Fin 1) 1) = 1) ∧
              (∀ᶠ x in 𝓝 (fun _ : Fin 1 => root p Y),
                fderiv ℝ ψ x (Pi.single (0 : Fin 1) 1) ≠ 0) ∧
              (∀ᶠ x in 𝓝 (fun _ : Fin 1 => root p Y),
                N.factor.value p Y (x (0 : Fin 1)) =
                  (fderiv ℝ (fun t : Space 1 => N.factor.value p Y (t 0))
                      (Function.update x (0 : Fin 1) (chartRoot x))
                      (Pi.single (0 : Fin 1) 1) /
                    fderiv ℝ ψ x (Pi.single (0 : Fin 1) 1)) * ψ x) ∧
              (∀ τ : ℝ,
                ∀ᶠ x in 𝓝 (fun _ : Fin 1 => root p Y),
                  fderiv ℝ ψ x (Pi.single (0 : Fin 1) 1) *
                      ((N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
                        N.factor.value p Y (x (0 : Fin 1))) =
                    (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
                      fderiv ℝ (fun t : Space 1 => N.factor.value p Y (t 0))
                        (Function.update x (0 : Fin 1) (chartRoot x))
                        (Pi.single (0 : Fin 1) 1) * ψ x) := by
  obtain ⟨root, radius, hradius, hscaled⟩ :=
    exists_framed_simple_root_linearizer_scaled F N hsimple
  refine ⟨root, radius, hradius, ?_⟩
  intro p Y hclose hmem
  obtain ⟨chartRoot, ψ, hAroot, hAψ, hroot, hvanish, hone, hne, hdiv, hscale⟩ :=
    hscaled p Y hclose hmem
  refine ⟨chartRoot, ψ, hAroot, hAψ, hroot, hvanish, hone, hne, hdiv, ?_⟩
  intro τ
  exact hscale (N.amplitude p * Real.rpow τ (N.clockPower : ℝ))

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_framed_simple_root_linearizer_clock
