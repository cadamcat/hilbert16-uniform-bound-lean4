import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FramedSimpleRootLinearizerClockWeight
/-!
# Clock linearizer and profile weight at a region point

At a point of the scalar region, the box identity uses the parameter, the
clock coordinate, and the state coordinate. The strict clocked profile
bound holds at those coordinates, and the clock linearizer is available
for nearby profiles of that parameter.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter Finset
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A region point carries the strict profile bound and the clock linearizer
for its parameter. -/
theorem exists_framed_simple_root_region_clock_weight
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
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hε : 0 < ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let z := (P.coordinate x).2
    |∑ j, (N.profiles.statePower j : ℝ) * (N.profiles.value p τ 1 j) *
      fderiv ℝ (fun Y =>
        (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
          N.factor.value p Y z)
        (N.profiles.value p τ 1) (Pi.single j 1)| < ε ∧
      ∃ (root : Space a → Space N.profiles.count → ℝ) (radius : ℝ),
        0 < radius ∧
          ∀ Y : Space N.profiles.count,
            ‖Y - N.profiles.value p τ 1‖ < radius →
            complexify (N.factor.arguments p Y (root p Y)) ∈ N.factor.field.domain →
            ∃ chartRoot ψ : Space 1 → ℝ,
              AnalyticAt ℝ chartRoot (fun _ : Fin 1 => root p Y) ∧
                AnalyticAt ℝ ψ (fun _ : Fin 1 => root p Y) ∧
                chartRoot (fun _ : Fin 1 => root p Y) = root p Y ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p Y),
                  N.factor.value p Y (chartRoot u) = 0) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p Y),
                  u (0 : Fin 1) = chartRoot u →
                    fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) = 1) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p Y),
                  fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) ≠ 0) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p Y),
                  N.factor.value p Y (u (0 : Fin 1)) =
                    (fderiv ℝ (fun t : Space 1 => N.factor.value p Y (t 0))
                        (Function.update u (0 : Fin 1) (chartRoot u))
                        (Pi.single (0 : Fin 1) 1) /
                      fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1)) * ψ u) ∧
                (∀ σ : ℝ,
                  ∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p Y),
                    fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) *
                        ((N.amplitude p * Real.rpow σ (N.clockPower : ℝ)) *
                          N.factor.value p Y (u (0 : Fin 1))) =
                      (N.amplitude p * Real.rpow σ (N.clockPower : ℝ)) *
                        fderiv ℝ (fun t : Space 1 => N.factor.value p Y (t 0))
                          (Function.update u (0 : Fin 1) (chartRoot u))
                          (Pi.single (0 : Fin 1) 1) * ψ u) := by
  dsimp only
  set p : Space a := fun j : Fin a => x (Fin.castAdd 2 j)
  set τ : ℝ := (P.coordinate x).1
  set z : ℝ := (P.coordinate x).2
  obtain ⟨hweight, hclock⟩ :=
    exists_framed_simple_root_linearizer_clock_weight F N hsimple hε
  obtain ⟨root, radius, hradius, hlin⟩ := hclock
  refine ⟨hweight p τ z, root, radius, hradius, ?_⟩
  intro Y hclose hmem
  exact hlin p Y ⟨x, hx, rfl, hclose⟩ hmem

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_framed_simple_root_region_clock_weight
