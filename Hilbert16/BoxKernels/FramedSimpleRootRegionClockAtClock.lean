import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FramedSimpleRootRegionClockAtProfile
/-!
# Clock linearizer at the region time

At a region point the clock linearizer on the realized pure-time profile
is read at that point's time. The strict clocked profile bound remains.
Source: 10-terminal.tex:211–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter Finset
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The realized profile carries the strict weight bound and the clock
linearizer at the region time. -/
theorem exists_framed_simple_root_region_clock_at_clock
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
          (complexify (N.factor.arguments p (N.profiles.value p τ 1)
              (root p (N.profiles.value p τ 1))) ∈ N.factor.field.domain →
            ∃ chartRoot ψ : Space 1 → ℝ,
              AnalyticAt ℝ chartRoot (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) ∧
                AnalyticAt ℝ ψ (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) ∧
                chartRoot (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) =
                  root p (N.profiles.value p τ 1) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                  N.factor.value p (N.profiles.value p τ 1) (chartRoot u) = 0) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                  u (0 : Fin 1) = chartRoot u →
                    fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) = 1) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                  fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) ≠ 0) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                  N.factor.value p (N.profiles.value p τ 1) (u (0 : Fin 1)) =
                    (fderiv ℝ (fun t : Space 1 =>
                        N.factor.value p (N.profiles.value p τ 1) (t 0))
                        (Function.update u (0 : Fin 1) (chartRoot u))
                        (Pi.single (0 : Fin 1) 1) /
                      fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1)) * ψ u) ∧
                (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                  fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) *
                      ((N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
                        N.factor.value p (N.profiles.value p τ 1) (u (0 : Fin 1))) =
                    (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
                      fderiv ℝ (fun t : Space 1 =>
                          N.factor.value p (N.profiles.value p τ 1) (t 0))
                        (Function.update u (0 : Fin 1) (chartRoot u))
                        (Pi.single (0 : Fin 1) 1) * ψ u)) := by
  dsimp only
  set p : Space a := fun j : Fin a => x (Fin.castAdd 2 j) with hp
  set τ : ℝ := (P.coordinate x).1 with hτ
  set z : ℝ := (P.coordinate x).2 with hz
  have hprof := exists_framed_simple_root_region_clock_at_profile F N hsimple hε hx
  have hprof' :
      |∑ j, (N.profiles.statePower j : ℝ) * (N.profiles.value p τ 1 j) *
        fderiv ℝ (fun Y =>
          (N.amplitude p * Real.rpow τ (N.clockPower : ℝ)) *
            N.factor.value p Y z)
          (N.profiles.value p τ 1) (Pi.single j 1)| < ε ∧
        ∃ (root : Space a → Space N.profiles.count → ℝ) (radius : ℝ),
          0 < radius ∧
            (complexify (N.factor.arguments p (N.profiles.value p τ 1)
                (root p (N.profiles.value p τ 1))) ∈ N.factor.field.domain →
              ∃ chartRoot ψ : Space 1 → ℝ,
                AnalyticAt ℝ chartRoot (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) ∧
                  AnalyticAt ℝ ψ (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) ∧
                  chartRoot (fun _ : Fin 1 => root p (N.profiles.value p τ 1)) =
                    root p (N.profiles.value p τ 1) ∧
                  (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                    N.factor.value p (N.profiles.value p τ 1) (chartRoot u) = 0) ∧
                  (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                    u (0 : Fin 1) = chartRoot u →
                      fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) = 1) ∧
                  (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                    fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) ≠ 0) ∧
                  (∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                    N.factor.value p (N.profiles.value p τ 1) (u (0 : Fin 1)) =
                      (fderiv ℝ (fun t : Space 1 =>
                          N.factor.value p (N.profiles.value p τ 1) (t 0))
                          (Function.update u (0 : Fin 1) (chartRoot u))
                          (Pi.single (0 : Fin 1) 1) /
                        fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1)) * ψ u) ∧
                  (∀ σ : ℝ,
                    ∀ᶠ u in 𝓝 (fun _ : Fin 1 => root p (N.profiles.value p τ 1)),
                      fderiv ℝ ψ u (Pi.single (0 : Fin 1) 1) *
                          ((N.amplitude p * Real.rpow σ (N.clockPower : ℝ)) *
                            N.factor.value p (N.profiles.value p τ 1)
                              (u (0 : Fin 1))) =
                        (N.amplitude p * Real.rpow σ (N.clockPower : ℝ)) *
                          fderiv ℝ (fun t : Space 1 =>
                              N.factor.value p (N.profiles.value p τ 1) (t 0))
                            (Function.update u (0 : Fin 1) (chartRoot u))
                            (Pi.single (0 : Fin 1) 1) * ψ u)) := by
    dsimp only at hprof
    simpa [hp, hτ, hz] using hprof
  obtain ⟨hweight, root, radius, hradius, hlin⟩ := hprof'
  refine ⟨hweight, root, radius, hradius, ?_⟩
  intro hmem
  obtain ⟨chartRoot, ψ, hAroot, hAψ, hroot, hvanish, hone, hne, hdiv, hscale⟩ :=
    hlin hmem
  exact ⟨chartRoot, ψ, hAroot, hAψ, hroot, hvanish, hone, hne, hdiv, hscale τ⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_framed_simple_root_region_clock_at_clock
