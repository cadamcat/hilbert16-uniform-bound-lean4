import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Topology.Neighborhoods
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FactorStateSliceAnalytic
import Hilbert16.BoxKernels.FramedSimpleRootSlice
import Hilbert16.TerminalModels.MovingRootLinearization
import Hilbert16.TerminalModels.StateEuler
/-!
# Prepared framed simple-root linearizer

Near the constant root state, one linearizer is normalized on its chart
root and the factor value equals that linearizer times the quotient of
the updated state derivative by the state derivative of the linearizer.
Source: 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Near a framed simple root, one linearizer carries the chart
normalization and the divided factor identity. -/
theorem exists_framed_simple_root_linearizer_prepared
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
                    fderiv ℝ ψ x (Pi.single (0 : Fin 1) 1)) * ψ x) := by
  obtain ⟨root, radius, hradius, hslice⟩ :=
    framed_simple_root_state_slice_fderiv_ne_zero F N hsimple
  refine ⟨root, radius, hradius, ?_⟩
  intro p Y hclose hmem
  obtain ⟨hzero, hfd⟩ := hslice p Y hclose
  obtain ⟨chartRoot, ψ, hAroot, hAψ, hroot, _, _, hev⟩ :=
    analytic_moving_root_linearization
      (fun x : Space 1 => N.factor.value p Y (x 0)) (0 : Fin 1) (fun _ => root p Y)
      (analyticAt_factor_state_slice N.factor p Y (root p Y) hmem) hzero hfd
  refine ⟨chartRoot, ψ, hAroot, hAψ, hroot, ?_, ?_, ?_, ?_⟩
  · refine hev.mono ?_
    intro x hx
    rcases hx with ⟨hvanish, _, _, _⟩
    have hconst :
        Function.update x (0 : Fin 1) (chartRoot x) = fun _ : Fin 1 => chartRoot x := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact Function.update_self (0 : Fin 1) (chartRoot x) x
    rw [hconst] at hvanish
    exact hvanish
  · refine hev.mono ?_
    intro x hx
    rcases hx with ⟨_, _, _, hone⟩
    exact hone
  · refine hev.mono ?_
    intro x hx
    rcases hx with ⟨_, _, hne, _⟩
    exact hne
  · refine hev.mono ?_
    intro x hx
    rcases hx with ⟨_, hid, hne, _⟩
    rw [div_mul_eq_mul_div₀, eq_div_iff_mul_eq hne, mul_comm]
    exact hid

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.exists_framed_simple_root_linearizer_prepared
