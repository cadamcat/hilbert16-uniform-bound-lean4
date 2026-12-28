import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.FramedSimpleRoot
/-!
# One-coordinate reading of a framed simple-root state slice

The factor at a fixed parameter and profile is a function of one real state.
Reading that state as the unique coordinate of `Space 1` preserves the root
value and the nonzero Fréchet derivative in the unit direction.
Source: 09-subdivision.tex:370–399; 10-terminal.tex:197–214.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- On the framed profile ball, the state slice vanishes at the root, and its
reading on `Space 1` has nonzero derivative along `Pi.single 0 1`. -/
theorem framed_simple_root_state_slice_fderiv_ne_zero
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
          N.factor.value p Y (root p Y) = 0 ∧
            fderiv ℝ (fun x : Space 1 => N.factor.value p Y (x 0))
              (fun _ => root p Y) (Pi.single 0 1) ≠ 0 := by
  obtain ⟨root, _hpoint, radius, hradius, hbase⟩ :=
    exists_framed_simple_root F N hsimple
  refine ⟨root, radius, hradius, ?_⟩
  intro p Y hnear
  let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hfd : (fderiv ℝ (N.factor.value p Y) (root p Y)) 1 ≠ 0 := by
    rw [fderiv_apply_one_eq_deriv]
    exact deriv_ne_zero_of_regular_margin F (hbase p Y hnear).2
  have hjoin :
      fderiv ℝ (fun x : Space 1 => N.factor.value p Y (x 0))
          (fun _ => root p Y) (Pi.single 0 1) =
        (fderiv ℝ (N.factor.value p Y) (root p Y)) 1 := by
    have heq : (fun x : Space 1 => N.factor.value p Y (x 0)) =
        N.factor.value p Y ∘ (π : (Fin 1 → ℝ) → ℝ) := by
      funext x
      simp [π, ContinuousLinearMap.proj_apply]
    rw [heq]
    have hdiff : DifferentiableAt ℝ (N.factor.value p Y) (root p Y) := by
      by_contra hnot
      apply hfd
      rw [fderiv_zero_of_not_differentiableAt hnot]
      simp
    rw [fderiv_comp (f := (π : (Fin 1 → ℝ) → ℝ)) (g := N.factor.value p Y)
        (x := fun _ : Fin 1 => root p Y) hdiff π.differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    simp [π, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  refine ⟨(hbase p Y hnear).1, ?_⟩
  rw [hjoin]
  exact hfd

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_simple_root_state_slice_fderiv_ne_zero
