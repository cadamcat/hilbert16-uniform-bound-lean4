import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

variable {Tag : Type} {d s : ℕ} {g : Fin s → LiftedFunction Tag d}

/-- Compose the finite smooth tuple with the analytic operation, restricted
to the interior common room. Use each input's `smooth`, the finite-pi
criterion, and the real smoothness of `hH.restrictScalars`; the interior
inclusion supplies every input-domain and argument-domain premise.
Source: `04-calculus.tex:95–109,623–652`. -/
theorem AnalyticLiftedRepresentative.smooth_value
    (R : AnalyticLiftedRepresentative g) (U : Set (ComplexSpace s))
    (H : ComplexSpace s → ℂ) (hH : AnalyticOnNhd ℂ H U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R.value H) (R.room U) := by
  have hH_smooth : ContDiffOn ℝ (⊤ : ℕ∞) H U :=
    (hH.restrictScalars : AnalyticOnNhd ℝ H U).contDiffOn_of_completeSpace
  have htuple_smooth : ContDiffOn ℝ (⊤ : ℕ∞) R.tuple (R.room U) := by
    rw [contDiffOn_pi]
    intro i
    have hgi : ContDiffOn ℝ (⊤ : ℕ∞) ((g i).value (R.input i)) ((g i).domain (R.input i)) :=
      (g i).smooth (R.input i)
    have hsub : R.room U ⊆ (g i).domain (R.input i) := by
      intro x hx
      have hx' := interior_subset hx
      exact mem_iInter.mp hx'.1 i
    exact hgi.mono hsub
  have hmaps : MapsTo R.tuple (R.room U) U := by
    intro x hx
    have hx' := interior_subset hx
    exact hx'.2
  have hcomp := ContDiffOn.comp hH_smooth htuple_smooth hmaps
  exact hcomp

end Hilbert16.AnalyticOperations
