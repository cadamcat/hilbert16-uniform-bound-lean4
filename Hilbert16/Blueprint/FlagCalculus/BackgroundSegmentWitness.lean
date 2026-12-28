import Hilbert16.Blueprint.FlagCalculus.Backgrounds
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Constant-reference comparison segments on actual angular rooms -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

/-- An actual determination with a constant real reference background gives
an entire constant comparison segment. No segment-existence assumption is
used. Source: 02-flags.tex:288–350,735–774. -/
def BackgroundSegment.ofConstantReference (H : PathEstimates P D N width start)
    (b₀ : Space m) (reference : ∀ u, P.referenceBackground u = b₀) :
    BackgroundSegment P N width start where
  real_background_derivative_bound := by
    refine ⟨0, le_rfl, ?_⟩
    intro i u hu
    have heq : (fun v => P.referenceBackground v i) = fun _ : ℝ => b₀ i := by
      funext v; rw [reference v]
    rw [heq]
    simp
  determination := fun _ => D
  estimate := fun _ _ => H
  constant := H.constant
  constant_positive := H.constant_positive
  estimate_bound := fun _ _ => le_rfl
  error := H.error
  error_bound := fun _ _ _ => le_rfl
  affine_background := by
    intro θ hθ sign j i z hz
    ring

/-- A positive-width actual angular room contains a real point, and its
constant-reference segment is inhabited on that nonempty working domain.
This witness is relative to the actual path estimate, not to a proposed
comparison segment. -/
theorem BackgroundSegment.constant_reference_nonvacuity
    (H : PathEstimates P D N width start) (hwidth : 0 < width)
    (b₀ : Space m) (reference : ∀ u, P.referenceBackground u = b₀) :
    ∃ S : BackgroundSegment P N width start,
      (angularRange P P.smallestNode width start).Nonempty := by
  refine ⟨BackgroundSegment.ofConstantReference H b₀ reference, (start + 1 : ℝ), ?_⟩
  have hu : start < start + 1 := by linarith
  have hrate := (H.positive P.smallestNode (start + 1) hu).2
  exact ⟨hu, by simpa using div_pos hwidth hrate⟩

#print axioms BackgroundSegment.ofConstantReference
#print axioms BackgroundSegment.constant_reference_nonvacuity

end Hilbert16.Blueprint
