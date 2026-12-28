import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LocalPaidTrial
import Hilbert16.ImplicitRoots.ComplexTubeRoots
/-! # Local contraction at a nonreal comparison sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology ContDiff

/-- A strict residual on the actual Taylor center at one nonreal
sample persists on a small independent source room. The whole fixed
Taylor ball stays in the old tube. The resulting root is smooth in
the independent inputs and solves the original equation there.
Source: `04-calculus.tex:825–855,889–925`. -/
theorem localTrialRoot_from_residual {p q N : ℕ} (E : ComplexTubeEquation p q)
    {y : ComplexSpace p} (hy : y ∈ E.sourceDomain) (order : 0 < N)
    (reference : ℝ → Space q) (anchor height : ℝ)
    (smooth : ContDiffAt ℝ N reference anchor) (nonreal : height ≠ 0)
    {radius slope : ℝ} (radiusPos : 0 < radius) (slopePos : 0 < slope)
    (radiusFits : 2 * ‖E.linearization.symm.toContinuousLinearMap‖ * slope ≤ radius)
    (fullRoom : ∀ x ∈ closedBall (fun i => realTaylor (N - 1) (fun t => (reference t i : ℂ)) anchor height)
        (radius * |height| ^ N), (y, x) ∈ E.tube)
    (atSample : ‖E.equation (y, fun i => realTaylor (N - 1) (fun t => (reference t i : ℂ)) anchor height)‖ <
      slope * |height| ^ N) :
    ∃ (L : ComplexTubeEquation p q) (T : ComplexTubeTrial L N),
      L.sourcePoint = y ∧ L.sourceDomain ⊆ E.sourceDomain ∧ L.equation = E.equation ∧
        L.tube = E.tube ∧ L.linearization = E.linearization ∧ L.firstDomain = E.firstDomain ∩ L.sourceDomain ∧
        T.reference = (fun _ => reference) ∧ T.anchor = (fun _ => anchor) ∧
        T.height = (fun _ => height) ∧ T.constant = radius ∧ Nonempty (ComplexTubeRoot T) := by
  obtain ⟨L, T, paid, point, narrow, sameEq, sameTube, linear, first,
    reference_eq, anchor_eq, height_eq, size, _⟩ :=
    localTrial_from_residual E hy order reference anchor height smooth nonreal radiusPos slopePos
      radiusFits fullRoom atSample
  exact ⟨L, T, point, narrow, sameEq, sameTube, linear, first, reference_eq, anchor_eq, height_eq, size,
    Packages.complex_comparison_tube_roots_proof L T paid⟩

#print axioms localTrialRoot_from_residual

end Hilbert16.CleanRoom
