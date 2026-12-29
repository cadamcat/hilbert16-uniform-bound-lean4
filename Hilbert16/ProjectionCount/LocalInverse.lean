import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Hilbert16.Blueprint.Systems
/-!
# Smooth local inverse charts

A smooth map with invertible derivative admits an open local inverse whose inverse
map is smooth throughout its target.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

end Hilbert16.ProjectionCount

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

end Hilbert16.ProjectionCount

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology

/-- A smooth map between Banach spaces has a smooth local inverse on any open
region where every derivative is bijective. -/
theorem exists_smooth_local_equiv_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, Function.Bijective (fderiv ℝ f x)) (x : E) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph E F,
      x ∈ e.source ∧ e.source ⊆ U ∧ (e : E → F) = f ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hfxAt : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hb := hreg x hx
  let D₀ := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hD₀ : D₀.toContinuousLinearMap = fderiv ℝ f x := rfl
  have hfx : HasFDerivAt f D₀.toContinuousLinearMap x := by
    rw [hD₀]
    exact hfxAt.differentiableAt (by simp) |>.hasFDerivAt
  let e₀ := hfxAt.toOpenPartialHomeomorph f hfx (by simp)
  let e := e₀.restrOpen U hU
  have he : (e : E → F) = f := rfl
  have hxsource : x ∈ e.source :=
    ⟨hfxAt.mem_toOpenPartialHomeomorph_source hfx (by simp), hx⟩
  refine ⟨e, hxsource, ?_, he, ?_⟩
  · intro z hz
    exact hz.2
  · intro y hy
    have hyU : e.symm y ∈ U := (e.map_target hy).2
    have hyAt : ContDiffAt ℝ ∞ f (e.symm y) := hf.contDiffAt (hU.mem_nhds hyU)
    have hb' := hreg (e.symm y) hyU
    let D := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e.symm y))
      (LinearMap.ker_eq_bot.mpr hb'.1) (LinearMap.range_eq_top.mpr hb'.2)
    have hD : D.toContinuousLinearMap = fderiv ℝ f (e.symm y) := rfl
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he, hD]
      exact hyAt.differentiableAt (by simp) |>.hasFDerivAt
    have heCont : ContDiffAt ℝ ∞ (e : E → F) (e.symm y) := by
      simpa [he] using hyAt
    exact (e.contDiffAt_symm hy hdy heCont).contDiffWithinAt

end Hilbert16.ProjectionCount
