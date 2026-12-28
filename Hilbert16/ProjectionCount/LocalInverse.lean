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

/-- A smooth map with invertible derivative has a local inverse chart with a smooth inverse. -/
theorem exists_smooth_local_inverse {n : ℕ} (f : Space n → Space n)
    (hf : ContDiff ℝ ∞ f) (x : Space n)
    (hderiv : IsUnit (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph (Space n) (Space n),
      x ∈ e.source ∧ (e : Space n → Space n) = f ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨u₀, hu₀⟩ := hderiv
  let D₀ := ContinuousLinearEquiv.ofUnit u₀
  have hD₀ : D₀.toContinuousLinearMap = fderiv ℝ f x := by
    change (u₀ : (Space n) →L[ℝ] (Space n)) = _
    exact hu₀
  have hfx : HasFDerivAt f D₀.toContinuousLinearMap x := by
    rw [hD₀]
    exact (hf.differentiable (by simp) x).hasFDerivAt
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f hfx (by simp)
  let W : Set (Space n) := {y | IsUnit (fderiv ℝ f y)}
  have hcont : Continuous (fun y => fderiv ℝ f y) := hf.continuous_fderiv (by simp)
  have hW : IsOpen W := Units.isOpen.preimage hcont
  have hxW : x ∈ W := ⟨u₀, hu₀⟩
  let e := e₀.restrOpen W hW
  have he : (e : Space n → Space n) = f := rfl
  refine ⟨e, ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfx (by simp), hxW⟩, he, ?_⟩
  intro y hy
  have hyunit : IsUnit (fderiv ℝ f (e.symm y)) := (e.map_target hy).2
  obtain ⟨u, hu⟩ := hyunit
  let D := ContinuousLinearEquiv.ofUnit u
  have hD : D.toContinuousLinearMap = fderiv ℝ f (e.symm y) := by
    change (u : (Space n) →L[ℝ] (Space n)) = _
    exact hu
  have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
    rw [he, hD]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hf.contDiffAt)).contDiffWithinAt

end Hilbert16.ProjectionCount

namespace Hilbert16.ProjectionCount

open scoped ContDiff Topology
open Hilbert16.Blueprint

/-- The local inverse construction applies to a smooth map on an open domain. -/
theorem exists_smooth_local_inverse_on {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (f : Space n → Space n) (hf : ContDiffOn ℝ ∞ f U) (x : Space n) (hx : x ∈ U)
    (hderiv : IsUnit (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph (Space n) (Space n),
      x ∈ e.source ∧ e.source ⊆ U ∧ (e : Space n → Space n) = f ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hfxAt : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  obtain ⟨u₀, hu₀⟩ := hderiv
  let D₀ := ContinuousLinearEquiv.ofUnit u₀
  have hD₀ : D₀.toContinuousLinearMap = fderiv ℝ f x := by
    change (u₀ : (Space n) →L[ℝ] (Space n)) = _
    exact hu₀
  have hfx : HasFDerivAt f D₀.toContinuousLinearMap x := by
    rw [hD₀]
    exact hfxAt.differentiableAt (by simp) |>.hasFDerivAt
  let e₀ := hfxAt.toOpenPartialHomeomorph f hfx (by simp)
  let W : Set (Space n) := U ∩ {y | IsUnit (fderiv ℝ f y)}
  have hcont : ContinuousOn (fun y => fderiv ℝ f y) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hW : IsOpen W := by
    dsimp [W]
    exact hcont.isOpen_inter_preimage hU Units.isOpen
  have hxW : x ∈ W := ⟨hx, ⟨u₀, hu₀⟩⟩
  let e := e₀.restrOpen W hW
  have he : (e : Space n → Space n) = f := rfl
  have hxsource : x ∈ e.source :=
    ⟨hfxAt.mem_toOpenPartialHomeomorph_source hfx (by simp), hxW⟩
  refine ⟨e, hxsource, ?_, he, ?_⟩
  · intro z hz
    have hz' : z ∈ e₀.source ∩ W := by
      simpa [e, OpenPartialHomeomorph.restrOpen_source] using hz
    exact hz'.2.1
  · intro y hy
    have hyW : e.symm y ∈ W := (e.map_target hy).2
    have hyAt : ContDiffAt ℝ ∞ f (e.symm y) := hf.contDiffAt (hU.mem_nhds hyW.1)
    obtain ⟨u, hu⟩ := hyW.2
    let D := ContinuousLinearEquiv.ofUnit u
    have hD : D.toContinuousLinearMap = fderiv ℝ f (e.symm y) := by
      change (u : (Space n) →L[ℝ] (Space n)) = _
      exact hu
    have hdy : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
      rw [he, hD]
      exact hyAt.differentiableAt (by simp) |>.hasFDerivAt
    have heCont : ContDiffAt ℝ ∞ (e : Space n → Space n) (e.symm y) := by
      simpa [he] using hyAt
    exact (e.contDiffAt_symm hy hdy heCont).contDiffWithinAt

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
