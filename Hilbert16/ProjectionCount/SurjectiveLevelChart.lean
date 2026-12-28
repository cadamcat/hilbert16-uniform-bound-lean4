import Mathlib.Analysis.Normed.Module.Complemented
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.LagrangeMultipliers
import Hilbert16.ProjectionCount.LocalComponentMinima
import Hilbert16.ProjectionCount.RegularLevelChart
/-!
# Smooth charts for surjective equation derivatives

A surjective derivative with finite-dimensional target has a continuous
linear splitting. The smooth inverse theorem then parametrizes the zero
level by an open subset of its derivative kernel. These charts give local
neighborhoods within equation components and constrained local minima.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Set Filter Topology
open scoped ContDiff

/-- Surjectivity at a zero gives a smooth kernel-coordinate chart with local
coverage and a regular augmented derivative throughout its source. -/
theorem exists_surjective_zero_level_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x ∈ U) (hzero : f x = 0)
    (hreg : Function.Surjective (fderiv ℝ f x)) :
    ∃ (R : E →L[ℝ] (fderiv ℝ f x).ker) (W : Set E)
        (V : Set (fderiv ℝ f x).ker) (ψ : (fderiv ℝ f x).ker → E),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsOpen V ∧ R x ∈ V ∧
      ContDiffOn ℝ ∞ ψ V ∧ ψ (R x) = x ∧
      (∀ q ∈ V, ψ q ∈ W ∧ R (ψ q) = q ∧ f (ψ q) = 0) ∧
      (∀ z ∈ W, f z = 0 → R z ∈ V ∧ ψ (R z) = z) ∧
      ∀ z ∈ W, Function.Bijective (fderiv ℝ (fun w => (R w, f w)) z) := by
  letI := FiniteDimensional.complete ℝ F
  let A := fderiv ℝ f x
  have hker : A.ker.ClosedComplemented :=
    A.ker_closedComplemented_of_finiteDimensional_range
  let R : E →L[ℝ] A.ker := Classical.choose hker
  have hR := Classical.choose_spec hker
  let e : E ≃L[ℝ] (A.ker × F) :=
    R.equivProdOfSurjectiveOfIsCompl A (LinearMap.range_eq_of_proj hR)
      (LinearMap.range_eq_top.mpr hreg) (LinearMap.isCompl_of_proj hR).symm
  let H : E → A.ker × F := fun z => (R z, f z)
  have hfAt : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hHAt : HasFDerivAt H (e : E →L[ℝ] A.ker × F) x :=
    R.hasFDerivAt.prodMk hfAt.hasFDerivAt
  have hHreg : Function.Bijective (fderiv ℝ H x) := by
    rw [hHAt.fderiv]
    exact e.bijective
  have hH : ContDiffOn ℝ ∞ H U := R.contDiff.contDiffOn.prodMk hf
  let U₀ : Set E := U ∩ {z | (fderiv ℝ H z).IsInvertible}
  have hD : ContinuousOn (fun z => fderiv ℝ H z) U :=
    hH.continuousOn_fderiv_of_isOpen hU (by simp)
  have hU₀ : IsOpen U₀ :=
    hD.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hx₀ : x ∈ U₀ := by
    refine ⟨hx, ?_⟩
    change (fderiv ℝ H x).IsInvertible
    rw [hHAt.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨e₀, hxe, heW, heFun, heSmooth⟩ :=
    exists_smooth_local_equiv_at hU₀ H (hH.mono inter_subset_left) x hx₀ hHreg
  let zeroSection : A.ker → A.ker × F := fun q => (q, 0)
  let V : Set A.ker := zeroSection ⁻¹' e₀.target
  let ψ : A.ker → E := fun q => e₀.symm (zeroSection q)
  have hV : IsOpen V := e₀.open_target.preimage (continuous_id.prodMk continuous_const)
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    heSmooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hq => hq)
  have hmapzero (z : E) (hz : f z = 0) : e₀ z = zeroSection (R z) := by
    rw [heFun]
    exact Prod.ext rfl hz
  have hcover : ∀ z ∈ e₀.source, f z = 0 → R z ∈ V ∧ ψ (R z) = z := by
    intro z hz hzf
    have heq := hmapzero z hzf
    constructor
    · change zeroSection (R z) ∈ e₀.target
      rw [← heq]
      exact e₀.map_source hz
    · change e₀.symm (zeroSection (R z)) = z
      rw [← heq]
      exact e₀.left_inv hz
  refine ⟨R, e₀.source, V, ψ, e₀.open_source, hxe,
    (fun z hz => (heW hz).1), hV, (hcover x hxe hzero).1,
    hψ, (hcover x hxe hzero).2, ?_, hcover, ?_⟩
  · intro q hq
    have hsource : ψ q ∈ e₀.source := e₀.map_target hq
    have hmap : H (ψ q) = zeroSection q := by
      have h := e₀.right_inv hq
      rw [heFun] at h
      exact h
    exact ⟨hsource, congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro z hz
    exact (heW hz).2.bijective

/-- A zero with surjective derivative has a component containing a relative
neighborhood in the restricted zero locus. -/
theorem surjective_zero_component_mem_nhdsWithin
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (x : E) (hx : x ∈ U) (hzero : f x = 0)
    (hreg : Function.Surjective (fderiv ℝ f x)) :
    connectedComponentIn {z | z ∈ U ∧ f z = 0} x ∈
      𝓝[{z | z ∈ U ∧ f z = 0}] x := by
  obtain ⟨R, W, V, ψ, hW, hxW, hWU, hV, hxV, hψ, hψx, hmap, hcover, _⟩ :=
    exists_surjective_zero_level_chart hU f hf x hx hzero hreg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hxV)
  apply component_mem_nhdsWithin_of_local_graph ψ R (hW.mem_nhds hxW)
    (Metric.ball_mem_nhds (R x) hε) Metric.isPreconnected_ball
    (hψ.continuousOn.mono hball) hψx
  · intro q hq
    exact ⟨hWU (hmap q (hball hq)).1, (hmap q (hball hq)).2.2⟩
  · intro z hz hzM
    exact (hcover z hz hzM.2).2
  · exact R.continuous.continuousAt
  · rfl

/-- A component minimum at a surjective regular zero is a constrained local
minimum on the unrestricted equation level. -/
theorem surjective_zero_component_minimum_isLocalMinOn
    {d m : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (F : Space d → Space m) (hF : ContDiffOn ℝ ∞ F U)
    (x : Space d) (hx : x ∈ U) (hzero : F x = 0)
    (hreg : Function.Surjective (fderiv ℝ F x)) (φ : Space d → ℝ)
    {C : Set (Space d)} (hC : C ∈ components {z | z ∈ U ∧ F z = 0})
    (hxC : x ∈ C) (hmin : IsMinOn φ C x) : IsLocalMinOn φ {z | F z = 0} x := by
  obtain ⟨z₀, _, hCeq⟩ := hC
  have hxin : x ∈ connectedComponentIn {z | z ∈ U ∧ F z = 0} z₀ := hCeq ▸ hxC
  have hCroot : C = connectedComponentIn {z | z ∈ U ∧ F z = 0} x :=
    hCeq.trans (connectedComponentIn_eq hxin)
  rw [hCroot] at hmin
  have hlocal := isLocalMinOn_of_component_minimum
    (surjective_zero_component_mem_nhdsWithin hU F hF x hx hzero hreg) hmin
  have hnhds : 𝓝[{z | z ∈ U ∧ F z = 0}] x = 𝓝[{z | F z = 0}] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))
  change ∀ᶠ z in 𝓝[{z | F z = 0}] x, φ x ≤ φ z
  rw [← hnhds]
  exact hlocal

/-- Rectangular surjective constraints have coordinate multipliers at any
minimum on a regular equation component. -/
theorem surjective_component_lagrange_multipliers
    {d m : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (F : Space d → Space m) (hF : ContDiffOn ℝ ∞ F U)
    (φ : Space d → ℝ) (hφ : ContDiffOn ℝ ∞ φ U)
    (x : Space d) (hx : x ∈ U) (hzero : F x = 0)
    (hreg : Function.Surjective (fderiv ℝ F x))
    {C : Set (Space d)} (hC : C ∈ components {z | z ∈ U ∧ F z = 0})
    (hxC : x ∈ C) (hmin : IsMinOn φ C x) :
    ∃ lam : Space m, ∀ v : Space d,
      fderiv ℝ φ x v = ∑ i, lam i * fderiv ℝ (fun w => F w i) x v := by
  exact exists_coordinate_lagrange_multipliers hU F hF φ hφ x hx hzero hreg
    (surjective_zero_component_minimum_isLocalMinOn hU F hF x hx hzero hreg φ hC hxC hmin)

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.exists_surjective_zero_level_chart
#print axioms Hilbert16.ProjectionCount.surjective_zero_component_mem_nhdsWithin
#print axioms Hilbert16.ProjectionCount.surjective_zero_component_minimum_isLocalMinOn
#print axioms Hilbert16.ProjectionCount.surjective_component_lagrange_multipliers
