import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
/-! # Invariance of connected tangential arcs -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology Interval ContDiff

/-- Local uniqueness remains valid after a continuous scalar change of speed. -/
theorem scalar_speed_unique_near {V : PolynomialVectorField} {μ : ℝ → ℝ}
    {γ δ : ℝ → Plane} {t₀ : ℝ} (hμ : ContinuousAt μ t₀)
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (μ t • V.toFun (γ t)) t)
    (hδ : ∀ᶠ t in 𝓝 t₀, HasDerivAt δ (μ t • V.toFun (δ t)) t)
    (heq : γ t₀ = δ t₀) : γ =ᶠ[𝓝 t₀] δ := by
  have hV : ContDiff ℝ 1 V.toFun :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num)
  obtain ⟨K, B, hB, hLip⟩ := hV.contDiffAt.exists_lipschitzOnWith (x := γ t₀)
  let M : NNReal := ⟨‖μ t₀‖ + 1, by positivity⟩
  have hbound : ∀ᶠ t in 𝓝 t₀, ‖μ t‖ < (M : ℝ) :=
    hμ.norm.eventually_lt_const (by change ‖μ t₀‖ < ‖μ t₀‖ + 1; exact lt_add_one _)
  have hγB : ∀ᶠ t in 𝓝 t₀, γ t ∈ B :=
    (hγ.self_of_nhds.continuousAt).eventually_mem hB
  have hδB : ∀ᶠ t in 𝓝 t₀, δ t ∈ B :=
    (hδ.self_of_nhds.continuousAt).eventually_mem (heq ▸ hB)
  apply ODE_solution_unique_of_eventually
    (v := fun t x => μ t • V.toFun x) (s := fun _ => B) (K := M * K) ?_
    (hγ.and hγB) (hδ.and hδB) heq
  filter_upwards [hbound] with t ht
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist (μ t • V.toFun x) (μ t • V.toFun y) =
        ‖μ t‖ * dist (V.toFun x) (V.toFun y) := dist_smul₀ _ _ _
    _ ≤ (M : ℝ) * ((K : ℝ) * dist x y) :=
      mul_le_mul ht.le (hLip.dist_le_mul x hx y hy) dist_nonneg M.coe_nonneg
    _ = ((M * K : NNReal) : ℝ) * dist x y := by simp [mul_assoc]

/-- Integrating a scalar speed identifies a connected reparametrized solution
with the original global solution. -/
theorem scalar_speed_range_subset {V : PolynomialVectorField} {z γ : ℝ → Plane}
    (hz : IsSolution V z) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {μ : ℝ → ℝ} (hμ : ContinuousOn μ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (μ t • V.toFun (γ t)) t)
    {t₀ s₀ : ℝ} (ht₀ : t₀ ∈ I) (heq : γ t₀ = z s₀) :
    γ '' I ⊆ range z := by
  let τ : ℝ → ℝ := fun t => s₀ + ∫ u in t₀..t, μ u
  have hτ (t : ℝ) (ht : t ∈ I) : HasDerivAt τ (μ t) t := by
    apply HasDerivAt.const_add
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hμ.mono (hIc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    · exact hμ.stronglyMeasurableAtFilter hI t ht
    · exact hμ.continuousAt (hI.mem_nhds ht)
  let δ : ℝ → Plane := fun t => z (τ t)
  have hδ (t : ℝ) (ht : t ∈ I) : HasDerivAt δ (μ t • V.toFun (δ t)) t := by
    simpa only [δ, Function.comp_def] using (hz (τ t)).scomp t (hτ t ht)
  let E : Set I := {t | γ t = δ t}
  have hγc : ContinuousOn γ I := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hδc : ContinuousOn δ I := fun t ht => (hδ t ht).continuousAt.continuousWithinAt
  have hclosed : IsClosed E := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp hγc)
    (continuousOn_iff_continuous_domRestrict.mp hδc)
  have hopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hlocal := scalar_speed_unique_near (hμ.continuousAt (hI.mem_nhds t.property))
      (Filter.Eventually.mono (hI.mem_nhds t.property) fun u hu => hγ u hu)
      (Filter.Eventually.mono (hI.mem_nhds t.property) fun u hu => hδ u hu) ht
    exact continuous_subtype_val.continuousAt.eventually hlocal
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hIc
  have hE : E = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, by
    change γ t₀ = z (s₀ + ∫ u in t₀..t₀, μ u)
    simpa using heq⟩
  rintro x ⟨t, ht, rfl⟩
  refine ⟨τ t, ?_⟩
  have hmem : (⟨t, ht⟩ : I) ∈ E := by rw [hE]; exact mem_univ _
  exact hmem.symm

/-- The squared coordinate norm is positive away from zero. -/
theorem planar_square_sum_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  have hcoords : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext h.1 h.2)
  rcases hcoords with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

/-- A vector with zero determinant against a nonzero vector has an explicit scalar ratio. -/
theorem planar_smul_of_determinant_zero {v w : Plane} (hv : v ≠ 0)
    (hdet : planarDeterminant v w = 0) :
    ((w.1 * v.1 + w.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2)) • v = w := by
  have hden := ne_of_gt (planar_square_sum_pos hv)
  change v.1 * w.2 - v.2 * w.1 = 0 at hdet
  apply Prod.ext
  · change (w.1 * v.1 + w.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2) * v.1 = w.1
    field_simp
    linear_combination v.2 * hdet
  · change (w.1 * v.1 + w.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2) * v.2 = w.2
    field_simp
    linear_combination -v.1 * hdet

/-- A connected nonsingular tangent arc meeting a periodic trajectory is contained in it. -/
theorem tangent_arc_subset_periodic_orbit (V : PolynomialVectorField)
    (A : RegularBoundaryArc) (hA : A.Tangent V) (C : Set Plane)
    (hC : IsPeriodicOrbit V C) (hinter : (C ∩ A.image).Nonempty) : A.image ⊆ C := by
  obtain ⟨z, T, hz, _, _, _, hCeq⟩ := hC
  obtain ⟨x, hxC, t₀, ht₀, hγx⟩ := hinter
  obtain ⟨s₀, hs₀⟩ := hCeq ▸ hxC
  let F : ℝ → Plane := V.toFun ∘ A.curve
  let μ : ℝ → ℝ := fun t =>
    ((deriv A.curve t).1 * (F t).1 + (deriv A.curve t).2 * (F t).2) /
      ((F t).1 ^ 2 + (F t).2 ^ 2)
  have hγ : ContDiffOn ℝ 1 A.curve A.interval :=
    A.analytic.contDiffOn A.interval_open.uniqueDiffOn
  have hFc : ContinuousOn F A.interval :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp_continuousOn hγ.continuousOn
  have hdc := hγ.continuousOn_deriv_of_isOpen A.interval_open (by norm_num)
  have hμ : ContinuousOn μ A.interval := by
    apply ContinuousOn.div
    · exact (hdc.fst.mul hFc.fst).add (hdc.snd.mul hFc.snd)
    · exact (hFc.fst.pow 2).add (hFc.snd.pow 2)
    · intro t ht
      exact ne_of_gt (planar_square_sum_pos (hA t ht).1)
  have hderiv (t : ℝ) (ht : t ∈ A.interval) :
      HasDerivAt A.curve (μ t • V.toFun (A.curve t)) t := by
    have hratio := planar_smul_of_determinant_zero (hA t ht).1 (hA t ht).2
    have hd := (hγ.differentiableOn (by norm_num) t ht).differentiableAt
      (A.interval_open.mem_nhds ht) |>.hasDerivAt
    simpa only [μ, F, Function.comp_def, hratio] using hd
  rw [hCeq]
  exact scalar_speed_range_subset hz A.interval_open A.interval_connected hμ hderiv ht₀
    (hγx.trans hs₀.symm)

#print axioms scalar_speed_unique_near
#print axioms scalar_speed_range_subset
#print axioms tangent_arc_subset_periodic_orbit

end Hilbert16.BoundaryPassages
