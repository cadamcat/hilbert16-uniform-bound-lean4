import Mathlib.Analysis.Calculus.Deriv.Slope
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.BoundaryPassages.Crossings
import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.BoundaryPassages.SideChanges
import Hilbert16.BoundaryPassages.Tangency
import Hilbert16.Challenge
/-! # Defining functions and oriented periodic crossings -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The determinant against a fixed vector, as a continuous linear functional. -/
def determinantFunctional (v : Plane) : Plane →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem determinantFunctional_apply (v w : Plane) :
    determinantFunctional v w = planarDeterminant v w := rfl

/-- Positive derivative at a zero gives opposite strict signs on its two sides. -/
theorem local_signs_of_positive_derivative {f : ℝ → ℝ} {d t : ℝ}
    (hf : HasDerivAt f d t) (hzero : f t = 0) (hd : 0 < d) :
    ∃ ε > 0, (∀ u ∈ Ioo (t - ε) t, f u < 0) ∧
      (∀ u ∈ Ioo t (t + ε), 0 < f u) := by
  have hpos : ∀ᶠ u in 𝓝[≠] t, 0 < slope f t u :=
    hf.tendsto_slope.eventually (Ioi_mem_nhds hd)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hpos)
  refine ⟨ε, hε, ?_, ?_⟩
  · intro u hu
    have hball : u ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have h := hεs u hball (show u ∈ ({t} : Set ℝ)ᶜ from ne_of_lt hu.2)
    rw [slope_def_field, hzero, sub_zero] at h
    rcases div_pos_iff.mp h with h | h
    · linarith [h.2, hu.2]
    · exact h.1
  · intro u hu
    have hball : u ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have h := hεs u hball (show u ∈ ({t} : Set ℝ)ᶜ from ne_of_gt hu.1)
    rw [slope_def_field, hzero, sub_zero] at h
    rcases div_pos_iff.mp h with h | h
    · exact h.1
    · linarith [h.2, hu.1]

/-- A positive local defining function detects entry when its pullback derivative is positive. -/
theorem entry_of_positive_defining_derivative {U : Set Plane} {ρ : Plane → ℝ}
    {γ : ℝ → Plane} {t d : ℝ} (hγ : ContinuousAt γ t)
    (hside : ∀ᶠ w in 𝓝 (γ t), w ∈ U ↔ 0 < ρ w)
    (hd : HasDerivAt (ρ ∘ γ) d t) (hzero : ρ (γ t) = 0) (hpos : 0 < d) :
    ∃ ε > 0, (∀ u ∈ Ioo (t - ε) t, γ u ∉ U) ∧
      (∀ u ∈ Ioo t (t + ε), γ u ∈ U) := by
  obtain ⟨ε, hε, hleft, hright⟩ := local_signs_of_positive_derivative hd hzero hpos
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp (hγ.eventually hside)
  refine ⟨min ε δ, lt_min hε hδ, ?_, ?_⟩
  · intro u hu hU
    have hball : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right ε δ
      constructor <;> linarith [hu.1, hu.2]
    have hneg := hleft u ⟨by linarith [hu.1, min_le_left ε δ], hu.2⟩
    exact (not_lt_of_gt hneg) ((hδs u hball).mp hU)
  · intro u hu
    have hball : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right ε δ
      constructor <;> linarith [hu.1, hu.2]
    exact (hδs u hball).mpr (hright u ⟨hu.1, by linarith [hu.2, min_le_left ε δ]⟩)

/-- A negative pullback derivative detects exit. -/
theorem exit_of_negative_defining_derivative {U : Set Plane} {ρ : Plane → ℝ}
    {γ : ℝ → Plane} {t d : ℝ} (hγ : ContinuousAt γ t)
    (hside : ∀ᶠ w in 𝓝 (γ t), w ∈ U ↔ 0 < ρ w)
    (hd : HasDerivAt (ρ ∘ γ) d t) (hzero : ρ (γ t) = 0) (hneg : d < 0) :
    ∃ ε > 0, (∀ u ∈ Ioo (t - ε) t, γ u ∈ U) ∧
      (∀ u ∈ Ioo t (t + ε), γ u ∉ U) := by
  obtain ⟨ε, hε, hleft, hright⟩ := local_signs_of_positive_derivative hd.neg
    (by simpa only [Pi.neg_apply, Function.comp_def, hzero, neg_zero]) (neg_pos.mpr hneg)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp (hγ.eventually hside)
  refine ⟨min ε δ, lt_min hε hδ, ?_, ?_⟩
  · intro u hu
    have hball : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right ε δ
      constructor <;> linarith [hu.1, hu.2]
    apply (hδs u hball).mpr
    have hpos := hleft u ⟨by linarith [hu.1, min_le_left ε δ], hu.2⟩
    change -ρ (γ u) < 0 at hpos
    linarith
  · intro u hu hU
    have hball : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right ε δ
      constructor <;> linarith [hu.1, hu.2]
    have hneg' := hright u ⟨hu.1, by linarith [hu.2, min_le_left ε δ]⟩
    have hpos := (hδs u hball).mp hU
    change 0 < -ρ (γ u) at hneg'
    linarith

/-- Local positive defining functions for the bounded side, with one orientation
choice shared by the entire periodic curve. -/
def CoherentPeriodicDefiningFunctions (z : ℝ → Plane) : Prop :=
  ∃ forward : Bool, ∀ s : ℝ, ∃ ρ : Plane → ℝ,
    HasFDerivAt ρ (clockSign forward • determinantFunctional (deriv z s)) (z s) ∧
    ρ (z s) = 0 ∧
    ∀ᶠ w in 𝓝 (z s), w ∈ periodicInside z ↔ 0 < ρ w

/-- The coherent local defining-function assertion for simple regular periodic curves. -/
def RegularPeriodicDefiningFunctions : Prop :=
  ∀ (z : ℝ → Plane) (T : ℝ), 0 < T → ContDiff ℝ 1 z →
    Function.Periodic z T → Set.InjOn z (Ico 0 T) →
    (∀ s, deriv z s ≠ 0) → CoherentPeriodicDefiningFunctions z

/-- Coherent local defining functions imply the pure oriented crossing principle. -/
theorem oriented_simple_periodic_crossings_of_defining_functions
    (hfunctions : RegularPeriodicDefiningFunctions) : OrientedSimplePeriodicCrossings := by
  intro z γ T I hT hz hperiodic hsimple hregular hI hIc hγ _ _ hsign
  obtain ⟨forward, hfunctions⟩ := hfunctions z T hT hz hperiodic hsimple hregular
  have hfront := periodicInside_frontier hT hz.continuous hperiodic hsimple
  have hopen := periodicInside_isOpen hT hz.continuous hperiodic hsimple
  have hγd (t : ℝ) (ht : t ∈ I) : HasDerivAt γ (deriv γ t) t :=
    ((hγ.differentiableOn (by norm_num)) t ht).differentiableAt (hI.mem_nhds ht) |>.hasDerivAt
  have hproducts :
      (∀ s t, t ∈ I → z s = γ t →
        0 < clockSign forward * planarDeterminant (deriv z s) (deriv γ t)) ∨
      (∀ s t, t ∈ I → z s = γ t →
        clockSign forward * planarDeterminant (deriv z s) (deriv γ t) < 0) := by
    cases forward <;> rcases hsign with hpos | hneg
    · right; intro s t ht heq; simpa [clockSign] using hpos s t ht heq
    · left; intro s t ht heq; simpa [clockSign] using hneg s t ht heq
    · left; intro s t ht heq; simpa [clockSign] using hpos s t ht heq
    · right; intro s t ht heq; simpa [clockSign] using hneg s t ht heq
  have hsub : (I ∩ γ ⁻¹' frontier (periodicInside z)).Subsingleton := by
    rcases hproducts with hpos | hneg
    · apply uniform_entry_frontier_preimage_subsingleton hopen hIc hγ.continuousOn
      intro t ht htf
      rw [hfront] at htf
      obtain ⟨s, hs⟩ := htf
      obtain ⟨ρ, hρ, hρzero, hρside⟩ := hfunctions s
      have hd := hρ.comp_hasDerivAt_of_eq t (hγd t ht) hs
      apply entry_of_positive_defining_derivative (hγd t ht).continuousAt
        (hs ▸ hρside) hd (by simpa only [hs] using hρzero)
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul, determinantFunctional_apply]
        using hpos s t ht hs
    · apply uniform_exit_frontier_preimage_subsingleton hopen hIc hγ.continuousOn
      intro t ht htf
      rw [hfront] at htf
      obtain ⟨s, hs⟩ := htf
      obtain ⟨ρ, hρ, hρzero, hρside⟩ := hfunctions s
      have hd := hρ.comp_hasDerivAt_of_eq t (hγd t ht) hs
      apply exit_of_negative_defining_derivative (hγd t ht).continuousAt
        (hs ▸ hρside) hd (by simpa only [hs] using hρzero)
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul, determinantFunctional_apply]
        using hneg s t ht hs
  intro x hx y hy
  obtain ⟨t, ht, htx⟩ := hx.2
  obtain ⟨u, hu, huy⟩ := hy.2
  have hte : t ∈ I ∩ γ ⁻¹' frontier (periodicInside z) :=
    ⟨ht, by rw [Set.mem_preimage, hfront, htx]; exact hx.1⟩
  have hue : u ∈ I ∩ γ ⁻¹' frontier (periodicInside z) :=
    ⟨hu, by rw [Set.mem_preimage, hfront, huy]; exact hy.1⟩
  exact htx.symm.trans ((congrArg γ (hsub hte hue)).trans huy)

/-- Both boundary-arc assertions follow once coherent signed defining functions are supplied. -/
theorem boundary_arc_crossings_of_defining_functions
    (hfunctions : RegularPeriodicDefiningFunctions) (V : PolynomialVectorField)
    (A : RegularBoundaryArc) :
    (A.Transverse V → ∀ C, IsPeriodicOrbit V C → (C ∩ A.image).Subsingleton) ∧
    (A.Tangent V → ∀ C, IsPeriodicOrbit V C →
      (C ∩ A.image).Nonempty → A.image ⊆ C) := by
  constructor
  · exact transverse_crossings_of_oriented_crossings
      (oriented_simple_periodic_crossings_of_defining_functions hfunctions) V A
  · exact tangent_arc_subset_periodic_orbit V A

#print axioms local_signs_of_positive_derivative
#print axioms oriented_simple_periodic_crossings_of_defining_functions
#print axioms boundary_arc_crossings_of_defining_functions

end Hilbert16.BoundaryPassages
