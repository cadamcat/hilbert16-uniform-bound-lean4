import Hilbert16.Blueprint.FlagCalculus.BandCompatibilityWitness
import Hilbert16.Blueprint.FlagCalculus.CompatibleContourProofs
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
/-! # Actual one-scale source geometries in a fixed ordinary strip -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- All one-scale angular points eventually lie in any fixed positive
horizontal strip, by the original rate and angular-width bounds. -/
theorem AngularGeometry.single_tail_width {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (width : ℝ) (hwidth : 0 < width) :
    ∃ s : ℝ, G.commonStart ≤ s ∧ ∀ sign z,
      z ∈ (G.room sign 0).domain → s ≤ z.re → |z.im| < width := by
  have hlim : Tendsto (fun u => G.constant / P.rate 0 u) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      (G.rate_diverges 0).inv_tendsto_atTop.const_mul G.constant
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hlim.eventually (isOpen_Iio.mem_nhds hwidth))
  exact ⟨max G.commonStart s, le_max_left _ _, fun sign z hz hfar =>
    lt_of_le_of_lt (G.angular_width sign 0 z hz)
      (hs z.re ((le_max_right _ _).trans hfar))⟩

/-- A full original exponential geometry is chosen BEFORE the target
family, with prescribed finite order, side weight, join ceiling and a
fixed strip for ordinary interpolation. Actual compatible contour proofs
supply the geometry; only its left boundary is moved farther out.
Source: 02-flags.tex:366–407,581–727; 03-separation.tex:78–112. -/
theorem oneScaleSourceGeometry (N : ℕ) (weight : ℝ) (hweight : 0 < weight)
    (epsilonCeiling : Fin 1 → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (width : ℝ) (hwidth : 0 < width) :
    ∃ q : ℕ, ∃ G : AngularGeometry (singleFreePath q),
      N ≤ G.jetOrder ∧ weight ≤ G.sideWeight ∧
      (∀ j, G.epsilon j ≤ epsilonCeiling j) ∧
      (∀ sign j l z, z ∈ (G.room sign j).domain → (G.determination sign j).background z l = 0) ∧
      (∀ sign j z, z ∈ (G.room sign j).domain → |z.im| < width) := by
  obtain ⟨q, H, hcompatible, _⟩ := single_band_compatibility_nonvacuity N
  obtain ⟨B⟩ := flag_buffered_contours_of_compatible H (by norm_num) weight 2 hweight
    (by norm_num) epsilonCeiling hepsilon ⟨_, hcompatible⟩
  obtain ⟨s, hs, hthin⟩ := B.geometry.single_tail_width width hwidth
  obtain ⟨G, _, hdet, _, hweight', _, hepsilon', _, _, horder, _, _, _, hdomain, _, _⟩ :=
    angular_start_restriction_proof 1 1 singleFreeSignature (singleFreePath q) B.geometry s hs
  refine ⟨q, G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [horder]
    exact B.order
  · rw [hweight']
    exact B.side_weight
  · intro j
    rw [hepsilon']
    exact B.epsilon_bound j
  · intro sign j l z hz
    rw [hdet, B.determination sign j]
    rfl
  · intro sign j z hz
    rw [hdomain sign j] at hz
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hthin sign z hz.1 hz.2.le

#print axioms AngularGeometry.single_tail_width
#print axioms oneScaleSourceGeometry

end Hilbert16.Blueprint
