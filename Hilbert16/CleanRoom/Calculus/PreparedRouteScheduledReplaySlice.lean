import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.ReplayMap
/-! # Derivative bounds in the physical block coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Metric Set Hilbert16.Blueprint
open scoped ContDiff

/-- Coordinate contractions in the source and image preserve the
fixed forward derivative bounds on a frozen affine slice.
Source: `05-elimination.tex:84–98,184–218,797–806`. -/
theorem scheduled_product_slice_jets {N M : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Space N → Space M) (U : Set (Space N)) (openU : IsOpen U)
    (order : ℕ) (smooth : ContDiffOn ℝ order f U)
    (pack : V →L[ℝ] Space N) (project : Space M →L[ℝ] V) (offset : Space N)
    (packBound : ‖pack‖ ≤ 1) (projectBound : ‖project‖ ≤ 1)
    (x : V) (inside : offset + pack x ∈ U) :
    ContDiffAt ℝ order (fun y => project (f (offset + pack y))) x ∧
    ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun y => project (f (offset + pack y))) x‖ ≤
      ‖iteratedFDeriv ℝ j f (offset + pack x)‖ := by
  let shift (z : Space N) := offset + z
  let V := shift ⁻¹' U
  have smoothShift : ContDiff ℝ order shift := contDiff_const.add contDiff_id
  have openV : IsOpen V := openU.preimage smoothShift.continuous
  let W := pack ⁻¹' V
  have openW : IsOpen W := openV.preimage pack.continuous
  have inV : pack x ∈ V := inside
  have inW : x ∈ W := inV
  have shifted : ContDiffOn ℝ order (f ∘ shift) V :=
    smooth.comp smoothShift.contDiffOn fun _ hz => hz
  have packed : ContDiffAt ℝ order ((f ∘ shift) ∘ pack) x :=
    (shifted.contDiffAt (openV.mem_nhds inV)).comp x pack.contDiff.contDiffAt
  refine ⟨project.contDiff.contDiffAt.comp x packed, ?_⟩
  intro j hj
  have finite : (j : ℕ∞ω) ≤ order := by exact_mod_cast hj
  have packJet : ‖iteratedFDeriv ℝ j ((f ∘ shift) ∘ pack) x‖ ≤
      ‖iteratedFDeriv ℝ j f (offset + pack x)‖ := by
    rw [← iteratedFDerivWithin_of_isOpen j openW inW,
      pack.iteratedFDerivWithin_comp_right shifted openV.uniqueDiffOn openW.uniqueDiffOn inV finite,
      iteratedFDerivWithin_of_isOpen j openV inV]
    change ‖(iteratedFDeriv ℝ j (fun z => f (offset + z)) (pack x)).compContinuousLinearMap _‖ ≤ _
    rw [iteratedFDeriv_comp_add_left]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) packBound)
  exact (project.norm_iteratedFDeriv_comp_left packed finite).trans
    ((mul_le_of_le_one_left (norm_nonneg _) projectBound).trans packJet)

#print axioms scheduled_product_slice_jets

end Hilbert16.CleanRoom.Route
