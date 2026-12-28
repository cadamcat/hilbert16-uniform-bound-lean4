import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.RegionCalculus
/-! # Exact directional derivatives through an affine input map -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology ContDiff

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- At the actual base point, every argument of the iterated
derivative is transported by the linear part of an affine map. -/
theorem iteratedFDeriv_affine_at (f : B → C) (L : A →L[ℝ] B) (c : B)
    (x : A) (j : ℕ) (smooth : ContDiffAt ℝ j f (c + L x)) :
    iteratedFDeriv ℝ j (fun y => f (c+L y)) x =
      (iteratedFDeriv ℝ j f (c+L x)).compContinuousLinearMap (fun _ => L) := by
  have smooth' : ContDiffAt ℝ j (fun z => f (c+z)) (L x) :=
    smooth.comp (L x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨t,ht,openT,inside⟩ := mem_nhds_iff.mp (smooth'.eventually (natCast_ne_infty j))
  have on : ContDiffOn ℝ j (fun z => f (c+z)) t :=
    fun z hz => (show ContDiffAt ℝ j (fun z => f (c+z)) z from ht hz).contDiffWithinAt
  have openL : IsOpen (L ⁻¹' t) := openT.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right on openT.uniqueDiffOn openL.uniqueDiffOn inside
    (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j openL (show x ∈ L ⁻¹' t from inside),
    iteratedFDerivWithin_of_isOpen j openT inside] at eq
  have comp : (fun y => f (c+L y)) = (fun z => f (c+z)) ∘ L := rfl
  rw [comp,eq,iteratedFDeriv_comp_add_left]

/-- Only one retained direction is varied. If it is killed by the
linear part of the input map, all positive directional derivatives
of the composite vanish at that point. -/
theorem iteratedFDeriv_affine_zero_direction (f : B → C) (L : A →L[ℝ] B) (c : B)
    (x v : A) (j : ℕ) (hj : 0 < j) (smooth : ContDiffAt ℝ j f (c+L x))
    (zero : L v = 0) :
    iteratedFDeriv ℝ j (fun y => f (c+L y)) x (fun _ => v) = 0 := by
  rw [iteratedFDeriv_affine_at f L c x j smooth]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,zero]
  exact ContinuousMultilinearMap.map_coord_zero _ (⟨0,hj⟩ : Fin j) rfl

#print axioms iteratedFDeriv_affine_at
#print axioms iteratedFDeriv_affine_zero_direction

end Hilbert16.CleanRoom
