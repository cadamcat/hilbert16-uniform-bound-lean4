import Mathlib.Data.Set.Card
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.RetainedProjection
import Hilbert16.ProjectionCount.ZeroLevelChart
import Hilbert16.ProjectionCount.ZeroLevelProjection
/-!
# Fiber points and components of equation slices

If parameter projection is injective on each component, a parameter fiber
has at most as many points as the full locus has components. In particular,
this applies to one-parameter slices of regular square analytic systems.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set
open scoped ContDiff

/-- A fiber injects into components when projection is injective on each
component of the full locus. The comparison also covers infinite sets. -/
theorem parameter_fiber_encard_le_components {r n : ℕ} {M : Set (Space (r + n))}
    (hcomp : ∀ z ∈ M, (connectedComponentIn M z).InjOn
      (parameterCoordinates (r := r) (n := n))) (q : Space r) :
    {x : Space n | Fin.append q x ∈ M}.encard ≤ (components M).encard := by
  let component : Space n → Set (Space (r + n)) :=
    fun x => connectedComponentIn M (Fin.append q x)
  apply encard_le_encard_of_injOn (f := component)
  · intro x hx
    exact ⟨Fin.append q x, hx, rfl⟩
  · intro x hx y hy hxy
    have hyC : Fin.append q y ∈ connectedComponentIn M (Fin.append q x) := by
      change Fin.append q y ∈ component x
      rw [hxy]
      exact mem_connectedComponentIn hy
    have happ : Fin.append q x = Fin.append q y :=
      hcomp (Fin.append q x) hx (mem_connectedComponentIn hx) hyC (by
        ext j
        simp [parameterCoordinates])
    ext j
    simpa using congrFun happ (Fin.natAdd r j)

/-- Every fiber of a regular equation curve has at most as many points as
the curve has connected components. -/
theorem regular_curve_fiber_encard_le_components
    {n : ℕ} {U : Set (Space (1 + n))} (hU : IsOpen U)
    (F : Space (1 + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ q x, Fin.append q x ∈ U → F (Fin.append q x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x)) (q : Space 1) :
    {x : Space n | Fin.append q x ∈ U ∧ F (Fin.append q x) = 0}.encard ≤
      (components {z | z ∈ U ∧ F z = 0}).encard :=
  parameter_fiber_encard_le_components
    (regular_curve_parameter_injOn_connectedComponentIn hU F hF hreg) q

/-- Fix the retained parameter block, leaving the other parameters and
unknowns as independent coordinates in their original order. -/
def parameterSliceMap (b r n : ℕ) (p : Space b) (y : Space (r + n)) :
    Space ((b + r) + n) :=
  regroupCoordinates b r n (p, y)

@[simp] theorem parameterSliceMap_append {b r n : ℕ} (p : Space b)
    (q : Space r) (x : Space n) :
    parameterSliceMap b r n p (Fin.append q x) = Fin.append (Fin.append p q) x := by
  apply (regroupCoordinates b r n).symm.injective
  simp [parameterSliceMap]
  ext j
  simp [parameterCoordinates]

theorem parameterSliceMap_contDiff {b r n : ℕ} (p : Space b) :
    ContDiff ℝ ∞ (parameterSliceMap b r n p) :=
  (regroupCoordinates b r n).contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The full equation locus after fixing only the retained parameter block. -/
def equationSlice (b r : ℕ) {n m : ℕ} (S : OpenSystem (b + r) n m) (p : Space b) :
    Set (Space (r + n)) :=
  parameterSliceMap b r n p ⁻¹' S.zeros

@[simp] theorem mem_equationSlice_append_iff {b r n m : ℕ}
    (S : OpenSystem (b + r) n m) (p : Space b) (q : Space r) (x : Space n) :
    Fin.append q x ∈ equationSlice b r S p ↔ x ∈ S.fiber (Fin.append p q) := by
  simp only [equationSlice, mem_preimage, parameterSliceMap_append, fiber, mem_ofPred_eq]

/-- Row regularity of a square system gives the unknown-block regularity
needed on every retained-parameter slice. -/
theorem square_equationSlice_regular {b r n : ℕ} (S : OpenSystem (b + r) n n)
    (hreg : S.RowRegular) (p : Space b) (q : Space r) (x : Space n)
    (hx : Fin.append q x ∈ equationSlice b r S p) :
    Function.Bijective
      (fderiv ℝ (fun y => S.equation (parameterSliceMap b r n p (Fin.append q y))) x) := by
  have hsurj := hreg.2 (Fin.append p q) x ((mem_equationSlice_append_iff S p q x).mp hx)
  simpa only [parameterSliceMap_append] using
    (show Function.Bijective (fderiv ℝ (fun y => S.equation (Fin.append (Fin.append p q) y)) x)
      from ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩)

/-- The points of any square-system fiber inject into the components of its
one-parameter equation slice. -/
theorem square_fiber_encard_le_equationSlice_components {b n : ℕ}
    (S : OpenSystem (b + 1) n n) (hreg : S.RowRegular) (p : Space b) (q : Space 1) :
    (S.fiber (Fin.append p q)).encard ≤ (components (equationSlice b 1 S p)).encard := by
  let ι := parameterSliceMap b 1 n p
  let U : Set (Space (1 + n)) := ι ⁻¹' S.domain
  let F : Space (1 + n) → Space n := fun y => S.equation (ι y)
  have hι : ContDiff ℝ ∞ ι := parameterSliceMap_contDiff p
  have hU : IsOpen U := S.domain_open.preimage hι.continuous
  have hF : ContDiffOn ℝ ∞ F U :=
    S.equation_analytic.contDiffOn_of_completeSpace.comp hι.contDiffOn (fun _ hy => hy)
  have hreg' : ∀ t x, Fin.append t x ∈ U → F (Fin.append t x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (Fin.append t y)) x) := by
    intro t x hx hzero
    exact square_equationSlice_regular S hreg p t x ⟨hx, hzero⟩
  have hbound := regular_curve_fiber_encard_le_components hU F hF hreg' q
  have hslice : {z | z ∈ U ∧ F z = 0} = equationSlice b 1 S p := rfl
  have hfiber : {x | Fin.append q x ∈ U ∧ F (Fin.append q x) = 0} =
      S.fiber (Fin.append p q) := by
    ext x
    exact mem_equationSlice_append_iff S p q x
  rwa [hslice, hfiber] at hbound

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.parameter_fiber_encard_le_components
#print axioms Hilbert16.ProjectionCount.regular_curve_fiber_encard_le_components
#print axioms Hilbert16.ProjectionCount.parameterSliceMap_append
#print axioms Hilbert16.ProjectionCount.square_equationSlice_regular
#print axioms Hilbert16.ProjectionCount.square_fiber_encard_le_equationSlice_components
