import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.RealLocalHomeomorph
import Hilbert16.ProjectionCount.RegularLevelChart
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Parameter projection on regular equation curves

Local graph charts make parameter projection a local homeomorphism on a
regular zero locus. For one parameter, projection is therefore injective on
each connected component.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Set Topology
open scoped ContDiff

/-- Local continuous graph charts exhibit a restricted projection as a local
homeomorphism, retaining the full ambient set in the subtype. -/
theorem isLocalHomeomorph_of_local_graphs
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Set X} (P : X → Y) (hP : Continuous P)
    (hcharts : ∀ z ∈ M, ∃ (W : Set X) (V : Set Y) (ψ : Y → X),
      IsOpen W ∧ z ∈ W ∧ IsOpen V ∧ P z ∈ V ∧ ContinuousOn ψ V ∧
      (∀ q ∈ V, ψ q ∈ M ∧ ψ q ∈ W ∧ P (ψ q) = q) ∧
      ∀ w ∈ W, w ∈ M → P w ∈ V ∧ ψ (P w) = w) :
    IsLocalHomeomorph (fun z : M => P z) := by
  classical
  intro z
  obtain ⟨W, V, ψ, hW, hzW, hV, _, hψ, hmap, hcover⟩ := hcharts z z.property
  let inverse : Y → M := fun q =>
    if hq : q ∈ V then ⟨ψ q, (hmap q hq).1⟩ else z
  have hinverse (q : Y) (hq : q ∈ V) : (inverse q : X) = ψ q := by
    simp only [inverse, dite_eq_left hq]
  have hcont : ContinuousOn inverse V := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact hψ.congr hinverse
  let e : OpenPartialHomeomorph M Y :=
    { toFun := fun w => P w
      invFun := inverse
      source := Subtype.val ⁻¹' W
      target := V
      map_source' := fun w hw => (hcover w hw w.property).1
      map_target' := fun q hq => by
        change (inverse q : X) ∈ W
        rw [hinverse q hq]
        exact (hmap q hq).2.1
      left_inv' := fun w hw => by
        apply Subtype.ext
        rw [hinverse (P w) (hcover w hw w.property).1]
        exact (hcover w hw w.property).2
      right_inv' := fun q hq => by
        change P (inverse q : X) = q
        rw [hinverse q hq]
        exact (hmap q hq).2.2
      open_source := hW.preimage continuous_subtype_val
      open_target := hV
      continuousOn_toFun := (hP.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := hcont }
  exact ⟨e, hzW, rfl⟩

/-- Unknown-block regularity makes the parameter projection a local
homeomorphism on the entire restricted zero locus. -/
theorem regular_zero_parameter_isLocalHomeomorph
    {r n : ℕ} {U : Set (Space (r + n))} (hU : IsOpen U)
    (F : Space (r + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ q x, Fin.append q x ∈ U → F (Fin.append q x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x)) :
    IsLocalHomeomorph
      (fun z : {z | z ∈ U ∧ F z = 0} => parameterCoordinates z.val) := by
  have hP : Continuous (parameterCoordinates (r := r) (n := n)) := by
    fun_prop [parameterCoordinates]
  apply isLocalHomeomorph_of_local_graphs _ hP
  intro z hz
  let q : Space r := parameterCoordinates z
  let x : Space n := fun j => z (Fin.natAdd r j)
  have hzx : Fin.append q x = z := by
    ext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [q, parameterCoordinates]
    · intro i
      simp [x]
  have hroot : Fin.append q x ∈ U := hzx.symm ▸ hz.1
  have hzero : F (Fin.append q x) = 0 := hzx.symm ▸ hz.2
  obtain ⟨W, V, ψ, hW, hzW, hWU, hV, hqV, hψ, _, hmap, hcover⟩ :=
    exists_regular_zero_level_chart hU F hF q x hroot hzero (hreg q x hroot hzero)
  refine ⟨W, V, ψ, hW, hzx ▸ hzW, hV, hqV, hψ.continuousOn, ?_, ?_⟩
  · intro t ht
    exact ⟨⟨hWU (hmap t ht).1, (hmap t ht).2.2⟩,
      (hmap t ht).1, (hmap t ht).2.1⟩
  · intro w hw hwM
    exact hcover w hw hwM.2

/-- A regular equation locus with one free parameter projects injectively on
every connected component. -/
theorem regular_curve_parameter_injOn_connectedComponentIn
    {n : ℕ} {U : Set (Space (1 + n))} (hU : IsOpen U)
    (F : Space (1 + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ q x, Fin.append q x ∈ U → F (Fin.append q x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x))
    (z : Space (1 + n)) (hz : z ∈ U ∧ F z = 0) :
    (connectedComponentIn {w | w ∈ U ∧ F w = 0} z).InjOn
      (parameterCoordinates (r := 1) (n := n)) := by
  let M : Set (Space (1 + n)) := {w | w ∈ U ∧ F w = 0}
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
  have hlocal : IsLocalHomeomorph (fun w : M => e (parameterCoordinates w.val)) :=
    e.isLocalHomeomorph.comp (regular_zero_parameter_isLocalHomeomorph hU F hF hreg)
  have hinj := real_localHomeomorph_injOn_connectedComponent hlocal (⟨z, hz⟩ : M)
  rw [connectedComponentIn_eq_image (F := M) hz]
  rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hxy
  exact congrArg Subtype.val (hinj hx' hy' (congrArg e hxy))

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.isLocalHomeomorph_of_local_graphs
#print axioms Hilbert16.ProjectionCount.regular_zero_parameter_isLocalHomeomorph
#print axioms Hilbert16.ProjectionCount.regular_curve_parameter_injOn_connectedComponentIn
