import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.PrefixSupport
/-!
# Actual inverse and Taylor atoms on overlapping old rooms

The inverse is compared by its genuine ordinary linear tensor and exact
inverse identities. No agreement of arbitrary off-room extensions is
needed. All unknown derivatives precede graph restriction.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m}
  {C D : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C} {J' : FiniteOuterTaylorSystem D}

namespace AmbientOuterTaylorSystem

variable (A : AmbientOuterTaylorSystem J) (A' : AmbientOuterTaylorSystem J')

/-- The ordinary linear tensor is the actual independent unknown
Jacobian, including its full finite coordinate contraction. -/
theorem jacobian_value
    (v : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube) (i : Fin q) :
    (A.equation.jacobian v) i z =
      ∑ color : Fin 1 → Fin q, A.atomValue (.tensor 0 1 color i) z * ∏ t, v (color t) z := by
  have h := A.tensor_apply 0 1 (fun _ => v) i z hz
  rw [A.equation.ordinary_linear] at h
  exact h

/-- Actual original old representatives determine every common tensor
atom exactly, including the deliberately zero ordinary constant. -/
theorem tensor_atom_overlap (lift : C.lift = D.lift) (a : ℝ)
    (ha : a ∈ insert 0 C.terms) (ha' : a ∈ insert 0 D.terms)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    A.atomValue (.tensor a h color i) z = A'.atomValue (.tensor a h color i) z := by
  simp only [atomValue]
  rw [C.unknown_jet_overlap D lift a ha ha' z hz i (List.ofFn color)]

/-- The actual pointwise Jacobian depends only on the common old zero
child germ and the actual argument values at that point. -/
theorem jacobian_value_overlap (lift : C.lift = D.lift)
    (v w : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube)
    (values : ∀ i, v i z = w i z) (i : Fin q) :
    (A.equation.jacobian v) i z = (A'.equation.jacobian w) i z := by
  rw [A.jacobian_value v z hz.1 i, A'.jacobian_value w z hz.2 i]
  apply Finset.sum_congr rfl
  intro color _
  rw [A.tensor_atom_overlap A' lift 0 (by simp) (by simp) 1 color i z hz]
  congr 1
  exact Finset.prod_congr rfl (fun t _ => values (color t))

/-- Exact inverse identities and finite pointwise basis expansion compare
the actual inverse values. The function-ring maps may have different
extensions away from their genuine old rooms. -/
theorem inverse_value_overlap (lift : C.lift = D.lift)
    (v w : Fin q → (ComplexSpace (n + k) × ComplexSpace q) → ℂ)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube)
    (values : ∀ i, v i z = w i z) (i : Fin q) :
    (A.equation.jacobian.symm v) i z = (A'.equation.jacobian.symm w) i z := by
  have himage : ∀ j, (A'.equation.jacobian (A.equation.jacobian.symm v)) j z = w j z := by
    intro j
    calc
      _ = (A.equation.jacobian (A.equation.jacobian.symm v)) j z :=
        (A.jacobian_value_overlap A' lift _ _ z hz (fun _ => rfl) j).symm
      _ = v j z := congrArg (fun f => f j z) (A.equation.jacobian.apply_symm_apply v)
      _ = w j z := values j
  calc
    _ = (A'.equation.jacobian.symm
        (A'.equation.jacobian (A.equation.jacobian.symm v))) i z :=
      (congrArg (fun f => f i z) (A'.equation.jacobian.symm_apply_apply _)).symm
    _ = _ := by
      rw [A'.inverse_apply, A'.inverse_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [himage j]

/-- Every actual inverse matrix entry is intrinsic to the original old
lifted zero child. -/
theorem inverse_atom_overlap (lift : C.lift = D.lift) (i j : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    A.atomValue (.inverse i j) z = A'.atomValue (.inverse i j) z :=
  A.inverse_value_overlap A' lift _ _ z hz (fun _ => rfl) i

/-- Equal inverse atoms on the actual open overlap give equal germs,
independently of each finite room's cutoffs. -/
theorem inverse_atom_germ (lift : C.lift = D.lift) (i j : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    A.atomValue (.inverse i j) =ᶠ[𝓝 z] A'.atomValue (.inverse i j) := by
  filter_upwards [(C.outer.tube_open.inter D.outer.tube_open).mem_nhds hz] with v hv
  exact A.inverse_atom_overlap A' lift i j v hv

/-- The finite unknown Taylor atoms are likewise actual common germs. -/
theorem tensor_atom_germ (lift : C.lift = D.lift) (a : ℝ)
    (ha : a ∈ insert 0 C.terms) (ha' : a ∈ insert 0 D.terms)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    A.atomValue (.tensor a h color i) =ᶠ[𝓝 z] A'.atomValue (.tensor a h color i) := by
  filter_upwards [(C.outer.tube_open.inter D.outer.tube_open).mem_nhds hz] with v hv
  exact A.tensor_atom_overlap A' lift a ha ha' h color i v hv

end AmbientOuterTaylorSystem

#print axioms AmbientOuterTaylorSystem.jacobian_value
#print axioms AmbientOuterTaylorSystem.tensor_atom_overlap
#print axioms AmbientOuterTaylorSystem.jacobian_value_overlap
#print axioms AmbientOuterTaylorSystem.inverse_value_overlap
#print axioms AmbientOuterTaylorSystem.inverse_atom_overlap
#print axioms AmbientOuterTaylorSystem.inverse_atom_germ
#print axioms AmbientOuterTaylorSystem.tensor_atom_germ

end Hilbert16.Blueprint
