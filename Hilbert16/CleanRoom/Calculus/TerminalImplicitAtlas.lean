import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
/-! # The terminal atlas of the limiting ordinary graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open scoped ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- At the terminal edge the new sheet is the limiting ordinary solution
on the full inverse image of its ordinary domain. Every retained lift
reads the same solution, independently of the free arguments.
Source: `04-calculus.tex:923–925,1074–1075`. -/
def terminalImplicitAtlas (Lift : Type) (L : OrdinaryImplicitLimit P) : LiftedVectorFunction Lift (n + k) q := by
  let ordinary : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i)
  let unknown : ComplexSpace (n + q) →L[ℂ] ComplexSpace q :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i)
  refine {
    Representative := Lift
    tag := id
    domain := fun _ => ordinary ⁻¹' L.complexDomain
    domain_open := fun _ => L.complex_open.preimage ordinary.continuous
    value := fun _ y => unknown (L.complexInput (ordinary y))
    smooth := fun _ y hy => ?_
    overlap := fun _ _ _ _ _ => rfl }
  have root := (unknown.analyticAt _).comp ((L.complex_analytic _ hy).comp (ordinary.analyticAt y))
  exact (root.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

@[simp] theorem terminalImplicitAtlas_domain (Lift : Type) (L : OrdinaryImplicitLimit P)
    (r : Lift) (y : ComplexSpace (n + k)) :
    y ∈ (terminalImplicitAtlas Lift L).domain r ↔
      (fun j => y (Fin.castAdd k j)) ∈ L.complexDomain := Iff.rfl

@[simp] theorem terminalImplicitAtlas_value (Lift : Type) (L : OrdinaryImplicitLimit P)
    (r : Lift) (y : ComplexSpace (n + k)) :
    (terminalImplicitAtlas Lift L).value r y =
      fun j => L.complexInput (fun i => y (Fin.castAdd k i)) (Fin.natAdd n j) := rfl

/-- The terminal mark is available at every input whose ordinary part is
in the limiting chart. Source: `04-calculus.tex:923–925,1074–1075`. -/
def terminalImplicitAtlas.representative {Lift : Type} (L : OrdinaryImplicitLimit P)
    (r : Lift) {y : ComplexSpace (n + k)} (hy : (fun j => y (Fin.castAdd k j)) ∈ L.complexDomain) :
    VectorRepresentativeAt (terminalImplicitAtlas Lift L) r y :=
  ⟨r, (terminalImplicitAtlas_domain Lift L r y).mpr hy, rfl⟩

#print axioms terminalImplicitAtlas
#print axioms terminalImplicitAtlas_domain
#print axioms terminalImplicitAtlas_value
#print axioms terminalImplicitAtlas.representative

end Hilbert16.CleanRoom
