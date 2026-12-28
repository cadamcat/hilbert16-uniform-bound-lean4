import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.TerminalModels.ConstantStateEndpoints
/-! # Finite analytic state coordinates and their zero-displacement letters -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.Graphs Set Filter
open scoped Topology

export Hilbert16.Blueprint (FiniteStateCoordinateAtlas zeroDisplacementKernel emptyArgumentGraph
  stateAtlasLeftInput stateAtlasRightInput stateAtlasPairDomain stateAtlasPairDomain_open
  stateAtlasMismatch stateAtlasMismatch_analytic stateAtlasPresentation StateAtlasLiteralSystems)

def zeroDisplacementExtension : OrdinaryKernelExtension zeroDisplacementKernel where
  bounded := by
    have hset : (univ : Set (Space 0)) = {0} := by
      ext x
      simp only [mem_univ, mem_singleton_iff, true_iff]
      exact Subsingleton.elim x 0
    change Bornology.IsBounded (univ : Set (Space 0))
    rw [hset]
    exact Bornology.isBounded_singleton
  domain := univ
  domain_open := isOpen_univ
  closure_inside := subset_univ _
  extension := fun _ => 0
  analytic := analyticOnNhd_const
  identity := fun _ _ => rfl

@[simp] theorem stateAtlasLeftInput_append {r : ℕ} (p : Space r) (e : Space 4) :
    stateAtlasLeftInput r (Fin.append p e) = Fin.append p (planeCoordinates (leftEndpoint e)) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [stateAtlasLeftInput]
  · fin_cases i <;> simp [stateAtlasLeftInput, planeCoordinates, leftEndpoint]

@[simp] theorem stateAtlasRightInput_append {r : ℕ} (p : Space r) (e : Space 4) :
    stateAtlasRightInput r (Fin.append p e) = Fin.append p (planeCoordinates (rightEndpoint e)) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [stateAtlasRightInput]
  · fin_cases i <;> simp [stateAtlasRightInput, planeCoordinates, rightEndpoint]

def stateAtlasLetter {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P)
    (S : StateAtlasLiteralSystems C) (i j : Fin C.count) : TerminalLetter where
  parameterCount := C.parameterCount
  argumentCount := 0
  parameter := C.parameter
  presentation := stateAtlasPresentation C i j
  certificate := .ordinary zeroDisplacementExtension
  expressionSystem := S.system i j

#print axioms stateAtlasLetter

end Hilbert16.TerminalModels
