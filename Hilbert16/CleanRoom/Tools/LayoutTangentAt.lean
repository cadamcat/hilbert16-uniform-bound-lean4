import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompositePointRecords
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
/-! # Layout tangents at given free inputs

At each fixed value of the old free inputs, the square and record
Jacobians are coordinate readings of the same input tangent. The
linear part of assembly is common to all values of the free inputs.
Source: `05-elimination.tex:84–98,334–352,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)
  {g : Space X.k} {z : Space (X.n + e)}

theorem assembleAt_affine (g : Space X.k) (z : Space (X.n + e)) :
    L.assembleAt g z = L.assembleAt g 0 + L.assembleLinear z := by
  simpa only [zero_add] using L.assembleAt_add g 0 z

theorem hasFDerivAt_assembleAt (g : Space X.k) (z : Space (X.n + e)) :
    HasFDerivAt (L.assembleAt g) L.assembleLinear z := by
  rw [funext (L.assembleAt_affine g)]
  exact L.assembleLinear.hasFDerivAt.const_add _

/-- The full input tangent at any value of the old free inputs. -/
def tangentAt (g : Space X.k) (z : Space (X.n + e)) :
    Space (X.n + e) →L[ℝ] Space (I.n + I.k) :=
  fderiv ℝ (C.atStart ∘ L.assembleAt g) z

theorem has_tangentAt (inside : L.assembleAt g z ∈ E.field.core.realDomain) :
    HasFDerivAt (C.atStart ∘ L.assembleAt g) (L.tangentAt g z) z := by
  have d := (C.earlier.analytic_input _ inside).differentiableAt
  exact (d.comp z (L.hasFDerivAt_assembleAt g z).differentiableAt).hasFDerivAt

theorem squareAt_eq (g : Space X.k) :
    L.squareAt g = coordinateSelector (𝕜 := ℝ) L.squarePosition ∘ C.atStart ∘ L.assembleAt g := by
  funext z j
  induction j using Fin.addCases with
  | left j =>
    change Fin.append (X.field.ordinaryInput (C.input (L.assembleAt g z))) (unknownBlock z)
      (Fin.castAdd e j) = C.atStart (L.assembleAt g z) (L.squarePosition (Fin.castAdd e j))
    simp only [Fin.append_left, squarePosition, Fin.addCases_left]
    change C.retention.project (C.atStart (L.assembleAt g z)) (Fin.castAdd X.k j) = _
    rw [Retention.project, Fin.append_left]
  | right j =>
    change Fin.append (X.field.ordinaryInput (C.input (L.assembleAt g z))) (unknownBlock z)
      (Fin.natAdd X.n j) = C.atStart (L.assembleAt g z) (L.squarePosition (Fin.natAdd X.n j))
    rw [Fin.append_right, squarePosition, Fin.addCases_right, C.read_retained (L.passive j)]
    simp only [assembleAt, Equiv.symm_apply_apply, Fin.append_left, unknownBlock]

theorem squareAt_tangent (inside : L.assembleAt g z ∈ E.field.core.realDomain)
    (v : Space (X.n + e)) (j : Fin (X.n + e)) :
    fderiv ℝ (L.squareAt g) z v j = L.tangentAt g z v (L.squarePosition j) := by
  rw [L.squareAt_eq, ((coordinateSelector (𝕜 := ℝ) L.squarePosition).hasFDerivAt.comp z
    (L.has_tangentAt inside)).fderiv]
  rfl

theorem outputAt_tangent (inside : L.assembleAt g z ∈ E.field.core.realDomain)
    (v : Space (X.n + e)) (j : Fin r) :
    fderiv ℝ (L.outputAt g) z v j = L.tangentAt g z v (L.records j) := by
  have read : L.outputAt g = coordinateSelector (𝕜 := ℝ) L.records ∘ C.atStart ∘ L.assembleAt g := rfl
  rw [read, ((coordinateSelector (𝕜 := ℝ) L.records).hasFDerivAt.comp z (L.has_tangentAt inside)).fderiv]
  rfl

#print axioms assembleAt_affine
#print axioms hasFDerivAt_assembleAt
#print axioms has_tangentAt
#print axioms squareAt_eq
#print axioms squareAt_tangent
#print axioms outputAt_tangent

end Hilbert16.CleanRoom.Layout
