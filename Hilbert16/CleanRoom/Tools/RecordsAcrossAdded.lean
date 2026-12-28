import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # Inverse records across the added free scales

A layout holds the free inputs of its base at their values at the anchors. The
free inputs of the base which are not inputs of the original problem are free
scales added before the recipe; for the recipe they are exogenous, and the
inverse first derivatives of its records in the exogenous inputs, at fixed
physical inputs, are small on a power-sized neighborhood which counts them.
So the bound is asked at every value of the added free scales in a power box
about the anchor values, the original free inputs held at the anchor; the power
of the box is fixed before the record accuracy. The bound is pointwise: the
derivative of the records after the inverse of the derivative of the square, in
the exogenous directions, at every point of a power ball about the anchor.
Source: `05-elimination.tex:84–98,498–499,636–653,950–962`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

namespace Layout

variable (L : Layout C e r)

/-- Substitute the independent coordinates, the old free inputs at given values. -/
def assembleAt (g : Space X.k) (z : Space (X.n + e)) : Space (E.n + E.k) :=
  fun i => Fin.append z g (L.perm.symm i)

/-- The square at given values of the old free inputs. -/
def squareAt (g : Space X.k) (z : Space (X.n + e)) : Space (X.n + e) :=
  Fin.append (X.field.ordinaryInput (C.input (L.assembleAt g z))) (unknownBlock z)

/-- The records at given values of the old free inputs. -/
def outputAt (g : Space X.k) (z : Space (X.n + e)) : Space r := L.record (L.assembleAt g z)

/-- The values of the old free inputs at the anchors. -/
def frozenValue (_L : Layout C e r) (a : ℕ) : Space X.k := X.field.freeInput (X.anchors.point (C.index a))

theorem assembleAt_frozen (a : ℕ) : L.assembleAt (L.frozenValue a) = L.assemble a := rfl

theorem squareAt_frozen (a : ℕ) : L.squareAt (L.frozenValue a) = L.square a := rfl

theorem outputAt_frozen (a : ℕ) : L.outputAt (L.frozenValue a) = L.output a := rfl

/-- The derivative of the records in the exogenous directions at fixed physical
inputs, at a point and given values of the old free inputs. -/
def pointRecords (g : Space X.k) (z : Space (X.n + e)) : Space e →L[ℝ] Space r :=
  fderiv ℝ (L.outputAt g) z ∘L ((fderiv ℝ (L.squareAt g) z).inverse ∘L
    ((appendCoordinates X.n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space X.n) (Space e)))

/-- The inverse records are small at every value of the added free scales in a
power box about the anchor values, the original free inputs at the anchor, and
at every point of a power ball about the anchor in the domain at which the
square is invertible. -/
def RecordsAcrossAdded (ρ : ℕ → ℝ) (π accuracy : ℕ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop, ∀ g : Space X.k,
    (∀ j, g (X.oldFree j) = L.frozenValue a (X.oldFree j)) →
    (∀ j, dist (g j) (L.frozenValue a j) < c * ρ a ^ π) →
    ∀ z ∈ ball (L.anchor a) (c * ρ a ^ π), L.assembleAt g z ∈ E.field.core.realDomain →
      (fderiv ℝ (L.squareAt g) z).IsInvertible →
      ‖L.pointRecords g z‖ ≤ K * ρ a ^ accuracy

variable {L}

/-- A layout without records has small inverse records everywhere. -/
theorem recordsAcrossAdded_empty (L : Layout C e 0) {ρ : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 ≤ ρ a)
    (π accuracy : ℕ) : L.RecordsAcrossAdded ρ π accuracy := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [pos] with a ha g _ _ z _ _ _
  have zero : L.pointRecords g z = 0 := ContinuousLinearMap.ext fun v => Subsingleton.elim _ _
  rw [zero, norm_zero, one_mul]
  exact pow_nonneg ha _

end Layout

#print axioms Layout.assembleAt_frozen
#print axioms Layout.squareAt_frozen
#print axioms Layout.outputAt_frozen
#print axioms Layout.recordsAcrossAdded_empty

end Hilbert16.CleanRoom
