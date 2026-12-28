import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
/-! # Exact projections through logarithmic coordinate changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The backgrounds of this flag are linear ordinary functions, with zero
rows at free nodes. Source: 02-flags.tex:109–133. -/
def LinearFlagBackground {s k n : ℕ} {F : FlagSignature s k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space s) : Prop :=
  (∀ q, A.sequence.background q = B (A.ordinary q)) ∧
    ∀ t j, B t (F.freeNode j) = 0

/-- The exact real logarithmic relations, on the full ordinary and scale
tuple. Source: 02-flags.tex:25–49,109–133. -/
def LinearFlagGraph {s k n : ℕ} (F : FlagSignature s k)
    (B : Space n →L[ℝ] Space s) : Set (Space (n + s)) :=
  {x | ∀ i, i ∉ range F.freeNode →
    Real.log (x (Fin.natAdd n i)) =
      (∑ j, F.coefficient i j * x (Fin.natAdd n j)) +
        B (fun j => x (Fin.castAdd s j)) i}

@[simp] theorem linearFlagGraph_append {s k n : ℕ} (F : FlagSignature s k)
    (B : Space n →L[ℝ] Space s) (t : Space n) (z : Space s) :
    Fin.append t z ∈ LinearFlagGraph F B ↔
      ∀ i, i ∉ range F.freeNode → Real.log (z i) = (∑ j, F.coefficient i j * z j) + B t i := by
  simp only [LinearFlagGraph, mem_setOf_eq, Fin.append_right, Fin.append_left]

/-- The old independent values retained by an exact extension.
Source: 02-flags.tex:109–133. -/
def retainedCoordinateProjection {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A) :
    Space (E.ordinaryCount + E.scaleCount) →L[ℝ] Space (n + s) :=
  coordinatePullback E.retainedOrdinary E.oldNode

@[simp] theorem retainedCoordinateProjection_append {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A)
    (t : Space E.ordinaryCount) (z : Space E.scaleCount) :
    retainedCoordinateProjection E (Fin.append t z) =
      Fin.append (fun i => t (E.retainedOrdinary i)) (fun i => z (E.oldNode i)) :=
  coordinatePullback_append _ _ _ _

theorem retainedCoordinateProjection_apply {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A)
    (x : Space (E.ordinaryCount + E.scaleCount)) :
    retainedCoordinateProjection E x =
      Fin.append (fun i => x (Fin.castAdd E.scaleCount (E.retainedOrdinary i)))
        (fun i => x (Fin.natAdd E.ordinaryCount (E.oldNode i))) := by
  let t : Space E.ordinaryCount := fun i => x (Fin.castAdd E.scaleCount i)
  let z : Space E.scaleCount := fun i => x (Fin.natAdd E.ordinaryCount i)
  have hx : Fin.append t z = x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [t, z]
  calc
    retainedCoordinateProjection E x = retainedCoordinateProjection E (Fin.append t z) :=
      congrArg (retainedCoordinateProjection E) hx.symm
    _ = _ := retainedCoordinateProjection_append E t z

/-- Projection preserves the old logarithmic relations and determines the
new independent coordinates on their exact relation graph.
Source: 02-flags.tex:109–133. -/
def FaithfulLinearLogExtension {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A)
    (B : Space n →L[ℝ] Space s)
    (B' : Space E.ordinaryCount →L[ℝ] Space E.scaleCount) : Prop :=
  MapsTo (retainedCoordinateProjection E) (LinearFlagGraph E.signature B') (LinearFlagGraph F B) ∧
    InjOn (retainedCoordinateProjection E) (LinearFlagGraph E.signature B')

/-- A selected tuple lies on its same ordinary logarithmic graph.
Source: 02-flags.tex:25–49,109–133. -/
theorem LinearFlagBackground.selected_mem {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {B : Space n →L[ℝ] Space s}
    (h : LinearFlagBackground A B) (q : ℕ) :
    Fin.append (A.ordinary q) (A.sequence.scale q) ∈ LinearFlagGraph F B := by
  rw [linearFlagGraph_append]
  intro i hi
  rw [← h.1 q]
  exact A.sequence.exact_dependency q i hi

/-- Retained projections compose on the actual independent coordinate tuples.
Source: 02-flags.tex:120–158. -/
theorem retainedCoordinateProjection_trans {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} (E : RetainingExtension A) (D : RetainingExtension E.flag)
    (x : Space (D.ordinaryCount + D.scaleCount)) :
    retainedCoordinateProjection (E.trans D) x =
      retainedCoordinateProjection E (retainedCoordinateProjection D x) := by
  rw [retainedCoordinateProjection_apply (E.trans D) x,
    retainedCoordinateProjection_apply E (retainedCoordinateProjection D x),
    retainedCoordinateProjection_apply D x]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [RetainingExtension.trans, Fin.append_left, Fin.append_right] <;> rfl

/-- The identity extension changes neither the graph nor its coordinates. -/
theorem faithfulLinearLogExtension_refl {s k n : ℕ} {F : FlagSignature s k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space s) :
    FaithfulLinearLogExtension (RetainingExtension.refl A) B B := by
  have hp : ∀ x, retainedCoordinateProjection (RetainingExtension.refl A) x = x := by
    intro x
    rw [retainedCoordinateProjection_apply (RetainingExtension.refl A) x]
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [RetainingExtension.refl] <;> rfl
  constructor
  · intro x hx
    change retainedCoordinateProjection (RetainingExtension.refl A) x ∈ LinearFlagGraph F B
    rw [hp]
    exact hx
  · intro x _ y _ h
    exact (hp x).symm.trans (h.trans (hp y))

/-- Exact descent and injectivity survive composition of the coordinate
changes. Source: 02-flags.tex:120–158. -/
theorem FaithfulLinearLogExtension.trans {s k n : ℕ} {F : FlagSignature s k}
    {A : OrdinaryFlag F n} {E : RetainingExtension A} {D : RetainingExtension E.flag}
    {B : Space n →L[ℝ] Space s}
    {B' : Space E.ordinaryCount →L[ℝ] Space E.scaleCount}
    {B'' : Space D.ordinaryCount →L[ℝ] Space D.scaleCount}
    (hE : FaithfulLinearLogExtension E B B') (hD : FaithfulLinearLogExtension D B' B'') :
    FaithfulLinearLogExtension (E.trans D) B B'' := by
  constructor
  · intro x hx
    rw [retainedCoordinateProjection_trans E D x]
    exact hE.1 (hD.1 hx)
  · intro x hx y hy hxy
    apply hD.2 hx hy
    apply hE.2 (hD.1 hx) (hD.1 hy)
    rw [retainedCoordinateProjection_trans E D x, retainedCoordinateProjection_trans E D y] at hxy
    exact hxy

end Hilbert16.RawPackets
