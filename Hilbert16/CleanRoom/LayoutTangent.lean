import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # The tangent of the full input map of a layout

Every physical and exogenous coordinate of the square and every
record is read through the same map to the start chart. Its derivative
therefore gives both derivative arrays by coordinate selection.
Source: `05-elimination.tex:84–98,319–352,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r)
  {i : ℕ} {x : Space (X.n + e)}

def tangent (i : ℕ) (x : Space (X.n + e)) : Space (X.n + e) →L[ℝ] Space (I.n + I.k) :=
  fderiv ℝ (C.atStart ∘ L.assemble i) x

theorem has_tangent (inside : x ∈ L.domain i) :
    HasFDerivAt (C.atStart ∘ L.assemble i) (L.tangent i x) x := by
  have read : DifferentiableAt ℝ C.atStart (L.assemble i x) :=
    (C.earlier.analytic_input _ inside).differentiableAt
  exact (read.comp x ((L.assemble_contDiff i).differentiable (by simp) _)).hasFDerivAt

theorem square_tangent (inside : x ∈ L.domain i) (v : Space (X.n + e)) (j : Fin (X.n + e)) :
    fderiv ℝ (L.square i) x v j = L.tangent i x v (L.squarePosition j) := by
  let g := coordinateSelector (𝕜 := ℝ) L.squarePosition
  have eq : L.square i =ᶠ[𝓝 x] g ∘ C.atStart ∘ L.assemble i := by
    filter_upwards [(L.domain_open i).mem_nhds inside] with y hy
    exact funext (L.square_read i y hy)
  rw [((g.hasFDerivAt.comp x (L.has_tangent inside)).congr_of_eventuallyEq eq).fderiv]
  rfl

theorem record_tangent (inside : x ∈ L.domain i) (v : Space (X.n + e)) (j : Fin r) :
    fderiv ℝ (L.output i) x v j = L.tangent i x v (L.records j) := by
  let g := coordinateSelector (𝕜 := ℝ) L.records
  have eq : L.output i = g ∘ C.atStart ∘ L.assemble i := rfl
  rw [eq, (g.hasFDerivAt.comp x (L.has_tangent inside)).fderiv]
  rfl

theorem free_tangent (inside : x ∈ L.domain i) (v : Space (X.n + e)) (j : Fin X.k) :
    L.tangent i x v (Fin.natAdd I.n (C.retention.free j)) = 0 := by
  let g : Space (I.n + I.k) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.natAdd I.n (C.retention.free j))
  have eq : g ∘ C.atStart ∘ L.assemble i =
      fun _ => L.assemble i x (Fin.natAdd E.n (C.oldFree j)) := by
    funext y
    change C.atStart (L.assemble i y) (Fin.natAdd I.n (C.retention.free j)) = _
    rw [C.read_added_free]
    exact L.assemble_free i y x j
  have zero := (g.hasFDerivAt.comp x (L.has_tangent inside)).fderiv
  rw [eq, fderiv_const_apply] at zero
  exact DFunLike.congr_fun zero.symm v

#print axioms has_tangent
#print axioms square_tangent
#print axioms record_tangent
#print axioms free_tangent

end Hilbert16.CleanRoom.Layout
