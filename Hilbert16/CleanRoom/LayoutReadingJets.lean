import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The square and records are coordinate readings of the same map

In the second block of the square the unconsumed inputs are unchanged.
Together with the retained physical inputs and the record positions
this identifies each output at every point of the independent room.
Source: `05-elimination.tex:84–98,334–352,413–418,649–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r)

def squarePosition (j : Fin (X.n + e)) : Fin (I.n + I.k) :=
  Fin.addCases (fun l => Fin.castAdd I.k (C.retention.ordinary l)) (fun l => L.exogenous l) j

theorem square_read (a : ℕ) (x : Space (X.n + e)) (hx : x ∈ L.domain a) (j : Fin (X.n + e)) :
    L.square a x j = C.atStart (L.assemble a x) (L.squarePosition j) := by
  induction j using Fin.addCases with
  | left j =>
    rw [square, Fin.append_left, squarePosition, Fin.addCases_left]
    change C.retention.project (C.atStart (L.assemble a x)) (Fin.castAdd X.k j) = _
    rw [Retention.project, Fin.append_left]
  | right j =>
    rw [square, Fin.append_right, squarePosition, Fin.addCases_right, L.unchanged _ hx]
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_left, unknownBlock]

theorem reading_jets {order : ℕ} {K : ℝ} (pos : 0 ≤ K) {a : ℕ}
    (f : Space (X.n + e) → Space s) (σ : Fin s → Fin (I.n + I.k))
    (read : ∀ y ∈ L.domain a, ∀ i, f y i = C.atStart (L.assemble a y) (σ i))
    {x : Space (X.n + e)} (hx : x ∈ L.domain a)
    (jets : ∀ l, let g := fun y => C.atStart y l
      ContDiffAt ℝ order g (L.assemble a x) ∧ ∀ j, 1 ≤ j → j ≤ order →
        ‖iteratedFDeriv ℝ j g (L.assemble a x)‖ ≤ K) :
    ContDiffAt ℝ order f x ∧ ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  let g := fun i y => C.atStart y (σ i)
  have eq (i : Fin s) : (fun y => f y i) =ᶠ[𝓝 x] g i ∘ L.assemble a := by
    filter_upwards [(L.domain_open a).mem_nhds hx] with y hy
    exact read y hy i
  have sm : ContDiffAt ℝ order f x := by
    refine contDiffAt_pi.mpr fun i => ?_
    have outer : ContDiffAt ℝ order (g i) (L.assemble a x) := (jets (σ i)).1
    exact (outer.comp x ((L.assemble_contDiff a).contDiffAt.of_le (by simp))).congr_of_eventuallyEq
      (eq i)
  refine ⟨sm, fun j lo high => norm_iteratedFDeriv_pi_le (sm.of_le (by exact_mod_cast high))
    pos fun i => ?_⟩
  rw [((eq i).iteratedFDeriv ℝ j).eq_of_nhds]
  have atj : ContDiffAt ℝ j (g i) (L.assemble a x) := (jets (σ i)).1.of_le (by exact_mod_cast high)
  exact (L.derivative_assemble_le a atj).trans ((jets (σ i)).2 j lo high)

#print axioms square_read
#print axioms reading_jets

end Hilbert16.CleanRoom.Layout
