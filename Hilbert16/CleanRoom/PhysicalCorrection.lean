import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
/-! # The corrected point in physical coordinates

The square problem prescribes the physical point and the values
of the exogenous variables. The permutation used in assembly inserts
the retained free values exactly. Thus solving the square problem
gives the complete input equality, including those free values.
Source: `05-elimination.tex:84–98,184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ} {ξ : ℕ → Space e}

def targetPoint (_L : Layout C e r) (ξ : ℕ → Space e) (i : ℕ) : Space (X.n + e) :=
  Fin.append (X.field.ordinaryInput (X.anchors.point (C.index i))) (ξ i)

theorem input_on_solution (i : ℕ) (u : Space (X.n + e))
    (eq : L.square i u = L.targetPoint ξ i) :
    C.input (L.assemble i u) = X.anchors.point (C.index i) ∧ unknownBlock u = ξ i := by
  constructor
  · funext j
    induction j using Fin.addCases with
    | left j =>
      have h := congrFun eq (Fin.castAdd e j)
      rw [square, targetPoint, Fin.append_left, Fin.append_left] at h
      exact h
    | right j =>
      have free := C.earlier.read_free C.sameFree (L.assemble i u) (C.retention.free j)
      rw [Segment.input, Retention.project, Fin.append_right, Segment.atStart, free]
      change L.assemble i u (Fin.natAdd E.n (C.oldFree j)) = _
      rw [← L.old, assemble, Equiv.symm_apply_apply, Fin.append_right]
      rfl
  · funext j
    have h := congrFun eq (Fin.natAdd X.n j)
    rw [square, targetPoint, Fin.append_right, Fin.append_right] at h
    exact h

theorem corrected_points
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (bounds : L.Bounds ρ order p accuracy)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (move : PowerMove (fun i => L.square i (L.anchor i)) (L.targetPoint ξ) ρ
      (max p.image (pw + p.inverseJacobian))) :
    ∃ (z : ℕ → Space (X.n + e)) (K : ℝ), 0 < K ∧
      PowerMove L.anchor z ρ pw ∧
      PowerMove E.anchors.point (fun i => L.assemble i (z i)) ρ pw ∧
      ∀ᶠ i in atTop, L.assemble i (z i) ∈ frozenSlice C.oldFree E.anchors.point i ∧
        z i ∈ L.domain i ∧ L.square i (z i) = L.targetPoint ξ i ∧
        C.input (L.assemble i (z i)) = X.anchors.point (C.index i) ∧
        unknownBlock (z i) = ξ i ∧
        dist (z i) (L.anchor i) ≤ K * (ρ i ^ p.inverseJacobian)⁻¹ *
          dist (L.targetPoint ξ i) (L.square i (L.anchor i)) := by
  obtain ⟨z, K, hK, small, eq⟩ := bounds.correct_square unit move
  refine ⟨z, K, hK, small, ?_, ?_⟩
  · intro c hc
    filter_upwards [center, small c hc] with i hi hs
    rw [← hi]
    exact (L.assemble_dist i _ _).trans_lt hs
  · filter_upwards [center, eq] with i hi he
    obtain ⟨actual, exogenous⟩ := L.input_on_solution i (z i) he.2.1
    refine ⟨?_, he.1, he.2.1, actual, exogenous, he.2.2⟩
    intro j
    rw [← hi]
    exact L.assemble_free _ _ _ _

#print axioms input_on_solution
#print axioms corrected_points

end Hilbert16.CleanRoom.Layout
