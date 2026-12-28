import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedCorrection
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The same layout at the corrected physical hit

The selected continuation has the identity input map and the same
slots. Transport the records in order, and read the derivative through
the inverse of the old square map on its actual image ball.
Source: `05-elimination.tex:184–200,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ} {ξ : ℕ → Space e} {s : ℕ → ℕ} {z : ℕ → Space (X.n + e)}

theorem correction_layout (stored : C.earlier.StoresOrdinary)
    {B' : PacketRegimeWitness E.field.core} (H' : StageHistory source E.slots B')
    (S : Segment E E H'.endpoint)
    (steps : S.changes = [.select, .adjust])
    (idx : E.indexAt H'.endpoint S.earlier = s) (inp : E.inputAt H'.endpoint S.earlier = id)
    (points : ∀ i, B'.point i = L.assemble (s i) (z i))
    (jac : L.JacobianBound s z (C.hitScale ρ ∘ s) pw) :
    ∃ M : Layout (C.extend S) e r,
      M.perm = L.perm ∧ M.records = L.records ∧ M.exogenous = L.exogenous ∧
      M.anchor = z ∧ (∀ i, M.square i = L.square (s i)) ∧ (∀ i, M.output i = L.output (s i)) ∧
      M.JacobianBound id M.anchor ((C.extend S).hitScale ρ) pw := by
  have same : E.SameInputs H'.endpoint := by
    refine ⟨S.earlier, rfl, fun x j => ?_⟩
    rw [inp]
    rfl
  have shape := Segment.selected_shape (S := S) C steps
  let M := L.follow (C.extend S) same rfl (stored.extend S.earlier) shape
  have clock (i : ℕ) : (C.extend S).index i = C.index (s i) := by
    rw [C.extend_index S, idx]
    rfl
  have square (i : ℕ) : M.square i = L.square (s i) :=
    L.follow_square _ same rfl _ shape i _ (clock i)
  have output (i : ℕ) : M.output i = L.output (s i) :=
    L.follow_output _ same rfl _ shape i _ (clock i)
  have center : M.anchor = z := by
    funext i j
    change B'.point i (L.perm (Fin.castAdd X.k j)) = _
    rw [points, assemble, Equiv.symm_apply_apply, Fin.append_left]
  refine ⟨M, Equiv.ext (fun _ => rfl), rfl, rfl, center, square, output, ?_⟩
  rw [center, Segment.hitScale, Endpoint.indexAt_trans C.earlier S.earlier, idx]
  obtain ⟨K, hK, bound⟩ := jac
  refine ⟨K, hK, ?_⟩
  filter_upwards [bound] with i hi
  rw [id_eq, square]
  exact hi

#print axioms correction_layout

end Hilbert16.CleanRoom.Layout
