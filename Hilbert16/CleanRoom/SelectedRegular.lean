import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.Retest.PrefixSupport
/-! # Regularity after selecting and correcting the independent inputs

Selection and adjustment do not introduce a restriction or a
promotion. Both preserve the initial readings, and the inverse
bound on the corrected layout supplies the regular derivative.
Source: `05-elimination.tex:35–58,84–98,383–400,627–635`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  {V : Segment X I E} {S : Segment E E Z}
  {ρ : ℕ → ℝ} {powers : Powers} {accuracy : Option ℕ}

def InitialReadings (V : Segment X I E) : Prop :=
  ∀ x ∈ E.field.core.realDomain,
    V.input x ∈ X.field.core.realDomain ∧
    (∀ i, I.field.scale (V.atStart x) (V.retention.node i) = X.field.scale (V.input x) i) ∧
    ∀ i, (I.slots (V.retention.slot i)).value (V.atStart x) = (X.slots i).value (V.input x)

theorem Plain.initialReadings {V : Segment I I E} (plain : V.Plain) : V.InitialReadings := by
  intro x hx
  rw [plain.input, plain.1]
  exact ⟨V.earlier.inside x hx, fun _ => rfl, fun _ => rfl⟩

theorem InitialReadings.extend (reads : V.InitialReadings) (S : Segment E E Z) :
    (V.extend S).InitialReadings := by
  intro x hx
  rw [V.extend_input, V.extend_atStart]
  exact reads _ (S.earlier.inside x hx)

def promotionCount (V : Segment X I E) : ℕ :=
  (V.changes.filter (fun c => match c with | .promotion .. => true | _ => false)).length

theorem regular_after_selection (M : Layout (V.extend S) e r) (reads : V.InitialReadings)
    (steps : S.changes = [.select, .adjust])
    (full : V.noRestriction) (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (count : r = V.promotionCount)
    (hit : ∀ a, (V.extend S).input (Z.anchors.point a) = X.anchors.point ((V.extend S).index a))
    (bounds : M.Bounds ρ order powers accuracy) : M.Regular := by
  have ch : (V.extend S).changes = V.changes ++ [.select, .adjust] := by
    rw [extend_changes, steps, Change.cast_select_adjust]
  refine ⟨(V.extend S).hits_of_image (reads.extend S) hit, ?_, ?_, ?_, ?_⟩
  · intro l
    simp [ch, full l]
  · refine V.extend_valid S valid fun i c hc => ?_
    have mem := List.mem_of_getElem? hc
    rw [steps] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · simp [ch, List.filter_append]
    rw [count, promotionCount]
    apply congrArg List.length
    apply congrArg (fun f => V.changes.filter f)
    funext c
    cases c <;> rfl
  · obtain ⟨_, _, _, _, _, _, _, _, ev⟩ := bounds
    exact ev.mono fun _ h => h.2.2.2.1

#print axioms Plain.initialReadings
#print axioms InitialReadings.extend
#print axioms regular_after_selection

end Hilbert16.CleanRoom.Segment
