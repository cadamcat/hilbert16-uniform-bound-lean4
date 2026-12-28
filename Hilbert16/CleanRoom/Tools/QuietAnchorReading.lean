import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetainedAnchorPositions
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Exact anchors across the preliminary quiet instructions

The stores, selections and narrowing before a thickness keep
all independent coordinates at the same selected physical hit.
Source: `05-elimination.tex:233–245,254–281,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I U : Endpoint source}

/-- The selected earlier reference is exact in every independent
input when the intervening instructions are quiet and none adjusts
an anchor. -/
theorem anchors_of_quiet (h : I.Earlier U)
    (quiet : ∀ i ∈ U.instructions.drop I.instructions.length, i.keepsInputs)
    (noAdjust : .adjust ∉ U.instructions.drop I.instructions.length) :
    ∀ a, I.inputAt U h (U.anchors.point a) = I.anchors.point (I.indexAt U h a) := by
  have trace (xs : List Instruction) (all : ∀ i ∈ xs, i.keepsInputs) (p : InputPlace) :
      Follows Instruction.keeps xs p p := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      have keep := all c List.mem_cons_self
      have hc : c.keeps p p := by
        cases c <;> first | rfl | exact False.elim keep
      exact ⟨p,hc,ih (fun _ hm => all _ (List.mem_cons_of_mem _ hm))⟩
  intro a
  funext i
  have eq := h.input_anchor_retained (InputPlace.ofIndex i) (InputPlace.valid_index i) noAdjust
    (trace _ quiet _) a
  rw [InputPlace.read_index,InputPlace.read_index] at eq
  exact eq

#print axioms anchors_of_quiet

end Hilbert16.CleanRoom.Endpoint.Earlier
