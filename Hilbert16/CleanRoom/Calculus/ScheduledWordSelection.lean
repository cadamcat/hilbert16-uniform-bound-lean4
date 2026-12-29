import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledOperandItems
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.Calculus.ScheduledUniformTransfers
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
/-! # The finite scheduled service through the retained words

Each differentiation appends its actual operand on the original
chart. The lower bound on the sources, the sweep columns and the
admitted side power are read at that same occurrence. With the
prepared items and domains, all finite words inherit the service.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}

/-- The held item check at an independent derivative, before the
numerical side weight is included in the requested controls. -/
def DerivativeRule.PreparedOperands (C : PacketCore Tag F n b) : Prop :=
  ∀ (P : FrameAtom C) (D : PacketData P.core) (slot : ComplexDerivativeSlot (n + k)),
    let f := retainedOperandMap (slot := slot) (retainedDependent_listItemsRead P.core D)
    f.PreparedItems

namespace ScheduledWordData

set_option maxHeartbeats 4800000 in
theorem selected_appendRetained (M : ScheduledWordData V K) (selected : M.Selected)
    (floors : M.answers.UniformFloors)
    (operands : DerivativeRule.PreparedOperands C)
    (D : PacketData K) (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k)) :
    (M.appendRetained D hm slot).Selected ∧ (M.appendRetained D hm slot).answers.UniformFloors := by
  let P := M.atoms M.selected
  let data := M.dataAtMember D
  let dependent := retainedDependent_listItemsRead P.core data
  let f := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) M.growth (M.shapes M.selected)
  let place : Fin (M.size + 1) ≃ Option (Fin M.size) := finSuccEquivLast
  have items : f.PreparedItems := operands P data slot
  have listed := derivativeListsChildDomains (retainedKept hm P.core data slot)
  have held : rule.KeepsHeld := f.heldMatching listed items (retainedKept_readsWords hm P.core data slot)
    M.growth (M.shapes M.selected)
  have next := rule.uniformFloors_extend M.answers place place.injective
    (DerivativeRule.scheduledOperand_transfersFloors (slot := slot) (M.shapes M.selected) dependent
      M.answers place) held floors
  exact ⟨⟨next.schedule, rfl, rule.scheduledShortWindows M.answers place selected.choose_spec.2.1,
    next.announces (A := next.schedule)⟩, next⟩

theorem selected_word (M : ScheduledWordData V K) (selected : M.Selected)
    (floors : M.answers.UniformFloors)
    (operands : DerivativeRule.PreparedOperands C)
    (D : PacketData K) (hm : 0 < m) (w : List (ComplexDerivativeSlot (n + k))) :
    (scheduledWordData hm D M w).Selected ∧ (scheduledWordData hm D M w).answers.UniformFloors := by
  induction w with
  | nil => exact ⟨selected, floors⟩
  | cons slot w ih =>
    exact (scheduledWordData hm D M w).selected_appendRetained ih.1 ih.2 operands
      (retainedWordPacket hm K D w).2 hm slot

end ScheduledWordData

end Hilbert16.CleanRoom.JointGrowth
