import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
/-! # The finite initial request of a retained word

The ordinary names of each derivative output are the original ones.
A fresh finite request for the entire word may therefore be placed
in its own box before selecting the common numerical angles.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,356–432,505–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {Y : Fin v → FrameAtom K} {G : Fin v → PacketRequest m n k b → ℝ}

/-- Initial selection which preserves the named ordinary domains
of the request. The scalar projection may subsequently be reboxed. -/
def ReserveDraft.PreparedListAnswerData.InitialWithNames (S : PreparedListAnswerData V Y G) : Prop :=
  ∀ R, ∃ cls : ScheduledInitialClass S R,
    cls.model.ordinaryDomainRequirements = R.ordinaryDomainRequirements

theorem ScheduledWordData.initial_appendRetained (M : ScheduledWordData V C)
    (D : PacketData C) (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (initial : ∀ R, Nonempty (ScheduledInitialClass M.answers R)) :
    (M.appendRetained D hm slot).answers.InitialWithNames := by
  let dependent := retainedDependent_listItemsRead (M.atoms M.selected).core (M.dataAtMember D)
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) M.growth (M.shapes M.selected)
  intro R
  obtain ⟨need, lift⟩ := rule.scheduledInitialWith M.answers finSuccEquivLast R
  obtain ⟨cls⟩ := initial need
  obtain ⟨next, _, names, _⟩ := lift cls _ cls.selectsWith_true
  exact ⟨next, names⟩

theorem ScheduledWordData.initial_word (M : ScheduledWordData V C) (selected : M.Selected)
    (D : PacketData C) (hm : 0 < m) (w : List (ComplexDerivativeSlot (n + k))) :
    ∀ R, Nonempty (ScheduledInitialClass (scheduledWordData hm D M w).answers R) := by
  induction w with
  | nil =>
    obtain ⟨S, same, _⟩ := selected
    change ∀ R, Nonempty (ScheduledInitialClass M.answers R)
    rw [← same]
    exact S.initial
  | cons slot w ih =>
    intro R
    obtain ⟨cls, _⟩ := (scheduledWordData hm D M w).initial_appendRetained
      (retainedWordPacket hm C D w).2 hm slot ih R
    exact ⟨cls⟩

theorem ScheduledWordData.initial_word_withNames (M : ScheduledWordData V C) (selected : M.Selected)
    (D : PacketData C) (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
    (w : List (ComplexDerivativeSlot (n + k))) :
    (scheduledWordData hm D M (slot :: w)).answers.InitialWithNames :=
  (scheduledWordData hm D M w).initial_appendRetained (retainedWordPacket hm C D w).2 hm slot
    (M.initial_word selected D hm w)

end Hilbert16.CleanRoom.JointGrowth
