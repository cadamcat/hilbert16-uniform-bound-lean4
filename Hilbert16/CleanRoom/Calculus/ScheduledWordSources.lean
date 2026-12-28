import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledMemberWords
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The common native source for all recorded derivative words

The derivative is appended to the list of its operands. On its
selected occurrence the same admitted strip is already a strip of
the operand. Repeating this argument reduces source registration to
the initial occurrence of the word, at the same cap and room.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,356–402,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ScheduledWordData

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {ctx : PacketData K}
  {near : Set (ComplexSpace n)} {cap : Fin m → ℝ} {positive : ∀ j, 0 < cap j}

def SourcesAt (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (ctx : PacketData K) (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) : Prop :=
  M.answers.SourcesAt M.shapes M.selected (M.core.symm ▸ inside) ctx near cap positive

set_option maxHeartbeats 4200000 in
theorem sources_appendRetained (M : ScheduledWordData V C) (D : PacketData C) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (inside : C.realDomain ⊆ K.realDomain)
    (next : (retainedKept hm C D slot).core.realDomain ⊆ K.realDomain)
    (sources : M.SourcesAt inside ctx near cap positive) :
    (M.appendRetained D hm slot).SourcesAt next ctx near cap positive := by
  let dependent := retainedDependent_listItemsRead (M.atoms M.selected).core (M.dataAtMember D)
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) M.growth (M.shapes M.selected)
  let placement : Fin (M.size + 1) ≃ Option (Fin M.size) := finSuccEquivLast
  let X := M.appendRetained D hm slot
  have used : M.selected ∈ rule.reads placement {Fin.last M.size} := by
    refine ⟨Fin.last M.size, rfl, rule.top, ?_⟩
    rw [show placement (Fin.last M.size) = none from finSuccEquivLast_last]
    rfl
  exact rule.extendedSourcesAt M.answers placement (Fin.last M.size) M.selected used
    (M.core.symm ▸ inside) (X.core.symm ▸ next) M.shapes X.shapes sources

theorem sources_word (M : ScheduledWordData V C) (D : PacketData C) (hm : 0 < m)
    (inside : C.realDomain ⊆ K.realDomain) (sources : M.SourcesAt inside ctx near cap positive)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (scheduledWordData hm D M w).SourcesAt ((retainedWordRestriction hm C D w).real_subset.trans inside)
      ctx near cap positive := by
  induction w with
  | nil => exact sources
  | cons slot w ih =>
    exact (scheduledWordData hm D M w).sources_appendRetained (retainedWordPacket hm C D w).2 hm slot
      ((retainedWordRestriction hm C D w).real_subset.trans inside)
      ((retainedWordRestriction hm C D (slot :: w)).real_subset.trans inside) ih

#print axioms sources_appendRetained
#print axioms sources_word

end Hilbert16.CleanRoom.JointGrowth.ScheduledWordData
