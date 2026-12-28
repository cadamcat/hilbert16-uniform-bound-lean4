import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedListReserve
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReceipt
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.OwningSymbols.NeedCeiling
/-! # The announced demand of an independent derivative

The closure keeps both numerical controls. The prepared side weight
reads only the growth shape, and each derivative can retain any
prescribed positive fraction below one of the source precision.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.RetestCompatibility.DerivativePassive
open ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {x : Fin v}
  (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')

theorem OperandMap.numerical (f : OperandMap (Y x) Z)
    (side : NeedBeforeCeiling f.map.sideNeed)
    (fixed : ∀ R, (f.next R).backstep = R.backstep ∧ (f.next R).minimumSideWeight = R.minimumSideWeight) :
    (f.rule (V := V) G shape).Numerical := by
  constructor
  · intro R Q same
    exact ⟨f.next_before same.toSameBeforeCeiling, (fixed Q).1.trans (same.backstep.trans (fixed R).1.symm),
      (fixed Q).2.trans (same.minimumSideWeight.trans (fixed R).2.symm)⟩
  · intro i R Q same
    have old := f.map.controlsLoose R
    have new := f.map.controlsLoose Q
    have before := (f.rule (V := V) G shape).need_before i same.toSameBeforeCeiling
    refine ⟨before, ?_, ?_⟩
    · change (f.need (G x) Q).backstep = (f.need (G x) R).backstep
      rw [f.need_eq, f.need_eq]
      exact new.backstep.trans (same.backstep.trans old.backstep.symm)
    · change (f.need (G x) Q).minimumSideWeight = (f.need (G x) R).minimumSideWeight
      rw [f.need_eq, f.need_eq]
      have growth := shape _ _ (f.map.growthControlInvariant _ _ same.toSameBeforeCeiling.sameGrowthShape).2
      exact congrArg₂ max (new.minimumSideWeight.trans (same.minimumSideWeight.trans old.minimumSideWeight.symm))
        ((congrArg (f.map.sideNeed Q) growth.symm).trans (side R Q same.toSameBeforeCeiling _).symm)

namespace DerivativeRule

variable {D : PacketData (Y x).core} {slot : ComplexDerivativeSlot (n + k)}
    (dependent : DependentListItemsRead (Y x).core D)

theorem scheduledOperand_numerical :
    ((scheduledOperand (slot := slot) dependent).rule (V := V) G shape).Numerical :=
  OperandMap.numerical shape _ (retainedKept_sideBeforeCeiling
    ((Nat.zero_le _).trans_lt (Y x).core.firstBand.isLt) (Y x).core D slot) (fun _ => ⟨rfl, rfl⟩)

theorem scheduledOperand_transfersControls (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v)) :
    ((scheduledOperand (slot := slot) dependent).rule (V := V) G shape).TransfersControls S place :=
  (scheduledOperand (slot := slot) dependent).transfersControls S shape (1 / 2) (by norm_num)
    (retainedOperandMap_with_reserve (slot := slot) dependent (by norm_num) (by norm_num)) place

#print axioms scheduledOperand_numerical
#print axioms scheduledOperand_transfersControls

end DerivativeRule

end Hilbert16.CleanRoom.JointGrowth
