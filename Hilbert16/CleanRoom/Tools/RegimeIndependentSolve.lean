import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
/-! # The same implicit graph on the same field list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (Y : Fin (d+1) → RealPacketField Tag F (n+q) (Fin.append b u))
  (A B : PacketRegimeWitness (Y 0).core) (idx : Fin q → Fin (d+1))
  (ready : Ready Y) (reg : Regular Y idx)

/-- The evaluation of a finite list succeeds on every regime or on none. -/
theorem evaluateList_isSome_irrel (fs : Fin s → PacketFormula (d+1) (n+q) m k)
    (ok : (evaluateList Y A fs).isSome) : (evaluateList Y B fs).isSome := by
  have same := congrArg Option.isSome (PacketFormula.evaluatedList_regime_irrel Y A B fs)
  simpa only [Option.isSome_map] using same.symm.trans (by simpa only [Option.isSome_map] using ok)

/-- The selected list of old fields followed by raw operands depends
only on the fields and literal formulas. -/
theorem oldList_regime_irrel (fs : Fin s → PacketFormula (d+1) (n+q) m k)
    (okA : (evaluateList Y A fs).isSome) (okB : (evaluateList Y B fs).isSome) :
    oldList Y A fs okA = oldList Y B fs okB := by
  have same := PacketFormula.evaluatedList_regime_irrel Y A B fs
  rw [← Option.some_get okA,← Option.some_get okB] at same
  exact Option.some.inj same

/-- The universal raw-transport test is unchanged when reanchoring a
fixed field list. This includes raw operands of negative order. -/
theorem carriesRaws_regime_irrel (J : Solution Y idx ready reg) :
    carriesRaws Y A idx ready reg J ↔ carriesRaws Y B idx ready reg J := by
  constructor <;> intro H s fs ok
  · have old := evaluateList_isSome_irrel Y B A fs ok
    have read := H s fs old
    unfold PullsOldOn at read ⊢
    rwa [oldList_regime_irrel Y A B fs old ok] at read
  · have old := evaluateList_isSome_irrel Y A B fs ok
    have read := H s fs old
    unfold PullsOldOn at read ⊢
    rwa [← oldList_regime_irrel Y A B fs ok old] at read

private theorem choose_eq {α : Type*} {p q : α → Prop} (hp : ∃ x,p x) (hq : ∃ x,q x)
    (eq : p=q) : hp.choose = hq.choose := by subst q; rfl

/-- In particular, the actual selected implicit graph and its input
map are independent of the anchor regime on these fields. -/
theorem solveWithRaws_regime_irrel : solveWithRaws Y A idx ready reg = solveWithRaws Y B idx ready reg := by
  classical
  have eq : carriesAll Y A idx ready reg = carriesAll Y B idx ready reg :=
    funext fun J => propext (and_congr (carriesRaws_regime_irrel Y A B idx ready reg J) Iff.rfl)
  by_cases h : ∃ J, carriesAll Y A idx ready reg J
  · have h' : ∃ J, carriesAll Y B idx ready reg J := eq ▸ h
    unfold solveWithRaws
    rw [dif_pos h,dif_pos h']
    exact congrArg some (choose_eq h h' eq)
  · have h' : ¬ ∃ J, carriesAll Y B idx ready reg J := eq ▸ h
    simp only [solveWithRaws,dif_neg h,dif_neg h']

#print axioms evaluateList_isSome_irrel
#print axioms oldList_regime_irrel
#print axioms carriesRaws_regime_irrel
#print axioms solveWithRaws_regime_irrel

end Hilbert16.CleanRoom.Stage
