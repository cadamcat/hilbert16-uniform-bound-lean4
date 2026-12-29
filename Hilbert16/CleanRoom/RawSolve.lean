import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.GraphAssembly
/-! # Old raw expressions on a fixed implicit graph -/

noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m n k q d s : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space q}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)

/-- The positive old slots are followed by the results of a finite list
of raw expressions, evaluated once on their last common product.
In particular a differentiated operand is evaluated before imposing
the graph equation. Source: `04-calculus.tex:191–241,1068–1087`. -/
def oldList (_ : StageHistory source Y B) (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) :
    Fin (d + 1 + s) → RealPacketField Tag F (n + q) (Fin.append b u) :=
  Stage.oldList Y B fs ok

/-- Every finite list is transported simultaneously on the same
fixed graph. The room may depend on the list.
The old raw inputs have no positivity requirement.
Source: `04-calculus.tex:210–241,971–1105`. -/
def PullsOldOn
    {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) : Prop :=
  Stage.PullsOldOn Y B indices H.ready reg graph fs ok

/-- The selected branch in the history carries each list, including
any old derivatives taken while the coordinates were independent. -/
theorem raws_of_solve (ok : (Stage.solveWithRaws Y B indices H.ready reg).isSome)
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (formed : (Stage.evaluateList Y B fs).isSome) :
    H.PullsOldOn indices reg ((Stage.solveWithRaws Y B indices H.ready reg).get ok).2.2.1 fs formed :=
  Stage.selected_raws Y B indices H.ready reg ok s fs formed

end Hilbert16.CleanRoom.StageHistory
