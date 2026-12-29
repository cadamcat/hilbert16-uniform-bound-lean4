import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
/-! # Reading a finite formula on its prepared products -/

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

namespace PreparedState

variable {S T U : PreparedState LaterWords Y A}

/-- A later product reads the same old fields at their retained slots
throughout its own room. Source: `04-calculus.tex:223–241,623–652`. -/
structure Retains (S T : PreparedState LaterWords Y A) where
  index : Fin (S.count + 1) → Fin (T.count + 1)
  domain : (T.fields 0).core.realDomain ⊆ (S.fields 0).core.realDomain
  values : ∀ i, EqOn (T.fields (index i)).value (S.fields i).value (T.fields 0).core.realDomain

/-- The result has a selected slot in the last product of the calculation. -/
structure Reading (S : PreparedState LaterWords Y A) (v : Space (n + k) → ℝ) where
  next : PreparedState LaterWords Y A
  change : S.Retains next
  slot : Fin (next.count + 1)
  value : EqOn (next.fields slot).value v (next.fields 0).core.realDomain

end PreparedState

/-- A successful finite evaluation reads the original slots followed by
the selected formula results, all on the last prepared product.
Source: `04-calculus.tex:210–241,623–652,1068–1087`. -/
structure PreparedEvaluation (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)
    {s : ℕ} (formulas : Fin s → PacketFormula (d + 1) n m k) where
  state : PreparedState LaterWords Y A
  selected : Fin s → Fin (state.count + 1)
  values : ∀ i, EqOn (state.fields (selected i)).value (value Y (formulas i)) (state.fields 0).core.realDomain

namespace PreparedEvaluation

variable {s : ℕ} {formulas : Fin s → PacketFormula (d + 1) n m k}
  (evaluation : PreparedEvaluation LaterWords Y A formulas)

end PreparedEvaluation

end Hilbert16.CleanRoom.PacketFormula
