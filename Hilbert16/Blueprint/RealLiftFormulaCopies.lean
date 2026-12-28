import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RealLiftFormulaDomains
import Hilbert16.Blueprint.Pending.RealLiftFormulaLocal
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Copying actual finite-formula jets under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Preserve the exact original jet function and its actual local formulas.
Source: 04-calculus.tex:95–109,141–158. -/
def FormulaEvaluation.reselectRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (E.reselectRealLift C L hL) (f.reselectRealLift C L hL) D where
  atom_domains := formulaEvaluation_reselect_atom_domains C L hL E f V
  jet := V.jet
  local_formula := formulaEvaluation_reselect_local_formula C L hL E f V

end Hilbert16.Blueprint
