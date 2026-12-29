import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
/-! # Literal finite bounds under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Change only a formula's equality certificate; its jet function is copied.
Source: 04-calculus.tex:101–109. -/
def FormulaEvaluation.withFormula
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f f' : PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) (h : f = f') : FormulaEvaluation E f' D where
  atom_domains := h ▸ V.atom_domains
  jet := V.jet
  local_formula := h ▸ V.local_formula

end Hilbert16.Blueprint
