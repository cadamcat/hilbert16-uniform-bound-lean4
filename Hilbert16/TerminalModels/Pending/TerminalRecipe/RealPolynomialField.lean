import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.PolynomialRealFunction
/-! # Real fields retaining their finite polynomial operation -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {D : PacketData Q}

/-- Expose the exact operation core and packet data as a real field, before
any subsequent scalar selector can discard the polynomial construction.
Source: `04-calculus.tex:245–313`; `11-counting.tex:872–894`. -/
def PolynomialRealization.realField {A : PacketTuple C s} {p : PacketPolynomial s}
    (P : PolynomialRealization A p Q D)
    (Y : Fin s → RealPacketField Tag F n b)
    (input_core : ∀ j, A.core j = (Y j).core)
    (real : ∀ v : Fin s → ℝ, (p.eval (fun j => (v j : ℂ))).im = 0) :
    RealPacketField Tag F n b :=
  RealPacketField.ofCore Q D (PolynomialRealization.real_function A Y input_core p real P)

/-- The real field and its certificate are built from the same operation;
no new packet data or unrelated value-based witness is chosen.
Source: `04-calculus.tex:245–313,1089–1118`; `11-counting.tex:872–894`. -/
def PolynomialRealization.recipe {X : RealPacketField Tag F n b}
    {A : PacketTuple X.core s} {p : PacketPolynomial s}
    (P : PolynomialRealization A p Q D)
    (Y : Fin s → RealPacketField Tag F n b)
    (input_core : ∀ j, A.core j = (Y j).core)
    (input_data : ∀ j, HEq (A.data j) (Y j).data)
    (real : ∀ v : Fin s → ℝ, (p.eval (fun j => (v j : ℂ))).im = 0) :
    RealPolynomialRecipe X Y p (P.realField Y input_core real) where
  tuple := A
  input_core := input_core
  input_data := input_data
  realization := P

end Hilbert16.TerminalModels.TerminalRecipe
