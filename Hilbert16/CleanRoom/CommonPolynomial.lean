import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CommonProduct
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The common polynomial on the original calculated operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b}

namespace CommonProduct

variable {Y : Fin s → PacketCore T F n b} (agree : Compatible C Y)
  (laws : ∀ i, ComplexDatumLaw (recut (Y i) (ordinary C Y) (free C Y) (operand C Y i)))

def inputs := tuple C (ordinary C Y) (free C Y) Y agree (operand C Y) (base C Y) laws

def poly (p : PacketPolynomial s) := polyOrdinaryTerminalCore (inputs agree laws) p

/-- The selected common room gives the calculation of the
polynomial on the original core, including the actual signed
coefficients and full real lift. Source: `04-calculus.tex:95–109,
223–241,245–313`. -/
theorem joint (p : PacketPolynomial s) : RootExpression.joint p Y (poly agree laws p) :=
  tuple_joint (ordinary C Y) (free C Y) Y agree (operand C Y) (base C Y) laws p

theorem poly_restriction (p : PacketPolynomial s) : PacketRestriction C (poly agree laws p) :=
  packetRestriction_comp (restriction C Y agree)
    (polyOrdinaryCentralOperation (inputs agree laws) p).restriction

theorem available (p : PacketPolynomial s) (A : PacketRegimeWitness C) :
    ∀ᶠ j in atTop, A.point j ∈ (poly agree laws p).realDomain :=
  packetRestriction_eventually_mem_regime (poly_restriction agree laws p) A
    (PacketRequest.nonempty m n k b).some

end CommonProduct

namespace Calculation

variable {d : ℕ} {Y : Fin (d + 1) → PacketCore T F n b}
  {X Z : RealPacketField T F n b} {A : PacketRegimeWitness (Y 0)}
  {f g : Space (n+k) → ℝ} (hf : Result Y A f X) (hg : Result Y A g Z)

include hf hg in
theorem binary_compatible : Compatible (Y 0) ![X.core,Z.core] := by
  intro i
  fin_cases i
  · exact hf.1
  · exact hg.1

/-- The old binary continuation using a separate law for each recut operand and its output.
Source: `04-calculus.tex:185–196,223–241,245–313`. -/
def BinaryOfLaw (p : PacketPolynomial 2)
    (laws : ∀ i, ComplexDatumLaw (recut (![X.core,Z.core] i)
      (CommonProduct.ordinary (Y 0) ![X.core,Z.core]) (CommonProduct.free (Y 0) ![X.core,Z.core])
      (CommonProduct.operand (Y 0) ![X.core,Z.core] i)))
    (_ : ComplexDatumLaw (CommonProduct.poly (binary_compatible hf hg) laws p))
    (v : Space (n+k) → ℝ) (_ : ∀ x, p.eval ![(f x : ℂ),(g x : ℂ)] = (v x : ℂ)) : Prop :=
  (run Y A v (binary (Y 0) X.core Z.core p)).isSome

end Calculation

#print axioms CommonProduct.poly_restriction
#print axioms CommonProduct.available

end Hilbert16.CleanRoom
