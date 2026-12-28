import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Realization of the terminal polynomial and shift expressions

The two sign arrays and the independent-coordinate identities use the
same selected operands. A shifted residual projects just its two factors
from the common polynomial tuple.
Source: `04-calculus.tex:95–109,245–354`, `11-counting.tex:838–879`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom Hilbert16.TerminalModels.TerminalRecipe

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {P Q : RealPacketField Tag F n b}

/-- Read an expression at the actual core selected for an operand.
Source: `04-calculus.tex:185–209,245–264`, `11-counting.tex:838–879`. -/
theorem core_value {f : RootExpression C} (h : f.realizes P) :
    f.built P.core ∧ ∀ x ∈ P.core.realDomain, P.core.realFunction x = (f.eval x : ℂ) := by
  refine ⟨h.1, fun x hx => ?_⟩
  exact (P.core.realFunction_identity x hx).symm.trans
    ((P.actual x hx).trans (congrArg Complex.ofReal (h.2 hx)))

/-- The selected polynomial gives a common neighborhood with one tag for
all operand representatives. Its two series use those operand cores.
Source: `04-calculus.tex:95–109,245–313`. -/
theorem joint_of_realization {K X : PacketCore Tag F n b} {D : PacketData X}
    {A : PacketTuple K s} {p : PacketPolynomial s}
    (op : PolynomialRealization A p X D) :
    RootExpression.joint p A.core X := by
  have cut := op.actual.restriction
  refine ⟨op.actual.input_room, op.actual.local_identity, ?_, op.formal, fun i =>
    ⟨(A.logarithm i).trans cut.logarithm.symm,
     (A.backgroundAtlas i).trans cut.backgroundAtlas.symm,
     (A.background i).trans cut.background.symm,
     (A.lift i).trans cut.lift.symm⟩⟩
  intro x hx
  rw [← X.realFunction_identity x hx, op.actual.real_identity]
  exact congrArg p.eval (funext fun i =>
    (A.core i).realFunction_identity x (op.actual.input_room i hx))

/-- Assemble a polynomial from the realized inputs of its actual operation.
Source: `04-calculus.tex:245–313`, `11-counting.tex:863–879`. -/
theorem of_joint {p : PacketPolynomial s} {Y : Fin s → PacketCore Tag F n b}
    (fs : Fin s → RootExpression C) (op : RootExpression.joint p Y Q.core)
    (operands : ∀ i, (fs i).built (Y i) ∧
      ∀ x ∈ (Y i).realDomain, (Y i).realFunction x = ((fs i).eval x : ℂ)) :
    (RootExpression.polynomial p fs).realizes Q := by
  refine ⟨by rw [RootExpression.built]; exact ⟨Y, op, operands⟩, ?_⟩
  intro x hx
  have eq : (Q.value x : ℂ) = p.eval (fun i => ((fs i).eval x : ℂ)) :=
    (Q.actual x hx).symm.trans ((Q.core.realFunction_identity x hx).trans
      ((op.2.2.1 x hx).trans (congrArg p.eval (funext fun i =>
        (operands i).2 x (op.1 i hx)))))
  rw [RootExpression.eval]
  exact congrArg Complex.re eq

/-- A real polynomial recipe pins the actual output and every input of
the common tuple.
Source: `04-calculus.tex:223–241,245–313`, `11-counting.tex:863–879`. -/
theorem polynomial {Y : Fin s → RealPacketField Tag F n b} {p : PacketPolynomial s}
    (op : RealPolynomialRecipe P Y p Q) (fs : Fin s → RootExpression C)
    (inputs : ∀ i, (fs i).realizes (Y i)) :
    (RootExpression.polynomial p fs).realizes Q := by
  refine of_joint fs (joint_of_realization op.realization) ?_
  intro i
  rw [op.input_core i]
  exact core_value (inputs i)

/-- The displayed monomial retains the chart's actual scales and the
array from the Taylor expansion on its old backgrounds.
Source: `04-calculus.tex:315–354`, `11-counting.tex:844–853,870–879`. -/
theorem monomial {γ : Space m} {M : MonomialPacket P.core γ}
    (flag : FieldFlagIdentity P C) (op : MonomialFieldConstruction P γ M) :
    (RootExpression.monomial (C := C) γ).realizes op.field := by
  constructor
  · rw [RootExpression.built]
    refine ⟨P.core, ?_, op.taylor_array.symm⟩
    rw [op.core]
    exact ⟨M.actual⟩
  · intro x hx
    rw [RootExpression.eval, op.value x hx, flag.scales x (op.flag.domain_subset hx)]

/-- Project the two used factors from a possibly larger polynomial
tuple. The same open set and the same two tags witness their product.
Source: `04-calculus.tex:95–109,245–313`, `11-counting.tex:870–879`. -/
theorem project_product {X : PacketCore Tag F n b} {Y : Fin s → PacketCore Tag F n b}
    (i j : Fin s) (op : RootExpression.joint (.mul (.input i) (.input j)) Y X) :
    RootExpression.joint (.mul (.input 0) (.input 1)) (fun l : Fin 2 => Y (![i,j] l)) X := by
  refine ⟨fun l => op.1 _, ?_, op.2.2.1, op.2.2.2.1, fun l => op.2.2.2.2 (![i,j] l)⟩
  intro r x hx
  obtain ⟨W, rep, hW, hit, room, tag, formula⟩ := op.2.1 r x hx
  exact ⟨W, fun l => rep (![i,j] l), hW, hit, room, fun l => tag _, formula⟩

/-- A normalizing product uses the actual old residual and its chosen
monomial; the unchanged alternative keeps the residual itself.
Source: `04-calculus.tex:245–354`, `11-counting.tex:870–879`. -/
theorem normalized {ν : Retest.FlagExponent m} (flag : FieldFlagIdentity P C)
    (op : ResidualNormalizationRecipe P ν Q) {f : RootExpression C} (h : f.realizes P) :
    ∃ γ : Option (Space m), (f.shift γ).realizes Q := by
  cases op with
  | unchanged => exact ⟨none, h⟩
  | @shifted ν Q recipe =>
    let γ := exponentCoordinates m (-ν)
    let M := canonicalMonomialConstruction P γ recipe.monomial recipe.taylor_unit
    have prod := project_product _ _ (joint_of_realization recipe.realization)
    refine ⟨some γ, of_joint ![f,.monomial γ] prod ?_⟩
    intro i
    fin_cases i
    · have hP := core_value h
      rw [← recipe.raw_core] at hP
      exact hP
    · have hM := core_value (monomial flag M)
      rw [M.core, ← recipe.monomial_core] at hM
      exact hM

end Hilbert16.TerminalAtlas.RootAdapter
