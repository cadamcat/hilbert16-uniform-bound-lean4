import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalizationRetention
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Exact occurrences of the selected scalar recipe

The original operand cores determine the occurrence tree through the
stored normalization products and the square sum.
Source: `04-calculus.tex:245–354`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalModels.TerminalRecipe

/-- Install each given child occurrence in the literal operand of the
already constructed polynomial recipe.
Source: `04-calculus.tex:245–313`, `11-counting.tex:864–879`. -/
theorem realizesAt_of_polynomial_recipe
    {Tag : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b}
    {base out : RealPacketField Tag F n b} {fields : Fin r → RealPacketField Tag F n b}
    {p : PacketPolynomial r} (op : RealPolynomialRecipe base fields p out)
    (f : Fin r → RootExpression C) (w : ∀ i, Occurrences Tag (f i))
    (source : ∀ i, RealizesAt (f i) (w i) (fields i).core)
    (value : ∀ i x, x ∈ (fields i).core.realDomain →
      (fields i).core.realFunction x = ((f i).eval x : ℂ)) :
    RealizesAt (.polynomial p f) ⟨fun i => (fields i).core,w⟩ out.core := by
  have operands : op.tuple.core = fun i => (fields i).core := funext op.input_core
  have joint := Hilbert16.TerminalAtlas.RootAdapter.joint_of_realization op.realization
  rw [operands] at joint
  exact ⟨joint,fun i => ⟨source i,value i⟩⟩

/-- Recover the given occurrence at the actual residual before normalization. -/
def residualOccurrencesOfShift
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {f : RootExpression C} :
    (γ : Option (Space m)) → Occurrences Tag (f.shift γ) → Occurrences Tag f
  | none, w => w
  | some _, w => w.2 0

/-- The selected normalization retains the actual residual occurrence and
places the chosen monomial in its literal second operand.
Source: `04-calculus.tex:315–354`, `11-counting.tex:864–879`. -/
theorem exists_normalizedOccurrence
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {P Q : RealPacketField Tag F n b}
    {ν : Retest.FlagExponent m} (op : ResidualNormalizationRecipe P ν Q)
    (flag : FieldFlagIdentity P C) {f : RootExpression C} (w : Occurrences Tag f)
    (source : RealizesAt f w P.core)
    (value : ∀ x ∈ P.core.realDomain, P.core.realFunction x = (f.eval x : ℂ)) :
    ∃ (γ : Option (Space m)) (new : Occurrences Tag (f.shift γ)),
      residualCoreOfShift (f := f) Q.core γ new = P.core ∧
      residualOccurrencesOfShift (f := f) γ new = w ∧
      RealizesAt (f.shift γ) new Q.core ∧
      ∀ x ∈ Q.core.realDomain, Q.core.realFunction x = (((f.shift γ).eval x) : ℂ) := by
  cases op with
  | unchanged => exact ⟨none,w,rfl,rfl,source,value⟩
  | @shifted ν Q recipe =>
    let γ := exponentCoordinates m (-ν)
    let M := canonicalMonomialConstruction P γ recipe.monomial recipe.taylor_unit
    let pair : Fin 2 → PacketCore Tag F n b := ![P.core,M.field.core]
    let formulas : Fin 2 → RootExpression C := ![f,.monomial γ]
    let children : ∀ i, Occurrences Tag (formulas i) := by
      intro i
      refine Fin.cases (motive := fun j => Occurrences Tag (formulas j)) ?_ ?_ i
      · exact w
      · intro j
        refine Fin.cases (motive := fun l => Occurrences Tag (formulas l.succ)) ?_ ?_ j
        · exact ⟨()⟩
        · exact fun l => Fin.elim0 l
    have product := Hilbert16.TerminalAtlas.RootAdapter.project_product _ _
      (Hilbert16.TerminalAtlas.RootAdapter.joint_of_realization recipe.realization)
    have pairCore : (fun i : Fin 2 =>
        recipe.tuple.core (![recipe.rawIndex,recipe.monomialIndex] i)) = pair := by
      funext i
      fin_cases i
      · exact recipe.raw_core
      · exact recipe.monomial_core.trans M.core.symm
    rw [pairCore] at product
    have monomial := Hilbert16.TerminalAtlas.RootAdapter.core_value
      (Hilbert16.TerminalAtlas.RootAdapter.monomial flag M)
    have child (i : Fin 2) : RealizesAt (formulas i) (children i) (pair i) ∧
        ∀ x ∈ (pair i).realDomain, (pair i).realFunction x = ((formulas i).eval x : ℂ) := by
      fin_cases i
      · exact ⟨source,value⟩
      · exact monomial
    refine ⟨some γ,⟨pair,children⟩,rfl,rfl,⟨product,child⟩,?_⟩
    intro x hx
    have inputs := funext fun i => (child i).2 x (product.1 i hx)
    rw [product.2.2.1 x hx,inputs]
    change ((formulas 0).eval x : ℂ) * ((formulas 1).eval x : ℂ) =
      ((((formulas 0).eval x : ℂ) * ((formulas 1).eval x : ℂ)).re : ℂ)
    rw [← Complex.ofReal_mul,Complex.ofReal_re]

/-- Install the given raw residual occurrences on the precise stored
normalization products and square recipe. Their raw cores are retained
for retesting on the next chart.
Source: `04-calculus.tex:245–354`, `11-counting.tex:864–894`. -/
theorem exists_constructedSquareOccurrences
    {Tag : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b}
    {context scalar : RealPacketField Tag F n b} {raw normalized : Fin r → RealPacketField Tag F n b}
    {ν : Fin r → Retest.FlagExponent m}
    (square : RealPolynomialRecipe context normalized (RootExpression.squares r) scalar)
    (norm : ∀ i, ResidualNormalizationRecipe (raw i) (ν i) (normalized i))
    (flag : ∀ i, FieldFlagIdentity (raw i) C)
    (f : Fin r → RootExpression C) (w : ∀ i, Occurrences Tag (f i))
    (source : ∀ i, RealizesAt (f i) (w i) (raw i).core)
    (value : ∀ i x, x ∈ (raw i).core.realDomain → (raw i).core.realFunction x = ((f i).eval x : ℂ)) :
    ∃ (γ : Fin r → Option (Space m)) (selected : Occurrences Tag (RootExpression.assemble f γ)),
      selected.1 = square.tuple.core ∧
      RealizesAt (RootExpression.assemble f γ) selected scalar.core ∧
      EqOn scalar.value (RootExpression.assemble f γ).eval scalar.core.realDomain ∧
      ∀ i, residualCoreOfShift (f := f i) (selected.1 i) (γ i) (selected.2 i) = (raw i).core ∧
        residualOccurrencesOfShift (f := f i) (γ i) (selected.2 i) = w i := by
  choose γ child core occurrence built read using fun i =>
    exists_normalizedOccurrence (norm i) (flag i) (w i) (source i) (value i)
  let selected : Occurrences Tag (RootExpression.assemble f γ) :=
    ⟨fun i => (normalized i).core,child⟩
  have jointly : RealizesAt (RootExpression.assemble f γ) selected scalar.core :=
    realizesAt_of_polynomial_recipe square (fun i => (f i).shift (γ i)) child built read
  have formula : (RootExpression.assemble f γ).realizes scalar :=
    Hilbert16.TerminalAtlas.RootAdapter.of_joint (fun i => (f i).shift (γ i)) jointly.1
      (fun i => ⟨(built i).built,read i⟩)
  exact ⟨γ,selected,(funext square.input_core).symm,jointly,formula.2,fun i => ⟨core i,occurrence i⟩⟩

#print axioms realizesAt_of_polynomial_recipe
#print axioms exists_normalizedOccurrence
#print axioms exists_constructedSquareOccurrences

/-- Install the given original atom occurrences on the selected raw
residuals and their stored normalization. Every unshifted residual
occurrence retains the actual common atomic cores of its recipe.
Source: `04-calculus.tex:245–354`, `11-counting.tex:864–894`. -/
theorem exists_constructedSourceOccurrences
    {a n m extra r : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (raw : TerminalRawPacketData T)
    {input : ContextPacketSource raw.context.core raw.context.data (fun j => (raw.raw j).core)}
    (N : ScalarNormalizationSourceData raw input)
    (atoms : Fin r → RealPacketField raw.Tag raw.signature raw.ordinaryCount raw.point)
    (p : Fin T.equationCount → PacketPolynomial r)
    (recipe : ∀ j, RealPolynomialRecipe raw.context atoms (p j) (raw.raw j))
    (g : Fin r → RootExpression raw.coordinates) (v : ∀ i, Occurrences raw.Tag (g i))
    (real : ∀ i, (g i).realizes (atoms i))
    (source : ∀ i, RealizesAt (g i) (v i) (atoms i).core) :
    let f := fun j => RootExpression.polynomial (p j) g
    ∃ (γ : Fin T.equationCount → Option (Space raw.scaleCount))
      (w : Occurrences raw.Tag (RootExpression.assemble f γ)),
      w.1 = N.recipe.squares.tuple.core ∧
      RealizesAt (RootExpression.assemble f γ) w N.normalization.scalar.core ∧
      EqOn N.normalization.scalar.value (RootExpression.assemble f γ).eval
        N.normalization.scalar.core.realDomain ∧
      ∀ j, residualCoreOfShift (f := f j) (w.1 j) (γ j) (w.2 j) = (raw.raw j).core ∧
        residualOccurrencesOfShift (f := f j) (γ j) (w.2 j) = ⟨fun i => (atoms i).core,v⟩ := by
  let f := fun j => RootExpression.polynomial (p j) g
  let w : ∀ j, Occurrences raw.Tag (f j) := fun j => ⟨fun i => (atoms i).core,v⟩
  have rawSource (j) : RealizesAt (f j) (w j) (raw.raw j).core :=
    realizesAt_of_polynomial_recipe (recipe j) g v source
      (fun i => (Hilbert16.TerminalAtlas.RootAdapter.core_value (real i)).2)
  have rawValue (j) := (Hilbert16.TerminalAtlas.RootAdapter.core_value
    (Hilbert16.TerminalAtlas.RootAdapter.polynomial (recipe j) g real)).2
  exact exists_constructedSquareOccurrences N.recipe.squares N.recipe.normalization raw.raw_flag
    f w rawSource rawValue

#print axioms exists_constructedSourceOccurrences

end Hilbert16.CleanRoom.Joint
