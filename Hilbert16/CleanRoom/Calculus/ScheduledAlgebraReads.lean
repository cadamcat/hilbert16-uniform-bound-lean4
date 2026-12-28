import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
import Hilbert16.CleanRoom.Calculus.ScheduledAtomStore
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredDerivative
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.FramePolynomial.Atom
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real identities of the algebraic steps on the scheduled chart -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
open Hilbert16.FramePolynomial Hilbert16.IndependentDerivatives
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open ScheduledPreparedState
open private derivative_of_member from Hilbert16.CleanRoom.Calculus.RecordedCalculation

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

/-- The four algebraic list operations at the selected occurrences.
The input for each operation is the retained list of the preceding step.
Source: `04-calculus.tex:185–241,245–402`. -/
structure ScheduledPreparedState.ChartOperands.Algebra {S : ScheduledPreparedState Y B}
    (input : S.ChartOperands V order) : Prop where
  coordinate : ∀ j, input.Forms (coordinateAtom (S.fields 0) j)
  monomial : ∀ γ, input.Forms (monomialAtom (input.members (input.index 0)) γ)
  polynomial : ∀ {s : ℕ} (X : PacketTuple (S.fields 0).core s) (p : PacketPolynomial s)
    (pick : Fin s → Fin input.count), (∀ i, (input.members (pick i)).core = X.core i) →
    input.Forms (framePolyAtom X p)
  derivative : ∀ i (datum : ComplexDatumLaw (input.members (input.index i)).core) (j : Fin (n + k)),
    input.Forms (derivativeAtom (input.members (input.index i)) datum (j, false))

/-- The measured library supplies all four operations on its actual
members with the same room and identifying order. -/
theorem ScheduledPreparedState.ChartOperands.algebra_of_measured {S : ScheduledPreparedState Y B}
    (input : S.ChartOperands V order) {near : Set (ComplexSpace n)} (fixed : input.near = fun _ => near)
    (law : MeasuredSweptList ((V.restrict S.context).atPower input.power input.low input.high)
      near order input.members) : input.Algebra := by
  constructor
  · intro j
    rw [ChartOperands.Forms, fixed]
    exact (law.coordinate (S.fields 0) (input.index 0) (input.member_eq 0) j).formed
  · intro γ
    rw [ChartOperands.Forms, fixed]
    exact (law.monomial (input.index 0) γ).formed
  · intro s X p pick same
    rw [ChartOperands.Forms, fixed]
    exact (law.polynomial X p (input.index 0) (input.member_eq 0) pick same).formed
  · intro i datum j
    rw [ChartOperands.Forms, fixed]
    exact (law.derivative (input.index i) datum (j, false)).formed

/-- The selected coordinate agrees with the literal ordinary input. -/
theorem ScheduledPreparedState.readOrdinaryOnChart (S : ScheduledPreparedState Y B)
    (input : S.ChartOperands V order) (forms : input.Algebra) (j : Fin n) :
    S.ReadsOnChart V order (PacketFormula.value Y (.ordinary j)) :=
  readOnFormedAtom input _ (forms.coordinate j) (coordinateRestriction (S.fields 0) j) (fun _ _ => rfl)

/-- Raw polynomials, including constants, sums and products, are formed
at the selected operand slots with the same chart and order. -/
theorem ScheduledPreparedState.readPolynomialOnChart (S : ScheduledPreparedState Y B)
    (input : S.ChartOperands V order) (forms : input.Algebra)
    {s : ℕ} (p : PacketPolynomial s) (slots : Fin s → Fin (S.count + 1)) (v : Space (n + k) → ℝ)
    (actual : ∀ x ∈ (S.fields 0).core.realDomain,
      p.eval (fun i => ((S.fields (slots i)).value x : ℂ)) = (v x : ℂ)) :
    S.ReadsOnChart V order v := by
  let pick := input.index ∘ slots
  let certified (i : Fin s) : ComplexDatumLaw (input.members (pick i)).core :=
    (input.member_eq (slots i)).symm ▸ S.ready.1.complex (slots i)
  let args : PacketTuple (S.fields 0).core s :=
    { core := fun i => (input.members (pick i)).core
      data := fun i => (certified i).choose
      path_supply := fun i => (certified i).choose.pathSupply
      backgroundAtlas := fun i => (input.members (pick i)).backgroundAtlas_frame
      background := fun i => (input.members (pick i)).background_frame
      logarithm := fun i => (input.members (pick i)).logarithm_frame
      lift := fun i => (input.members (pick i)).realLift_frame
      free_domain := fun i => (input.members (pick i)).freeDomain_frame }
  let out := framePolyAtom args p
  have cut : PacketRestriction (S.fields 0).core out.core :=
    ⟨rfl, rfl, rfl, rfl, polyRealDomain_subset args, polyRestrictionCofinal args⟩
  refine readOnFormedAtom input out (forms.polynomial args p pick (fun _ => rfl)) cut ?_
  intro x hx
  have reads (i : Fin s) : (args.core i).realFunction x = ((S.fields (slots i)).value x : ℂ) := by
    change (input.members (input.index (slots i))).core.realFunction x = _
    rw [input.member_eq]
    have inside := (S.ready.2.2.2 (slots i)).symm.subset (cut.real_subset hx)
    exact ((S.fields (slots i)).core.realFunction_identity x inside).symm.trans
      ((S.fields (slots i)).actual x inside)
  exact ((polynomial_joint args p).2.2.1 x hx).trans
    ((congrArg p.eval (funext reads)).trans (actual x (cut.real_subset hx)))

/-- The monomial of the current scale functions has the same value as
the monomial of the initial chart on the retained product. -/
theorem ScheduledPreparedState.readMonomialOnChart (S : ScheduledPreparedState Y B)
    (input : S.ChartOperands V order) (forms : input.Algebra) (γ : Space m) :
    S.ReadsOnChart V order (PacketFormula.value Y (.monomial γ)) := by
  let Q := S.fields 0
  let x := input.index 0
  let out := monomialAtom (input.members x) γ
  have core : out.core = Calculation.currentCore Q.core γ :=
    congrArg (fun C => Calculation.currentCore C γ) (input.member_eq 0)
  have cut := (Calculation.current_core_spec Q.core γ).2
  refine readOnFormedAtom input out (forms.monomial γ) (core.symm ▸ cut) ?_
  intro y hy
  rw [core] at hy ⊢
  have inCurrent := cut.real_subset hy
  have inInitial := S.context.real_subset inCurrent
  have band : Q.core.firstBand = (Y 0).core.firstBand := Fin.ext
    (Q.core.firstBand_zero.trans (Y 0).core.firstBand_zero.symm)
  have scale : Q.scale y = (Y 0).scale y := by
    funext j
    simp only [RealPacketField.scale, dite_eq_left inCurrent, dite_eq_left inInitial]
    exact (Q.core.realScale_identity y inCurrent j).symm.trans
      ((congrFun (realScaleFunction_eq_of_shared_logarithms (Y 0).core Q.core S.context.logarithm
        band S.context.lift inInitial inCurrent) j).trans ((Y 0).core.realScale_identity y inInitial j))
  rw [Calculation.current_core_value Q γ y hy, scale]
  rfl

/-- Both independent derivatives use the retained derivative construction
of the selected slot after the operand has been read. -/
theorem ScheduledPreparedState.readDerivativeOnChart (S : ScheduledPreparedState Y B)
    (input : S.ChartOperands V order) (forms : input.Algebra)
    (v : Space (n + k) → ℝ) (i : Fin (S.count + 1)) (j : Fin (n + k))
    (reads : EqOn (S.fields i).value v (S.fields 0).core.realDomain) :
    S.ReadsOnChart V order (fun x => fderiv ℝ v x (Pi.single j 1)) := by
  let Q := S.fields i
  let law := S.ready.1.complex i
  let x := input.index i
  have same : (input.members x).core = Q.core := input.member_eq i
  let datum : ComplexDatumLaw (input.members x).core := same ▸ law
  let out := derivativeAtom (input.members x) datum (j, false)
  have core : out.core = Calculation.derivative Q.core law j := by
    change (Calculation.derivativeConstruction (input.members x).core datum (j, false)).core = _
    exact derivative_of_member same datum law j
  have cut := packetRestriction_comp (S.ready.2.2.1 i)
    (Calculation.selectedDerivative Q.core law j).restriction
  have value : EqOn Q.value v Q.core.realDomain := by
    intro x hx
    exact reads ((S.ready.2.2.2 i).subset hx)
  exact readOnFormedAtom input out (forms.derivative i datum j)
    (core.symm ▸ cut) (core.symm ▸ Calculation.derivative_real_identity law j value)

/-- Finite formula formation on the original chart follows from the
algebra of the selected list and analytic substitution at its actual
operands. Source: `04-calculus.tex:185–241,407–432,561–652`. -/
theorem ScheduledPreparedFormulaChartSteps.of_algebra
    (algebra : ∀ S : ScheduledPreparedState Y B, S.ListedBelow V order →
      ∃ input : S.ChartOperands V order, input.Algebra)
    (analytic : ∀ (S : ScheduledPreparedState Y B), S.ListedBelow V order →
      ∀ (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
        (args : Fin s → PacketFormula (d + 1) n m k) (slots : Fin s → Fin (S.count + 1)),
        Stage.wellFormed Y B (.analytic s g U args) →
        (∀ i, EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i)) (S.fields 0).core.realDomain) →
        S.ReadsOnChart V order (PacketFormula.value Y (.analytic s g U args))) :
    ScheduledPreparedFormulaChartSteps V B order := by
  refine ⟨fun S listed => ?_, fun S listed => ?_, fun S listed _ => ?_, fun S listed => ?_, analytic⟩
  · obtain ⟨input, forms⟩ := algebra S listed
    exact S.readOrdinaryOnChart input forms
  · obtain ⟨input, forms⟩ := algebra S listed
    exact S.readMonomialOnChart input forms
  · obtain ⟨input, forms⟩ := algebra S listed
    exact S.readPolynomialOnChart input forms
  · obtain ⟨input, forms⟩ := algebra S listed
    exact S.readDerivativeOnChart input forms

#print axioms ScheduledPreparedState.ChartOperands.algebra_of_measured
#print axioms ScheduledPreparedState.readOrdinaryOnChart
#print axioms ScheduledPreparedState.readPolynomialOnChart
#print axioms ScheduledPreparedState.readMonomialOnChart
#print axioms ScheduledPreparedState.readDerivativeOnChart
#print axioms ScheduledPreparedFormulaChartSteps.of_algebra

end Hilbert16.CleanRoom.PacketFormula
