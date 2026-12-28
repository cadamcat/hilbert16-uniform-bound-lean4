import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraChart
import Hilbert16.CleanRoom.Calculus.ScheduledAtomStore
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedDerivative
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedFormula
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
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
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real algebra of a sourced calculation

The chart steps for all polynomial formulas use the actual retained
input occurrences, including the frame when there are no inputs.
Ordinary and free differentiation read the same retained member.
Source: `04-calculus.tex:95–158,185–241,245–402,623–652`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
open Hilbert16.FramePolynomial Hilbert16.IndependentDerivatives
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open ScheduledPreparedState Route

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}

structure AlgebraItems (P : RealPacketField Tag F n b) : Prop where
  close : UsesPaidContinuations P.core
  operands : DerivativeRule.PreparedOperands P.core
  coordinate : ∀ j, (coordinateOperandMap P j).HeldInputs
  monomial : ∀ (L : FrameAtom P.core) γ,
    (monomialOperandMap L γ).HeldInputs
  polynomial : ∀ {v s : ℕ} {L : Fin v → FrameAtom P.core} {W : ServedChart P.core}
    (X : PacketTuple P.core s) (p : PacketPolynomial s) (c : Fin v) (context : (L c).core = P.core)
    (pick : Fin s → Fin v) (selected : ∀ i, (L (pick i)).core = X.core i)
    (G : Fin v → PacketRequest m n k b → ℝ),
    (polynomialRule (V := W) X p c context pick selected G).KeepsHeld

theorem ScheduledPreparedState.Sourced.coordinate (sources : S.Sourced V order)
    (common : ∃ U, Hilbert16.CleanRoom.JointGrowth.CommonFrameRooms V U)
    (paid : AlgebraItems (S.fields 0)) (j : Fin n) :
    S.SourcedRead V order (PacketFormula.value Y (.ordinary j)) := by
  obtain ⟨input, ⟨H⟩⟩ := sources
  obtain ⟨out⟩ := H.coordinate (S.fields 0) paid.close paid.operands j (paid.coordinate j)
  exact readAtSameProduct input common _ out (coordinateRestriction (S.fields 0) j) (fun _ _ => rfl)

/-- Raw polynomials, including constants, sums and products, are formed
at the selected operand slots with the same chart and order. -/
theorem ScheduledPreparedState.Sourced.polynomial (sources : S.Sourced V order)
    (common : ∃ U, Hilbert16.CleanRoom.JointGrowth.CommonFrameRooms V U)
    (paid : AlgebraItems (S.fields 0))
    {s : ℕ} (p : PacketPolynomial s) (slots : Fin s → Fin (S.count + 1)) (v : Space (n + k) → ℝ)
    (actual : ∀ x ∈ (S.fields 0).core.realDomain,
      p.eval (fun i => ((S.fields (slots i)).value x : ℂ)) = (v x : ℂ)) :
    S.SourcedRead V order v := by
  obtain ⟨input, ⟨H⟩⟩ := sources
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
  have items := paid.polynomial
    (W := (V.restrict S.context).atPower input.power input.low input.high)
    args p (input.index 0) (input.member_eq 0) pick (fun _ => rfl) H.growth
  obtain ⟨formed⟩ := H.polynomial paid.close paid.operands args p
    (input.index 0) (input.member_eq 0) pick (fun _ => rfl) items
  refine readAtSameProduct input common out formed cut ?_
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
theorem ScheduledPreparedState.Sourced.monomial (sources : S.Sourced V order)
    (common : ∃ U, Hilbert16.CleanRoom.JointGrowth.CommonFrameRooms V U)
    (paid : AlgebraItems (S.fields 0)) (γ : Space m) :
    S.SourcedRead V order (PacketFormula.value Y (.monomial γ)) := by
  obtain ⟨input, ⟨H⟩⟩ := sources
  let Q := S.fields 0
  let x := input.index 0
  let out := monomialAtom (input.members x) γ
  have core : out.core = Calculation.currentCore Q.core γ :=
    congrArg (fun C => Calculation.currentCore C γ) (input.member_eq 0)
  have cut := (Calculation.current_core_spec Q.core γ).2
  have items := paid.monomial (input.members x) γ
  obtain ⟨formed⟩ := H.monomial paid.close paid.operands x γ items
  refine readAtSameProduct input common out formed (core.symm ▸ cut) ?_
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

theorem SourcedFormulaSteps.of_algebra (common : ∃ U, CommonFrameRooms V U)
    (paid : ∀ S : ScheduledPreparedState Y B, S.Sourced V order → AlgebraItems (S.fields 0))
    (analytic : ∀ (S : ScheduledPreparedState Y B), S.Sourced V order →
      ∀ (s : ℕ) (g : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
        (args : Fin s → PacketFormula (d + 1) n m k) (slots : Fin s → Fin (S.count + 1)),
        Stage.wellFormed Y B (.analytic s g U args) →
        (∀ i, EqOn (S.fields (slots i)).value (PacketFormula.value Y (args i)) (S.fields 0).core.realDomain) →
        S.SourcedRead V order (PacketFormula.value Y (.analytic s g U args))) :
    SourcedFormulaSteps V B order :=
  ⟨fun S h => h.coordinate common (paid S h), fun S h => h.monomial common (paid S h),
    fun S h _ => h.polynomial common (paid S h), fun S h => h.derivative common (paid S h).close (paid S h).operands, analytic⟩

#print axioms ScheduledPreparedState.Sourced.coordinate
#print axioms ScheduledPreparedState.Sourced.monomial
#print axioms ScheduledPreparedState.Sourced.polynomial
#print axioms SourcedFormulaSteps.of_algebra

end Hilbert16.CleanRoom.PacketFormula
