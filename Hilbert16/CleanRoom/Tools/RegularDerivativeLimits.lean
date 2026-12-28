import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.InverseMatrixLimit
import Hilbert16.CleanRoom.Tools.RegularDerivativeFormulas
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common limits of the regular derivative entries

Every matrix entry is either a differentiated stored coordinate,
an ordinary coordinate derivative or a fixed constant. Its positive
calculated packet gives the genuine bounded room and the common
limiting value. Named monomials have nonnegative order, including
those exposed inside the analytic inverse formula.
Source: `04-calculus.tex:197–209,561–615`, `05-elimination.tex:184–201`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U : Endpoint source} (Q : Segment X J U)

open private PacketFormula.operation_done from Hilbert16.CleanRoom.PacketFormula

private theorem positive_inputDerivative (f : U.Expression) (q : Fin (U.n+U.k))
    {old : RealPacketField U.Tag U.F U.n U.b} (oldRead : U.history.packet f = some old)
    (positive : old.Positive) {R : RealPacketField U.Tag U.F U.n U.b}
    (computed : U.history.packet (PacketFormula.inputDerivative q f) = some R) : R.Positive := by
  induction q using Fin.addCases <;>
    simp only [PacketFormula.inputDerivative, Fin.addCases_left, Fin.addCases_right] at computed
  all_goals
    obtain ⟨out, receipt, read⟩ := Option.map_eq_some_iff.mp computed
    rw [PacketFormula.interpretOn] at receipt
    obtain ⟨arg, hArg, finish⟩ := PacketFormula.from_bind receipt
    obtain ⟨last, hLast, final⟩ := PacketFormula.from_bind finish
    cases Option.some.inj final
    obtain ⟨Z, done, rfl, _⟩ := PacketFormula.operation_done hLast
    let state := PacketFormula.CurrentState.initial U.slots U.anchors
    let W := arg.result state
    have before : U.history.packet f = some W := by
      change Option.map (PacketFormula.CurrentState.Execution.result state)
        (PacketFormula.interpretOn U.slots f state) = some W
      rw [hArg]
      rfl
    have prior : W.Positive := (Option.some.inj (oldRead.symm.trans before)) ▸ positive
    change (arg.change.next.append Z done).result arg.change.next = R at read
    rw [PacketFormula.CurrentState.append_result] at read
    obtain ⟨law, eq⟩ := done.2.2.2.2
    rw [← read]
    change Z.tree.array.IsPositive
    rw [eq]
    exact (Calculation.selectedDerivative W.core law _).positive prior

/-- Actual ordinary and base formula readings have positive
calculated packets, as do their independent derivatives. -/
theorem regularDerivativeFormula_positive (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (row col : Fin (J.n+J.k)) :
    ∃ ok : (U.history.packet (Q.regularDerivativeFormula dim ord row col)).isSome,
      ((U.history.packet (Q.regularDerivativeFormula dim ord row col)).get ok).Positive := by
  have operand (j : Fin J.n) : ∃ ok : (U.history.packet (ord j)).isSome,
      ((U.history.packet (ord j)).get ok).Positive := by
    rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩
    · rw [eq]
      exact ⟨rfl,U.history.positive i⟩
    · rw [eq]
      obtain ⟨ok,pos,_,_⟩ := U.store_ordinary (calculus.1 U).1 i
      exact ⟨ok,pos⟩
  induction row using Fin.addCases with
  | left j =>
    obtain ⟨ok,pos⟩ := operand j
    simp only [regularDerivativeFormula,Fin.addCases_left]
    let q := Fin.cast dim col
    have adm : Stage.wellFormed U.slots U.anchors (PacketFormula.inputDerivative q (ord j)) := by
      have operandAdmitted : Stage.wellFormed U.slots U.anchors (ord j) := by
        rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩ <;> rw [eq] <;> trivial
      induction q using Fin.addCases <;>
        simpa only [PacketFormula.inputDerivative, Fin.addCases_left, Fin.addCases_right,
          Stage.wellFormed, PacketFormula.Admissible] using operandAdmitted
    obtain ⟨computed,_,_⟩ := (calculus.1 U).1 (PacketFormula.inputDerivative q (ord j)) adm
    exact ⟨computed,positive_inputDerivative (ord j) q (Option.some_get ok).symm pos
      (Option.some_get computed).symm⟩
  | right j =>
    simp only [regularDerivativeFormula,Fin.addCases_right]
    let c : ℝ := if Fin.cast dim col = Fin.natAdd U.n (Fin.cast Q.sameFree j) then 1 else 0
    change ∃ ok : (U.history.packet (.const c)).isSome, ((U.history.packet (.const c)).get ok).Positive
    obtain ⟨ok,_,_⟩ := (calculus.1 U).1 (.const c) trivial
    exact ⟨ok,PacketFormula.positive_const U.slots U.anchors c (Option.some_get ok).symm⟩

/-- The selected matrix has real entrywise limits and all its
analytic arguments are bounded on genuine ordinary rooms. -/
theorem regularDerivativeFormula_bounded_limit (calculus : Packages.FormulaPacketClosure source)
    (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (row col : Fin (J.n+J.k)) :
    let f := Q.regularDerivativeFormula dim ord row col
    PacketFormula.BoundedNear U.anchors.point U.b (U.history.value f) ∧
      ∃ c : ℝ, Tendsto (U.history.value f ∘ U.anchors.point) atTop (𝓝 c) := by
  intro f
  obtain ⟨ok,pos⟩ := Q.regularDerivativeFormula_positive calculus dim ord form row col
  have result := U.history.packet_result f (Option.some_get ok).symm
  have bounded := result.boundedNear_of_positive pos
  have lim := U.history.tendsto_on_regime f ok bounded U.anchors true
  refine ⟨bounded,_,Complex.continuous_re.continuousAt.tendsto.comp lim⟩

/-- The collected exponents of the exposed coordinate formulas and
of all their independent derivatives are nonnegative. -/
theorem regularDerivativeFormula_exposed_nonnegative
    (dim : J.n+J.k = U.n+U.k) (ord : Fin J.n → U.Expression)
    (form : ∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i))
    (row col : Fin (J.n+J.k)) :
    ∀ γ ∈ ((Q.regularDerivativeFormula dim ord row col).exposed U.instructions).exponents,
      0 ≤ exponentOfCoordinates U.m γ := by
  induction row using Fin.addCases with
  | left j =>
    simp only [regularDerivativeFormula,Fin.addCases_left]
    generalize Fin.cast dim col = s
    induction s using Fin.addCases with
    | left a =>
      simp only [PacketFormula.inputDerivative,Fin.addCases_left]
      rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩
      · rw [eq]
        unfold PacketFormula.exposed
        simp only [PacketFormula.expose]
        split
        · rename_i γ named
          have pos := U.named_order i γ named
          simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero,pos]
        · simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
      · rw [eq]
        simp [PacketFormula.exposed,PacketFormula.expose,PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
    | right a =>
      simp only [PacketFormula.inputDerivative,Fin.addCases_right]
      rcases form j with ⟨i,eq⟩ | ⟨i,eq⟩
      · rw [eq]
        unfold PacketFormula.exposed
        simp only [PacketFormula.expose]
        split
        · rename_i γ named
          have pos := U.named_order i γ named
          simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero,pos]
        · simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
      · rw [eq]
        simp [PacketFormula.exposed,PacketFormula.expose,PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
  | right j =>
    simp [regularDerivativeFormula,PacketFormula.exposed,PacketFormula.expose,PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]

#print axioms regularDerivativeFormula_positive
#print axioms regularDerivativeFormula_bounded_limit
#print axioms regularDerivativeFormula_exposed_nonnegative

end Hilbert16.CleanRoom.Segment
