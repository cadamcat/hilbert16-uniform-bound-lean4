import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBoundedExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteNormalization
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.RealOrdinaryDerivative
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite jet limit of an actual prepared normalization -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

theorem derivative_formula_power_wellFormed (f : PacketFormula (d + 1) n m k) (z : Fin n) (p : ℕ)
    (wf : Stage.wellFormed Y B f) :
    Stage.wellFormed Y B ((PacketFormula.deriv z)^[p] f) := by
  induction p with
  | zero => exact wf
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact ih

/-- Differentiate the actual prepared result of an already selected
formula. Each follow-up finite append keeps its own recut and
differentiates the signed coefficient of that same operand.
Source: `04-calculus.tex:197–205,356–402`; `05-elimination.tex:766–790`. -/
theorem PreparedFormulaFormation.derivative_formula_power_read
    (laws : PreparedFormulaFormation LaterWords Y B) (ready : PreparedRawReady LaterWords Y)
    (f : PacketFormula (d + 1) n m k) (valid : Stage.wellFormed Y B f) (z : Fin n)
    (start : (PreparedState.initial (A := B) ready).Reading (value Y f))
    (positive : (start.next.fields start.slot).Positive)
    {g : Space n → ℝ} (an : AnalyticAt ℝ g b)
    (coeff : ∀ sign, ((start.next.fields start.slot).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (p : ℕ) :
    ∃ read : (PreparedState.initial (A := B) ready).Reading (value Y ((PacketFormula.deriv z)^[p] f)),
      (read.next.fields read.slot).Positive ∧
        ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
          realCoefficientGerm (ambientJet (List.replicate p z) g) (analyticAt_ambientJet an (List.replicate p z)) := by
  induction p with
  | zero => exact ⟨start, positive, coeff⟩
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨before, pos, prior⟩ := ih
    obtain ⟨out, rule, _⟩ := (laws.ordinaryDerivative before.next _ before.slot z
      (derivative_formula_power_wellFormed f z p valid) before.value).reading_with_rule
    obtain ⟨law, eq⟩ := rule
    let W := before.next.fields before.slot
    let J := Calculation.selectedDerivative W.core law (Fin.castAdd k z)
    refine ⟨out.after before.change, ?_, ?_⟩
    · change (out.next.fields out.slot).core.tree.array.IsPositive
      rw [eq]
      exact J.positive pos
    · intro sign
      change ((out.next.fields out.slot).core.tree.array sign).coeff 0 = _
      rw [eq]
      exact derivativeRealField_zero_coefficient W z J pos (ambientJet (List.replicate p z) g)
        (analyticAt_ambientJet an _) sign (prior sign)

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.Route

open Filter Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The finite normalized jets at the actual corrected anchors identify
the derivatives of the prepared leading germ on that same chart.
Source: `05-elimination.tex:766–802`. -/
theorem PreparedBoundedTaylorReading.of_jet_limits (E : PreparedEndpoint later source)
    (formation : PreparedFormulaFormation (@later E.m E.n E.k E.b) E.slots E.anchors)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero)
    (p : ℕ) (z : Fin E.n) (top : ℝ) (top_nonzero : top ≠ 0)
    (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (limits : ∀ q < p, Tendsto (fun a =>
      ambientJet (List.replicate q (Fin.castAdd E.k z))
        (value E.slots (.mul (.base 0) (.monomial
          (-exponentCoordinates E.m (first_paired_exponent _ nonzero).choose))))
        (E.anchors.point a)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u))) :
    Nonempty (PreparedBoundedTaylorReading E p) := by
  let ν := (first_paired_exponent (E.slots 0).core nonzero).choose
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .mul (.base 0) (.monomial (-exponentCoordinates E.m ν))
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨trivial, trivial⟩
  obtain ⟨read, positive, coeff⟩ := formation.leading_shift E.chain.ready.1 0 ν
    (first_paired_exponent _ nonzero).choose_spec
  obtain ⟨L⟩ := read.ordinary_limit positive
  refine ⟨⟨nonzero, read, L, fun sign => (coeff sign).symm.trans (L.zero_coefficient sign),
    z, top, top_nonzero, γ, survives, u, ?_⟩⟩
  intro q hq
  obtain ⟨derivative, pos, rule⟩ := formation.derivative_formula_power_read E.chain.ready.1 f valid z read
    positive L.analytic_at L.zero_coefficient q
  obtain ⟨J⟩ := derivative.ordinary_limit pos
  have limit := derivative.tendsto_frozen J E.anchors.point id strictMono_id
    E.anchors.ordinary_converges (fun _ => rfl)
  rw [derivative.limit_value_of_coefficient J (analyticAt_ambientJet L.analytic_at _) (rule true),
    repeated_jet L.analytic_at z q] at limit
  have actual := limit.congr fun a => congrFun
    (eval_iterate_deriv f z (fun e => (E.slots e).value) (E.slots 0).scale q) (E.anchors.point a)
  exact tendsto_nhds_unique actual (limits q hq)

#print axioms PreparedBoundedTaylorReading.of_jet_limits

end Hilbert16.CleanRoom.Route
