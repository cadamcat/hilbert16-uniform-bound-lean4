import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.PerResidual
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # Mixed scalar normalization with each residual recipe retained -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- Residuals that are not all formally zero share one lower exponent.
Each residual keeps its normalization recipe, and the scalar is the sum of
squares of those same normalized fields. -/
theorem mixedScalarNormalizationRecipeWithMappedSquares {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    ∃ N : ScalarNormalizationSourceData source (.maps eval), N.MappedSquares := by
  classical
  obtain ⟨δcommon, hδcommon⟩ := common_lower_bound_all source
  let w : ∀ j : Fin T.equationCount, MapNormalizedResidual source j :=
    fun j => mapNormalizedResidual source eval δcommon hδcommon j
  let N := fun j => (w j).field
  let e := fun j => (w j).exponent
  let normEvalMap := fun j => (w j).evalMap
  let normTuple : PacketTuple source.context.core T.equationCount :=
    { core := fun j => (N j).core
      data := fun j => (N j).data
      path_supply := fun j => (N j).path_supply
      backgroundAtlas := fun j => (w j).backgroundAtlas
      background := fun j => (w j).background
      logarithm := fun j => (w j).logarithm
      lift := fun j => (w j).lift
      free_domain := fun j => (w j).free_domain }
  have htuple : ∀ j, normTuple.core j = (N j).core := fun j => rfl
  let Q := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket normTuple
    (fun j => (normEvalMap j).toLoose)
    (sumSquaresPoly T.equationCount)
    source.context.data
    (fun j R => (normEvalMap j).controlsSame R)
    (fun j => (normEvalMap j).growthControlInvariant)
  let Ssc : RealPacketField source.Tag source.signature source.ordinaryCount
      source.point :=
    { core := Q.core
      data := Q.data
      path_supply := Q.path_supply
      value := fun x => ∑ j, (N j).value x ^ 2
      analytic := by
        have hana := general_scalar_value_analytic source N normTuple htuple Q
        simpa using hana
      actual := by
        intro x hx
        have hreal := Q.actual.real_identity x hx
        have heval := sumSquaresPoly_eval T.equationCount
          (fun j => ((normTuple.core j).realCentral x (Q.actual.input_room j hx)).value)
        rw [hreal, heval]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro j _
        have hmem : x ∈ (N j).core.realDomain := Q.actual.input_room j hx
        have h := (N j).actual x hmem
        have hcore : ((normTuple.core j).realCentral x (Q.actual.input_room j hx)).value =
            (((N j).value x : ℝ) : ℂ) := h
        rw [hcore] }
  have hSpos : Ssc.Positive := by
    intro sign ν hν
    have hformal := Q.formal sign
    have hseries := sumSquaresPoly_series
      (s := T.equationCount)
      (fun j => (N j).core.tree.array sign)
    have hposN : ∀ (j : Fin T.equationCount)
        (μ : Retest.FlagExponent source.scaleCount),
        μ < 0 → (((N j).core.tree.array sign).toHahnSeries).coeff μ = 0 := by
      intro j μ hμ
      exact (w j).positive sign μ hμ
    have hsum := sum_squares_series_positive
      (fun j => ((N j).core.tree.array sign).toHahnSeries)
      (fun j μ hμ => hposN j μ hμ) ν hν
    have heq : (Ssc.core.tree.array sign).toHahnSeries =
        ∑ j, (((N j).core.tree.array sign).toHahnSeries *
          ((N j).core.tree.array sign).toHahnSeries) := by
      have hQ : Ssc.core = Q.core := rfl
      rw [hQ, hformal]
      exact hseries
    have hcoeff : ((Ssc.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
      rw [heq]
      exact hsum
    exact hcoeff
  have hSflag : FieldFlagIdentity Ssc source.coordinates := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : Q.core.realDomain ⊆ source.context.core.realDomain :=
        Q.actual.restriction.real_subset
      exact hsub.trans source.context_flag.domain
    · intro x hx
      funext i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hxC : x ∈ source.context.core.realDomain :=
        Q.actual.restriction.real_subset hxQ
      have hlog := restriction_realLogarithm_eq Q.actual.restriction hxQ i
      have hctx := source.context_flag.scales x hxC
      have hscale : source.context.scale x i = source.coordinates.scale x i :=
        congrFun hctx i
      have hctxscale : source.context.scale x i =
          Real.exp ((source.context.core.realLogarithm x hxC i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxC]
      rw [hctxscale] at hscale
      have hSscale : Ssc.scale x i =
          Real.exp ((Q.core.realLogarithm x hxQ i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
        rfl
      rw [hSscale, hlog]
      exact hscale
    · intro x hx i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hxC : x ∈ source.context.core.realDomain :=
        Q.actual.restriction.real_subset hxQ
      have hbg := restriction_realBackground_eq Q.actual.restriction hxQ i
      have hctx := source.context_flag.backgrounds x hxC i
      have hSbg : ((Ssc.core.realBackground x hx i).value) =
          ((Q.core.realBackground x hxQ i).value) := rfl
      rw [hSbg, hbg]
      exact hctx
    · obtain ⟨R⟩ := packet_request_exists source.scaleCount
        source.ordinaryCount source.freeCount source.point
      have hcov := PacketRestriction.reference_covered source.context_flag
        Q.actual.restriction R
      simpa using hcov
  have hSroom : ∀ j, Ssc.core.realDomain ⊆ (N j).core.realDomain := by
    intro j
    have hS : Ssc.core.realDomain = Q.core.realDomain := rfl
    rw [hS]
    exact Q.actual.input_room j
  have hSctx : Ssc.core.realDomain ⊆ source.context.core.realDomain :=
    Q.actual.restriction.real_subset
  have hSsum : ∀ x ∈ Ssc.core.realDomain,
      Ssc.value x = ∑ j, (N j).value x ^ 2 := fun x _ => rfl
  have hStarget : ∀ x ∈ Ssc.core.realDomain, x ∈ source.selected →
      source.map x ∈ T.domain :=
    fun x hx hs => source.target_room x (Q.actual.restriction.real_subset hx) hs
  refine ⟨{ normalization := {
    normalized := N
    exponent := e
    positive := fun j => (w j).positive
    normalized_flag := fun j => (w j).flag
    raw_room := fun j => (w j).room
    normalization := by
      intro j x hx
      exact (w j).normalization x hx
    scalar := Ssc
    scalar_flag := hSflag
    scalar_positive := hSpos
    scalar_room := hSroom
    sum_squares := hSsum
    scalar_context_subset := hSctx
    scalar_target := hStarget }
            recipe := {
      normalization := fun j => (w j).recipe
      squares := {
        tuple := normTuple
        input_core := fun j => rfl
        input_data := fun j => HEq.rfl
        realization := .mapped Q } }
            outputSource := .maps
              (normalizationOutputMaps source.raw N Ssc eval normEvalMap Q.evaluationMap)
            preparationTrace := {
              normalizedEval := normEvalMap
              scalarEval := Q.evaluationMap
              output_eq := rfl } }, ⟨_, rfl⟩, rfl⟩

/-- Retain the source of the mixed normalization. -/
theorem mixedScalarNormalizationRecipeWithSource {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    Nonempty (ScalarNormalizationSourceData source (.maps eval)) := by
  obtain ⟨N, _⟩ := mixedScalarNormalizationRecipeWithMappedSquares source eval
  exact ⟨N⟩

/-- Forget only the source of the selected normalization and squares recipe. -/
theorem mixedScalarNormalizationRecipe {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    Nonempty (Σ N : Hilbert16.RawPackets.ScalarNormalizationData source,
      ResidualScalarRecipe source.context source.raw N.normalized N.exponent
        N.scalar) := by
  obtain ⟨N⟩ := mixedScalarNormalizationRecipeWithSource source eval
  exact ⟨N.erase⟩

end Hilbert16.TerminalModels.TerminalRecipe
