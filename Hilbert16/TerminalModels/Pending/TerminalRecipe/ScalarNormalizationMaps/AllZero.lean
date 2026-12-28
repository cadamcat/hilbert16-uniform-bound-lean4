import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Matching.ZeroNormalization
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
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # All-zero scalar normalization with the squares recipe retained -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- Formally zero residuals stay unchanged, and the scalar is the sum of
squares of that same raw tuple, with the polynomial packet retained. -/
theorem allZeroScalarNormalizationRecipeWithMappedSquares {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (hAllZero : ∀ j, (source.raw j).core.tree.array.IsZero) :
    ∃ N : ScalarNormalizationSourceData source (.maps eval), N.MappedSquares := by
  classical
  have hpos : ∀ j, (source.raw j).Positive := fun j => (hAllZero j).positive
  have hnorm : ∀ (j : Fin T.equationCount) (x : Space _),
      (source.raw j).value x =
        (source.raw j).monomial 0 x * (source.raw j).value x := by
    intro j x
    exact (RealPacketField.zero_array_identity_normalization _ (hAllZero j)).2 x
  set A := rawTuple source with hA
  set p := sumSquaresPoly T.equationCount with hp
  let Q := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket A
    (fun j => (eval j).toLoose) p source.context.data
    (fun j R => (eval j).controlsSame R)
    (fun j => (eval j).growthControlInvariant)
  set S : RealPacketField source.Tag source.signature source.ordinaryCount
    source.point :=
    { core := Q.core
      data := Q.data
      path_supply := Q.path_supply
      value := fun x => ∑ j, (source.raw j).value x ^ 2
      analytic := by
        have hana := scalar_value_analytic source Q
        simpa using hana
      actual := by
        intro x hx
        exact scalar_central_eq source Q hx }
  have hSpos : S.Positive := by
    intro sign ν hν
    have hformal := Q.formal sign
    have hseries := sumSquaresPoly_series
      (s := T.equationCount)
      (fun j => (source.raw j).core.tree.array sign)
    have hpos_raw : ∀ (j : Fin T.equationCount)
        (μ : Retest.FlagExponent source.scaleCount),
        μ < 0 → (((source.raw j).core.tree.array sign).toHahnSeries).coeff μ = 0 := by
      intro j μ hμ
      exact (hAllZero j).positive sign μ hμ
    have hsum := sum_squares_series_positive
      (fun j => ((source.raw j).core.tree.array sign).toHahnSeries)
      (fun j μ hμ => hpos_raw j μ hμ) ν hν
    have heq : (S.core.tree.array sign).toHahnSeries =
        ∑ j, (((source.raw j).core.tree.array sign).toHahnSeries *
          ((source.raw j).core.tree.array sign).toHahnSeries) := by
      have hQ : S.core = Q.core := rfl
      rw [hQ, hformal, hp, hA]
      simpa [rawTuple] using hseries
    have hcoeff : ((S.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
      rw [heq]
      exact hsum
    exact hcoeff
  have hSflag : FieldFlagIdentity S source.coordinates := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact scalar_domain_subset source Q
    · intro x hx
      funext i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hsc := scalar_scale_eq_Q source Q hxQ i
      simp only [RealPacketField.scale, dif_pos hx]
      exact hsc
    · intro x hx i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hbg := scalar_background_eq_Q source Q hxQ i
      exact hbg
    · obtain ⟨R⟩ := packet_request_exists source.scaleCount
        source.ordinaryCount source.freeCount source.point
      exact scalar_covered_all_zero source Q R
  have hSroom : ∀ j, S.core.realDomain ⊆ (source.raw j).core.realDomain := by
    intro j
    exact scalar_room_all_zero source Q j
  have hSctx : S.core.realDomain ⊆ source.context.core.realDomain :=
    Q.actual.restriction.real_subset
  have hSsum : ∀ x ∈ S.core.realDomain,
      S.value x = ∑ j, (source.raw j).value x ^ 2 := fun x _ => rfl
  have hStarget : ∀ x ∈ S.core.realDomain, x ∈ source.selected →
      source.map x ∈ T.domain :=
    fun x hx hs => scalar_target_all_zero source Q hx hs
  refine ⟨{ normalization := {
    normalized := fun j => source.raw j
    exponent := fun _ => 0
    positive := hpos
    normalized_flag := fun j => source.raw_flag j
    raw_room := fun j => subset_rfl
    normalization := by
      intro j x hx
      exact hnorm j x
    scalar := S
    scalar_flag := hSflag
    scalar_positive := hSpos
    scalar_room := hSroom
    sum_squares := hSsum
    scalar_context_subset := hSctx
    scalar_target := hStarget }
            recipe := {
      normalization := fun _ => .unchanged
      squares := {
        tuple := A
        input_core := fun j => rfl
        input_data := fun j => HEq.rfl
        realization := .mapped Q } }
            outputSource := .maps
              (normalizationOutputMaps source.raw source.raw S eval eval Q.evaluationMap)
            preparationTrace := {
              normalizedEval := eval
              scalarEval := Q.evaluationMap
              output_eq := rfl } }, ⟨_, rfl⟩, rfl⟩

/-- Retain the source of the all-zero normalization. -/
theorem allZeroScalarNormalizationRecipeWithSource {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (hAllZero : ∀ j, (source.raw j).core.tree.array.IsZero) :
    Nonempty (ScalarNormalizationSourceData source (.maps eval)) := by
  obtain ⟨N, _⟩ := allZeroScalarNormalizationRecipeWithMappedSquares source eval hAllZero
  exact ⟨N⟩

/-- Forget only the source of the selected normalization and squares recipe. -/
theorem allZeroScalarNormalizationRecipe {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (hAllZero : ∀ j, (source.raw j).core.tree.array.IsZero) :
    Nonempty (Σ N : Hilbert16.RawPackets.ScalarNormalizationData source,
      ResidualScalarRecipe source.context source.raw N.normalized N.exponent
        N.scalar) := by
  obtain ⟨N⟩ := allZeroScalarNormalizationRecipeWithSource source eval hAllZero
  exact ⟨N.erase⟩

end Hilbert16.TerminalModels.TerminalRecipe
