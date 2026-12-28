import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTupleEvalMap
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.LocalElimination.Source.CanonicalMonomialMapSamples
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.CanonicalMonomialSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.PerResidual
/-! # Residual normalization retaining the local sample maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

/-- Multiply the raw residual by the selected displayed monomial while
retaining the map that acts on the actual local functions.
Source: `04-calculus.tex:95–109,223–241,245–354`,
`11-counting.tex:864–894`. -/
def shiftedResidualWithSamples {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (hlower : ∀ (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0)
    (eval : PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (raw : MapSampleTransport eval.toLoose) :
    {W : MapNormalizedResidual source j // Nonempty (MapSampleTransport W.evalMap.toLoose)} := by
  let chosen := canonicalMonomialSourceWithSamples (source.raw j)
    (exponentCoordinates source.scaleCount (-δ))
  let mono := chosen.val
  let M := mono.packet
  let A := monomialPacketTuple (source.raw j).core (source.raw j).data
    (source.raw j).path_supply M
  let ev := monomialPacketTupleEvalMap (source.raw j).core (source.raw j).data
    (source.raw j).path_supply M
  let P := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket A
    (fun i => (ev i).toLoose)
    (PacketPolynomial.mul (PacketPolynomial.input 0) (PacketPolynomial.input 1))
    (source.raw j).data
    (fun i R => (ev i).controlsSame R)
    (fun i => (ev i).growthControlInvariant)
  let Q := shiftedField source j δ M P
  let productRecipe : MonomialProductRecipe (source.raw j) Q δ :=
    { base := source.raw j
      arity := 2
      tuple := A
      rawIndex := 0
      monomialIndex := 1
      monomial := M
      taylor_unit := mono.taylor_unit
      raw_core := rfl
      raw_data := HEq.rfl
      monomial_core := rfl
      monomial_data := HEq.rfl
      realization := .mapped P }
  have hfree : Q.core.freeDomain = source.context.core.freeDomain := by
    have h1 : P.core.freeDomain = (source.raw j).core.freeDomain :=
      P.free_domain
    have h2 : (source.raw j).core.freeDomain = source.context.core.freeDomain :=
      source.free_domain j
    have hDef : Q.core.freeDomain = P.core.freeDomain := rfl
    rw [hDef, h1, h2]
  have hbgAtlas : Q.core.backgroundAtlas = source.context.core.backgroundAtlas := by
    have h1 : P.core.backgroundAtlas = (source.raw j).core.backgroundAtlas := by
      have h := P.actual.restriction.backgroundAtlas
      simpa [shiftedField] using h
    have h2 : (source.raw j).core.backgroundAtlas =
        source.context.core.backgroundAtlas :=
      source.backgroundAtlas j
    have hDef : Q.core.backgroundAtlas = P.core.backgroundAtlas := rfl
    rw [hDef, h1, h2]
  have hbg : Q.core.background = source.context.core.background := by
    have h1 : P.core.background = (source.raw j).core.background :=
      P.actual.restriction.background
    have h2 : (source.raw j).core.background = source.context.core.background :=
      source.background j
    have hDef : Q.core.background = P.core.background := rfl
    rw [hDef, h1, h2]
  have hlog : Q.core.logarithm = source.context.core.logarithm := by
    have h1 : P.core.logarithm = (source.raw j).core.logarithm :=
      P.actual.restriction.logarithm
    have h2 : (source.raw j).core.logarithm = source.context.core.logarithm :=
      source.logarithm j
    have hDef : Q.core.logarithm = P.core.logarithm := rfl
    rw [hDef, h1, h2]
  have hlift : Q.core.realLift = source.context.core.realLift := by
    have h1 : P.core.realLift = (source.raw j).core.realLift :=
      P.actual.restriction.lift
    have h2 : (source.raw j).core.realLift = source.context.core.realLift :=
      source.lift j
    have hDef : Q.core.realLift = P.core.realLift := rfl
    rw [hDef, h1, h2]
  have samples : ∀ i, MapSampleTransport (ev i).toLoose := by
    refine Fin.cases (motive := fun i : Fin 2 => MapSampleTransport (ev i).toLoose)
      (MapSampleTransport.identity (source.raw j).core) ?_
    intro i
    exact chosen.property.some
  refine ⟨
    { field := Q
      exponent := δ
      evalMap := eval.comp P.evaluationMap
      recipe := .shifted productRecipe
      positive := shifted_positive source j δ hlower M P
      flag := shifted_flag_all source j δ M P
      room := shifted_room_all source j δ M P
      normalization := fun x hx => shifted_normalization_eq source j δ M P hx
      free_domain := hfree
      backgroundAtlas := hbgAtlas
      background := hbg
      logarithm := hlog
      lift := hlift }, ?_⟩
  exact ⟨raw.comp (polynomialMapSamples A (fun i => (ev i).toLoose)
    (.mul (.input 0) (.input 1)) samples) (.of_controlsSame P.evaluationMap.controlsSame)⟩

/-- Formal zero terms retain their raw map, and other terms retain
the exact monomial product map. -/
def normalizedResidualWithSamples
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (raw : ∀ j, MapSampleTransport (eval j).toLoose)
    (δ : Retest.FlagExponent source.scaleCount)
    (lower : ∀ (j : Fin T.equationCount) (side : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array side).coeff ν = 0)
    (j : Fin T.equationCount) :
    {W : MapNormalizedResidual source j // Nonempty (MapSampleTransport W.evalMap.toLoose)} := by
  classical
  by_cases zero : (source.raw j).core.tree.array.IsZero
  · exact ⟨unchangedMapResidual source j (eval j) zero, ⟨raw j⟩⟩
  · exact shiftedResidualWithSamples source j δ (lower j) (eval j) (raw j)

#print axioms shiftedResidualWithSamples
#print axioms normalizedResidualWithSamples

end Hilbert16.TerminalModels.TerminalRecipe
