import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedFacts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The real square sum of normalized polynomial packets

Source: 04-calculus.tex:245–313; 11-counting.tex:872–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.TerminalModels.TerminalRecipe
variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence}

/-- The real value and complete packet witnesses of the chosen square sum. -/
def squaresField
    (source : TerminalRawPacketData T)
    (N : Fin T.equationCount → RealPacketField source.Tag source.signature source.ordinaryCount source.point)
    (normTuple : PacketTuple source.context.core T.equationCount)
    (htuple : ∀ j, normTuple.core j = (N j).core)
    (Q : FramePolynomialPacket normTuple (squaresPolynomial T.equationCount)) :
  RealPacketField source.Tag source.signature source.ordinaryCount source.point :=
    { core := Q.core
      data := Q.data
      path_supply := Q.path_supply
      value := fun x => ∑ j, (N j).value x ^ 2
      analytic := by
        have hana := frame_scalar_value_analytic source N normTuple htuple Q
        simpa using hana
      actual := by
        intro x hx
        have hreal := Q.actual.real_identity x hx
        rw [hreal]
        set z : ComplexSpace T.equationCount :=
          fun j => ((normTuple.core j).realCentral x (Q.actual.input_room j hx)).value
        have hsame : (squaresPolynomial T.equationCount).eval z =
            (sumSquaresPoly T.equationCount).eval z := by
          rw [squaresPolynomial_eq_sumSquaresPoly]
        have heval := sumSquaresPoly_eval T.equationCount z
        rw [hsame, heval]
        push_cast
        refine Finset.sum_congr rfl ?_
        intro j _
        have hmem : x ∈ (N j).core.realDomain := by
          rw [← htuple j]
          exact Q.actual.input_room j hx
        have hz : z j = (((N j).value x : ℝ) : ℂ) :=
          (frame_realCentral_value_eq (htuple j) (Q.actual.input_room j hx) hmem).trans
            ((N j).actual x hmem)
        rw [hz] }

/-- Nonnegative series support is preserved by the finite square sum. -/
theorem squaresField_positive
    (source : TerminalRawPacketData T)
    (N : Fin T.equationCount → RealPacketField source.Tag source.signature source.ordinaryCount source.point)
    (normTuple : PacketTuple source.context.core T.equationCount)
    (htuple : ∀ j, normTuple.core j = (N j).core)
    (Q : FramePolynomialPacket normTuple (squaresPolynomial T.equationCount))
    (hNorm : ∀ j, (N j).Positive) : (squaresField source N normTuple htuple Q).Positive := by
  let Ssc := squaresField source N normTuple htuple Q
  intro sign ν hν
  have hformal := Q.formal sign
  have hseries := sumSquaresPoly_series
    (s := T.equationCount)
    (fun j => (N j).core.tree.array sign)
  have hposN : ∀ (j : Fin T.equationCount)
      (μ : Retest.FlagExponent source.scaleCount),
      μ < 0 → (((N j).core.tree.array sign).toHahnSeries).coeff μ = 0 := by
    intro j μ hμ
    exact hNorm j sign μ hμ
  have hsum := sum_squares_series_positive
    (fun j => ((N j).core.tree.array sign).toHahnSeries)
    (fun j μ hμ => hposN j μ hμ) ν hν
  have heq : (Ssc.core.tree.array sign).toHahnSeries =
      ∑ j, (((N j).core.tree.array sign).toHahnSeries *
        ((N j).core.tree.array sign).toHahnSeries) := by
    have hQ : Ssc.core = Q.core := rfl
    rw [hQ, hformal]
    rw [squaresPolynomial_eq_sumSquaresPoly]
    simpa only [htuple] using hseries
  have hcoeff : ((Ssc.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
    rw [heq]
    exact hsum
  exact hcoeff

/-- The scalar uses the original context flag on its exact restricted core. -/
theorem squaresField_flag
    (source : TerminalRawPacketData T)
    (N : Fin T.equationCount → RealPacketField source.Tag source.signature source.ordinaryCount source.point)
    (normTuple : PacketTuple source.context.core T.equationCount)
    (htuple : ∀ j, normTuple.core j = (N j).core)
    (Q : FramePolynomialPacket normTuple (squaresPolynomial T.equationCount)) :
    FieldFlagIdentity (squaresField source N normTuple htuple Q) source.coordinates := by
  let Ssc := squaresField source N normTuple htuple Q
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
      exact (RealPacketField.scale_eq_realScale Ssc hx i).trans
        (Q.core.realScale_identity x hxQ i)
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
    simpa only [squaresField] using hcov

end Hilbert16.RawPackets.ResidualNormalization
