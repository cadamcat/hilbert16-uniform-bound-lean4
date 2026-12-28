import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Matching.NormalizationSupport
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedCentral
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
/-! # Positivity, flag, room and normalization of a frame-shifted residual

Source: `04-calculus.tex:245–354`; `11-counting.tex:872–879`.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- The shifted product is formally positive from the common lower bound of the raw residual. -/
theorem frame_shifted_positive {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (hlower : ∀ (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j)) :
    P.core.tree.array.IsPositive := by
  classical
  intro sign ν hν
  have hform := P.formal sign
  have hMform := (Mon j).formal sign
  have hround : exponentOfCoordinates source.scaleCount
      (exponentCoordinates source.scaleCount (-δ)) = -δ :=
    exponentOfCoordinates_coordinates source.scaleCount (-δ)
  rw [hround] at hMform
  have hi0 := frameMonomialTuple_core_inl source δ Mon j
  have hi1 := frameMonomialTuple_core_inr source δ Mon j
  have hcomb : (P.core.tree.array sign).toHahnSeries =
      ((HahnSeries.single (-δ) 1 * ((source.raw j).core.tree.array sign).toHahnSeries) *
        ((Mon j).formalUnit sign).toHahnSeries) := by
    rw [hform, frameMonomialPoly_series]
    simp only [hi0, hi1]
    rw [hMform]
    ring
  have hcoeff := shifted_series_positive
    (((source.raw j).core.tree.array sign).toHahnSeries)
    (((Mon j).formalUnit sign).toHahnSeries) δ
    (fun μ hμ => hlower sign μ hμ)
    (fun μ hμ => (Mon j).unit_positive sign μ hμ) ν hν
  have htohahn : ((P.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
    rw [hcomb]
    exact hcoeff
  exact htohahn

/-- The shifted field has the source flag: domain, scales and backgrounds through the context. -/
theorem frame_shifted_flag {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j)) :
    FieldFlagIdentity (frameShiftedField source j δ Mon P) source.coordinates := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact P.actual.restriction.real_subset.trans source.context_flag.domain
  · intro x hx
    funext i
    have hxP : x ∈ P.core.realDomain := hx
    have hxC : x ∈ source.context.core.realDomain := P.actual.restriction.real_subset hxP
    have hlog := restriction_realLogarithm_eq P.actual.restriction hxP i
    have hctx := source.context_flag.scales x hxC
    have hscale : source.context.scale x i = source.coordinates.scale x i :=
      congrFun hctx i
    have hctxscale : source.context.scale x i =
        Real.exp ((source.context.core.realLogarithm x hxC i).value.re) := by
      simp only [RealPacketField.scale, dif_pos hxC]
    rw [hctxscale] at hscale
    have hSscale : (frameShiftedField source j δ Mon P).scale x i =
        Real.exp ((P.core.realLogarithm x hxP i).value.re) := by
      simp only [RealPacketField.scale, dif_pos hx]
      rfl
    rw [hSscale, hlog]
    exact hscale
  · intro x hx i
    have hxP : x ∈ P.core.realDomain := hx
    have hxC : x ∈ source.context.core.realDomain := P.actual.restriction.real_subset hxP
    have hbg := restriction_realBackground_eq P.actual.restriction hxP i
    have hctx := source.context_flag.backgrounds x hxC i
    have hSbg : ((frameShiftedField source j δ Mon P).core.realBackground x hx i).value =
        ((P.core.realBackground x hxP i).value) := rfl
    rw [hSbg, hbg]
    exact hctx
  · obtain ⟨R⟩ := packet_request_exists source.scaleCount
      source.ordinaryCount source.freeCount source.point
    exact PacketRestriction.reference_covered source.context_flag P.actual.restriction R

/-- The shifted product lies in the raw domain. -/
theorem frame_shifted_room {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j)) :
    (frameShiftedField source j δ Mon P).core.realDomain ⊆ (source.raw j).core.realDomain := by
  have h := P.actual.input_room (finSumFinEquiv (Sum.inl j))
  rw [frameMonomialTuple_core_inl] at h
  exact h

/-- The shifted field and the raw packet have the same monomials on the shifted domain. -/
theorem frame_shifted_monomial_agree {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j))
    (ν : Retest.FlagExponent source.scaleCount)
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (frameShiftedField source j δ Mon P).core.realDomain) :
    (source.raw j).monomial ν x = (frameShiftedField source j δ Mon P).monomial ν x := by
  have hxP : x ∈ P.core.realDomain := hx
  have hxR : x ∈ (source.raw j).core.realDomain := frame_shifted_room source j δ Mon P hxP
  have hscale_raw : ∀ i, (source.raw j).scale x i =
      (frameShiftedField source j δ Mon P).scale x i := by
    intro i
    have hraw : (source.raw j).scale x i = source.coordinates.scale x i := by
      have h := (source.raw_flag j).scales x hxR
      exact congrFun h i
    have hshift : (frameShiftedField source j δ Mon P).scale x i =
        source.coordinates.scale x i := by
      have h := (frame_shifted_flag source j δ Mon P).scales x hx
      exact congrFun h i
    rw [hraw, hshift]
  simp only [RealPacketField.monomial]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hscale_raw i]

/-- The raw residual is the shifted monomial times the shifted field. -/
theorem frame_shifted_normalization_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (frameShiftedField source j δ Mon P).core.realDomain) :
    (source.raw j).value x =
      (frameShiftedField source j δ Mon P).monomial δ x *
        (frameShiftedField source j δ Mon P).value x := by
  have hident := shifted_normalization_identity (source.raw j) δ x
  have hval : (source.raw j).value x * (source.raw j).monomial (-δ) x =
      (frameShiftedField source j δ Mon P).value x := rfl
  have hmono : (source.raw j).monomial δ x =
      (frameShiftedField source j δ Mon P).monomial δ x :=
    frame_shifted_monomial_agree source j δ Mon P δ hx
  rw [hmono, hval] at hident
  exact hident

/-- The sum of squares of finitely many normalized residuals is analytic on the scalar domain. -/
theorem frame_scalar_value_analytic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (normalized : Fin T.equationCount → RealPacketField source.Tag source.signature
      source.ordinaryCount source.point)
    (normTuple : PacketTuple source.context.core T.equationCount)
    (htuple : ∀ j, normTuple.core j = (normalized j).core)
    (Q : FramePolynomialPacket normTuple (squaresPolynomial T.equationCount)) :
    AnalyticOnNhd ℝ
      (fun x => ∑ j, (normalized j).value x ^ 2) Q.core.realDomain := by
  apply analyticOnNhd_finset_sum Q.core.realDomain_open
  intro j _
  have hsub : Q.core.realDomain ⊆ (normalized j).core.realDomain := by
    have h := Q.actual.input_room j
    rw [htuple j] at h
    exact h
  have hraw : AnalyticOnNhd ℝ (fun x => (normalized j).value x) Q.core.realDomain :=
    (normalized j).analytic.mono hsub
  have hsq : AnalyticOnNhd ℝ ((fun x => (normalized j).value x) *
      (fun x => (normalized j).value x)) Q.core.realDomain :=
    hraw.mul hraw
  exact AnalyticOnNhd.congr Q.core.realDomain_open hsq (fun x _ => by
    simp [pow_two, Pi.mul_apply])

end Hilbert16.TerminalModels.TerminalRecipe
