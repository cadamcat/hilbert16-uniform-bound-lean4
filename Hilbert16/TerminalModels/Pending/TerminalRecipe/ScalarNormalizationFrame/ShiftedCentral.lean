import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
/-! # The real product of a raw packet and its current monomial

Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets


/-- The shifted product is analytic on the product domain. -/
theorem frame_shifted_value_analytic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j)) :
    AnalyticOnNhd ℝ
      (fun x => (source.raw j).value x * (source.raw j).monomial (-δ) x) P.core.realDomain := by
  have hsub : P.core.realDomain ⊆ (source.raw j).core.realDomain := by
    have h := P.actual.input_room (finSumFinEquiv (Sum.inl j))
    rw [frameMonomialTuple_core_inl] at h
    exact h
  have hraw : AnalyticOnNhd ℝ (fun x => (source.raw j).value x) P.core.realDomain :=
    (source.raw j).analytic.mono hsub
  have hmon : AnalyticOnNhd ℝ (fun x => (source.raw j).monomial (-δ) x) P.core.realDomain :=
    (monomial_analytic (source.raw j) (-δ)).mono hsub
  exact hraw.mul hmon

/-- The shifted central values are the complex product of the raw and monomial values. -/
theorem frame_shifted_central_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ P.core.realDomain) :
    (P.core.realCentral x hx).value =
      (((source.raw j).value x * (source.raw j).monomial (-δ) x : ℝ) : ℂ) := by
  classical
  have hmemR : x ∈ (source.raw j).core.realDomain := by
    have h := P.actual.input_room (finSumFinEquiv (Sum.inl j)) hx
    rw [frameMonomialTuple_core_inl] at h
    exact h
  have hmemM : x ∈ (Mon j).core.realDomain := by
    have h := P.actual.input_room (finSumFinEquiv (Sum.inr j)) hx
    rw [frameMonomialTuple_core_inr] at h
    exact h
  have hreal' : (P.core.realCentral x hx).value =
      (((frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inl j))).realCentral x
          (P.actual.input_room (finSumFinEquiv (Sum.inl j)) hx)).value *
        (((frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inr j))).realCentral x
          (P.actual.input_room (finSumFinEquiv (Sum.inr j)) hx)).value :=
    P.actual.real_identity x hx
  have hraw : (((frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inl j))).realCentral x
          (P.actual.input_room (finSumFinEquiv (Sum.inl j)) hx)).value =
      ((source.raw j).value x : ℂ) :=
    (frame_realCentral_value_eq (frameMonomialTuple_core_inl source δ Mon j)
      (P.actual.input_room (finSumFinEquiv (Sum.inl j)) hx) hmemR).trans
      ((source.raw j).actual x hmemR)
  have hM : (((frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inr j))).realCentral x
          (P.actual.input_room (finSumFinEquiv (Sum.inr j)) hx)).value =
      Complex.exp (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
        ((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
    have hMid := (Mon j).real_identity x hmemM
    rw [frame_realCentral_value_eq (frameMonomialTuple_core_inr source δ Mon j)
      (P.actual.input_room (finSumFinEquiv (Sum.inr j)) hx) hmemM, hMid]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hxC : x ∈ (source.raw j).core.realDomain :=
      (Mon j).actual.restriction.real_subset hmemM
    have him : ((source.raw j).core.realLogarithm x hxC i).value.im = 0 :=
      (source.raw j).core.real_logarithm_values x hxC i
    have hscale : (source.raw j).core.realScaleFunction x i =
        Real.exp ((source.raw j).core.realLogarithm x hxC i).value.re :=
      ((source.raw j).core.realScale_identity x hxC i)
    have hexp : Complex.exp ((source.raw j).core.realLogarithm x hxC i).value =
        (((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
      rw [hscale, Complex.ofReal_exp]
      congr 1
      apply Complex.ext <;> simp [him]
    rw [hexp]
  have hmono : (((source.raw j).monomial (-δ) x : ℝ) : ℂ) =
      Complex.exp (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
        ((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
    have hmc := monomial_complex (source.raw j) (-δ) x
    have hscale_eq : ∀ i, (source.raw j).scale x i =
        (source.raw j).core.realScaleFunction x i := fun i =>
      RealPacketField.scale_eq_realScale _ hmemR i
    simp only [hscale_eq] at hmc
    have hpush : ((-(∑ i, exponentCoordinates source.scaleCount (-δ) i *
        (source.raw j).core.realScaleFunction x i) : ℝ) : ℂ) =
        (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
          (((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) : ℂ) := by
      push_cast
      ring
    rw [hpush] at hmc
    exact hmc
  rw [hreal', hraw, hM, ← hmono, Complex.ofReal_mul]

/-- Shifted product field: the raw packet times the inverse monomial, on the product packet. -/
def frameShiftedField {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly _ j)) :
    RealPacketField source.Tag source.signature source.ordinaryCount source.point where
  core := P.core
  data := P.data
  path_supply := P.path_supply
  value := fun x => (source.raw j).value x * (source.raw j).monomial (-δ) x
  analytic := frame_shifted_value_analytic source j δ Mon P
  actual := fun x hx => frame_shifted_central_eq source j δ Mon P hx

end Hilbert16.TerminalModels.TerminalRecipe
