import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedDomain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leading unit on the transverse graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  {R : ScheduledPromotionReplay E O w} {i : Fin (E.d + 1)}

variable {U : R.Calibrated} (G : U.Solution i)

namespace Calibrated.Solution

def exponent : FlagExponent G.result.m :=
  raiseExponent G.chart.oldNode R.actualExponent

theorem exponent_positive : 0 < G.exponent := by
  have lt := raiseExponent_strictMono G.chart.oldNode R.actualExponent_positive
  change raiseExponentAdd G.chart.oldNode 0 < G.exponent at lt
  rwa [map_zero] at lt

/-- After the solve the signed transverse field has a strict positive
monomial and an ordinary exponential unit on its whole product.
Source: `05-elimination.tex:103–135,725–729`. -/
theorem signed_unit (transverse : ScheduledTransverse E i) :
    ∃ v : Space G.result.n, ∀ x ∈ G.result.field.core.realDomain,
      (G.result.slots (G.slot (R.paired.slot i))).value x =
        G.result.field.monomial G.exponent x *
          (lateralSign R.sign * Real.exp (-(R.constant + ∑ j, v j * packetOrdinaryInput x j))) := by
  obtain ⟨v, eq⟩ := G.ordinary_remainder transverse
  refine ⟨v, fun x hx => ?_⟩
  have mono : G.result.field.monomial G.exponent x =
      R.result.field.monomial R.actualExponent (G.chart.map x) := by
    simp only [RealPacketField.monomial, exponent, raiseExponent, exponentCoordinates_ofCoordinates,
      extendScaleCoefficient_sum]
    exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
      congrArg (exponentCoordinates R.result.m R.actualExponent j * ·) (G.chart.current_scale x hx j))
  rw [G.reads _ _ hx, G.equation _ hx, eq x, mono, mul_left_comm]

/-- At the prescribed exponent the transverse slot has a nonzero
common leading germ. This also covers a replacement by a free input.
Source: `05-elimination.tex:627–635,687–729`. -/
theorem leading_unit (formation : ScheduledPreparedFormationOn source)
    (transverse : ScheduledTransverse E i) :
    let j := G.slot (R.paired.slot i)
    FirstPairedExponent (G.result.slots j).core G.exponent ∧
      ∃ (g : Space G.result.n → ℝ) (an : AnalyticAt ℝ g G.result.b),
        (∀ side, ((G.result.slots j).core.tree.array side).coeff G.exponent = realCoefficientGerm g an) ∧
          g G.result.b ≠ 0 := by
  let j := G.slot (R.paired.slot i)
  obtain ⟨v, read⟩ := G.signed_unit transverse
  let f (t : Space G.result.n) := lateralSign R.sign * Real.exp (-(R.constant + ∑ a, v a * t a))
  have cont : Continuous f := by unfold f; fun_prop
  have ne : f G.result.b ≠ 0 :=
    mul_ne_zero (by cases R.sign <;> simp [lateralSign]) (Real.exp_pos _).ne'
  have factor (x : Space (G.result.n + G.result.k)) (hx : x ∈ (G.result.slots 0).core.realDomain) :
      (G.result.slots j).value x = (G.result.slots 0).monomial G.exponent x * f (packetOrdinaryInput x) :=
    read x hx
  have bound : BoundedNear G.result.anchors.point G.result.b
      (value G.result.slots (.mul (.base j) (.monomial (-exponentCoordinates G.result.m G.exponent)))) := by
    apply (bounded_ordinary cont.continuousAt G.result.anchors.point).of_domain_eq (P := G.result.slots 0)
    intro x hx
    simp only [value, PacketFormula.eval, factor x hx, RealPacketField.monomial,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [mul_comm (Real.exp _) (f _), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have limit : Tendsto (fun a => scheduledSamples G.result j a /
      (G.result.slots 0).monomial G.exponent (G.result.anchors.point a)) atTop (𝓝 (f G.result.b)) := by
    refine ((cont.tendsto G.result.b).comp G.result.anchors.ordinary_converges).congr fun a => ?_
    rw [scheduledSamples, factor _ (G.result.anchors.admissible a)]
    exact (eq_div_iff (Real.exp_pos _).ne').mpr (mul_comm _ _)
  obtain ⟨first, g, an, germ, atBase⟩ :=
    scheduled_leading_of_bounded_quotient formation G.result j G.exponent bound ne limit
  exact ⟨first, g, an, germ, atBase.trans_ne ne⟩

#print axioms exponent_positive
#print axioms signed_unit
#print axioms leading_unit

end Calibrated.Solution
end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
