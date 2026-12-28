import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLaterWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The realization supplied to a deferred chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


/-- Realize the numerical scale on a previously chosen active
chart. Only one new variable is needed. It can be ordinary or free.
A further selection is allowed in testing the monomial, without
changing the retested history.
Source: `05-elimination.tex:636–658,836–849,870–880,984–1016`. -/
structure RealizedFloor (D : ScheduledPreparedEndpoint source) (δ : ℕ → ℝ) where
  base : D.Correction
  kept : ∀ a, base.result.anchors.point a = D.anchors.point (base.index a)
  chart : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention base.result chart
  history : paired.Chronological id (fun _ _ g => g.LeadingComparison)
  samples : paired.ExactSamples id
  family : ScheduledRetestFamily chart
  parameter : Fin (chart.n+chart.k)
  extra : parameter ∉ range paired.position
  size : chart.n + chart.k = D.n + D.k + 1
  s : ℕ → ℕ
  strict : StrictMono s
  factor : ℝ
  positive : 0 < factor
  exponent : FlagExponent chart.m
  order : 0 < exponent
  ratio : Tendsto (fun a => chart.field.monomial exponent (chart.anchors.point (s a)) /
    (δ (base.index (s a)) / factor)) atTop (𝓝 1)

namespace Terminal

abbrev Supply (T₀ : Terminal V) := RealizedFloor T₀.last (V.width.value ∘ T₀.clock)

variable {T₀ : Terminal V} (D : T₀.Supply)

def cost (a : ℕ) := V.width.value (T₀.clock (D.base.index (D.s a))) / D.factor

theorem cost_pos (a : ℕ) : 0 < cost (T₀ := T₀) D a := div_pos (V.width.positive _) D.positive

theorem cost_small : Tendsto (cost (T₀ := T₀) D) atTop (𝓝 0) := by
  have limit := (V.width.tends_zero.comp
    (T₀.strict.comp (D.base.strict.comp D.strict)).tendsto_atTop).div_const D.factor
  rw [zero_div] at limit
  exact limit

abbrev Occurrence (T₀ : Terminal V) (D : T₀.Supply) :=
  (T₀.mark.atCorrection D.base).Insertion D.paired D.parameter

theorem occurrence : ∃ I : T₀.Occurrence D, I.Aligned :=
  (T₀.mark.atCorrection D.base).aligned_insertion D.history (D.base.uncut T₀.uncut) D.extra

end Terminal

#print axioms Terminal.cost_pos
#print axioms Terminal.cost_small
#print axioms Terminal.occurrence

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
