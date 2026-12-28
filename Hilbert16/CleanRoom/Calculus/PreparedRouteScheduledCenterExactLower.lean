import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterDegree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOriginal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRestored
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact descent after a fitted visible center -/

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


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

namespace Reduced

variable {J} (Z : J.Reduced)

private theorem zero_of_division {D : ScheduledPreparedEndpoint source} {f g : Space (D.n+D.k) → ℝ}
    {v : ℝ} (converges : Tendsto f D.sourceFilter (𝓝 v))
    (division : ∀ᶠ x in D.sourceFilter, f x = (D.slots 0).value x / g x)
    (vanish : ∀ a, (D.slots 0).value (D.anchors.point a) = 0) : v = 0 := by
  have on := D.near_self.tendsto_source strictMono_id
  apply tendsto_nhds_unique (converges.comp on)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [on.eventually division] with a h
  rw [Function.comp_apply, h, vanish, zero_div]

private theorem order_of_division {D : ScheduledPreparedEndpoint source} {f : Space (D.n+D.k) → ℝ}
    {g : Space D.n → ℝ} (an : AnalyticAt ℝ g D.b) {η : FlagExponent D.m} {p : ℕ}
    (converges : Tendsto f D.sourceFilter (𝓝 (g D.b)))
    (division : ∀ᶠ x in D.sourceFilter, f x = (D.slots 0).value x / D.field.monomial η x)
    (vanish : ∀ a, (D.slots 0).value (D.anchors.point a) = 0)
    (coeff : ∀ active : ¬ (D.slots 0).core.tree.array.IsZero,
      (first_paired_exponent _ active).choose = η ∧
        ∀ side, ((D.slots 0).core.tree.array side).coeff η = realCoefficientGerm g an)
    (low : g D.b ≠ 0 ∨ ∃ r < p, 0 < r ∧
      (∀ h < r, ∀ v, iteratedFDeriv ℝ h g D.b (fun _ => v) = 0) ∧
        ∃ v, iteratedFDeriv ℝ r g D.b (fun _ => v) ≠ 0) :
    (D.slots 0).core.tree.array.IsZero ∨ ∃ r < p, ScheduledLeadingOrder D r := by
  by_cases active : (D.slots 0).core.tree.array.IsZero
  · exact Or.inl active
  have zero := zero_of_division (D := D) (g := D.field.monomial η) converges division vanish
  obtain ⟨index, matchCoeff⟩ := coeff active
  obtain ⟨r, hr, pos, smaller, top⟩ := low.resolve_left (not_not.mpr zero)
  refine Or.inr ⟨r, hr, active, g, an, pos, ?_, smaller, top⟩
  intro side
  rw [index]
  exact matchCoeff side

include Z in
set_option maxHeartbeats 1000000 in
/-- In exact mode the scalar with the original leading factor
restored has smaller ordinary order, unless its formal data have
already vanished on the completed chart.
Source: `05-elimination.tex:623–626,687–705,790–816`. -/
theorem exact_lower (formation : ScheduledPreparedFormationOn source)
    (through : H.Through) (zero : ∀ a, P.value (A.point a) = 0)
    (α : Space m) (factor : ∀ x ∈ (Y 0).core.realDomain,
      (Y i).value x = (Y 0).value x * Real.exp (∑ j, α j * (Y 0).scale x j)) :
    (J.correction.result.slots 0).core.tree.array.IsZero ∨
      ∃ r < p, ScheduledLeadingOrder J.correction.result r := by
  have observed : ∀ᶠ x in J.correction.result.sourceFilter,
      (J.correction.result.slots 0).value x = (Y 0).value (R.paired.project (J.replay.physical x)) :=
    (original_inputs (R := R) J.replay J.correction).mono fun _ h => h.2.1
  exact order_of_division (D := J.correction.result) (p := p) (g := Z.limit.value)
    (η := restoredExponent (R := R) J.replay J.correction α)
    Z.limit.analytic_at (J.uncut.operand_limit Z.read Z.limit) (Z.division α factor observed)
    (J.correction.result.chain.zero_on_anchors (J.through through) zero)
    (Z.restore α factor formation observed) Z.lower

end Reduced

#print axioms Reduced.exact_lower

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
