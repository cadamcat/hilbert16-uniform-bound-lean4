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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOriginal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRestored
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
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
/-! # The restored order for an arbitrary scalar slot -/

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


private theorem collect_order {D : ScheduledPreparedEndpoint source} {h : Fin (D.d+1)}
    {g : Space D.n → ℝ} (an : AnalyticAt ℝ g D.b) {η : FlagExponent D.m} {p : ℕ}
    (coeff : ∀ active : ¬ (D.slots h).core.tree.array.IsZero,
      (first_paired_exponent _ active).choose = η ∧
        ∀ side, ((D.slots h).core.tree.array side).coeff η = realCoefficientGerm g an)
    (low : g D.b ≠ 0 ∨ ∃ r < p, 0 < r ∧
      (∀ j < r, ∀ v, iteratedFDeriv ℝ j g D.b (fun _ => v) = 0) ∧
        ∃ v, iteratedFDeriv ℝ r g D.b (fun _ => v) ≠ 0) :
    (D.slots h).core.tree.array.IsZero ∨
      ∃ G : ScheduledLeading D h, G.exponent = η ∧ (G.germ D.b ≠ 0 ∨ ∃ r < p, G.Order r) := by
  by_cases active : (D.slots h).core.tree.array.IsZero
  · exact Or.inl active
  obtain ⟨index, matchCoeff⟩ := coeff active
  have first : FirstPairedExponent (D.slots h).core η := by
    rw [← index]
    exact (first_paired_exponent _ active).choose_spec
  exact Or.inr ⟨⟨η, first, g, an, matchCoeff⟩, rfl, low⟩

namespace Independent.Realized


variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)


namespace Reduced

variable {J} (Z : J.Reduced)

include Z in
set_option maxHeartbeats 800000 in
/-- Use the original slot, with the original leading monomial
restored, for the smaller directional call. The same scalar can
then be used by every further substitution.
Source: `05-elimination.tex:687–705,790–816`. -/
theorem slot_order (formation : ScheduledPreparedFormationOn source)
    (α : Space m) {b' : Fin (d+1)}
    (factor : ∀ x ∈ (Y 0).core.realDomain,
      (Y i).value x = (Y b').value x * Real.exp (∑ j, α j * (Y 0).scale x j))
    {h : Fin (J.correction.result.d+1)}
    (read : ∀ᶠ x in J.correction.result.sourceFilter, (J.correction.result.slots h).value x =
      (Y b').value (R.paired.project (J.replay.physical x))) :
    let D := J.correction.result
    (D.slots h).core.tree.array.IsZero ∨
      ∃ G : ScheduledLeading D h, G.exponent = restoredExponent (R := R) J.replay J.correction α ∧
        (G.germ D.b ≠ 0 ∨ ∃ r < p, G.Order r) :=
  collect_order (D := J.correction.result) (h := h) (g := Z.limit.value) Z.limit.analytic_at
    (Z.restore α factor formation read) Z.lower

end Reduced

end Independent.Realized

#print axioms Independent.Realized.Reduced.slot_order

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
