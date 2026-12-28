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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRestoreReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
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
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Restoring the leading factor on the corrected chart -/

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

private theorem germ_nonzero {d p : ℕ} {a : Space d} {g : Space d → ℝ}
    (an : AnalyticAt ℝ g a)
    (low : g a ≠ 0 ∨ ∃ r < p, 0 < r ∧
      (∀ h < r, ∀ v, iteratedFDeriv ℝ h g a (fun _ => v) = 0) ∧
        ∃ v, iteratedFDeriv ℝ r g a (fun _ => v) ≠ 0) :
    realCoefficientGerm g an ≠ 0 := by
  rcases low with unit | ⟨r, _, _, _, v, jet⟩
  · exact scheduled_germ_of_jet an (v := 0) (q := 0)
      (by rw [iteratedFDeriv_zero_apply]; exact unit)
  · exact scheduled_germ_of_jet an jet

theorem nonzero : realCoefficientGerm Z.limit.value Z.limit.analytic_at ≠ 0 :=
  germ_nonzero Z.limit.analytic_at Z.lower

variable (α : Space m) {b' : Fin (d+1)}
    (factor : ∀ x ∈ (Y 0).core.realDomain,
      (Y i).value x = (Y b').value x * Real.exp (∑ j, α j * (Y 0).scale x j))

include factor in
theorem division {h : Fin (J.correction.result.d+1)}
    (read : ∀ᶠ x in J.correction.result.sourceFilter, (J.correction.result.slots h).value x =
      (Y b').value (R.paired.project (J.replay.physical x))) :
    ∀ᶠ x in J.correction.result.sourceFilter,
      PacketFormula.value J.correction.result.slots
        (scheduledQuotient J.correction.result Z.slot J.replay.pair.width p) x =
      (J.correction.result.slots h).value x /
        J.correction.result.field.monomial (restoredExponent (R := R) J.replay J.correction α) x := by
  have div := original_division (R := R) J.replay J.correction α factor read
  filter_upwards [Z.identity, div] with x eq shift
  exact eq.self_of_nhds.trans shift

include factor in
theorem restore (formation : ScheduledPreparedFormationOn source)
    {h : Fin (J.correction.result.d+1)}
    (read : ∀ᶠ x in J.correction.result.sourceFilter, (J.correction.result.slots h).value x =
      (Y b').value (R.paired.project (J.replay.physical x)))
    (active : ¬ (J.correction.result.slots h).core.tree.array.IsZero) :
    let η := restoredExponent (R := R) J.replay J.correction α
    (first_paired_exponent _ active).choose = η ∧
      ∀ side, ((J.correction.result.slots h).core.tree.array side).coeff η =
        realCoefficientGerm Z.limit.value Z.limit.analytic_at :=
  scheduled_restore_leading formation J.uncut h active _ Z.read Z.limit Z.nonzero
    (Z.division α factor read)

end Reduced

#print axioms Reduced.nonzero
#print axioms Reduced.division
#print axioms Reduced.restore

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
