import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterNormalized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOutput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReducedUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSmallTotal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTopLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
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
/-! # The visible scalar when the transverse width dominates -/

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


namespace Output

variable {R} (Y₀ : R.Output)

theorem sample_cap (hl : 0 < l) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop,
      |R.centerSum (E.anchors.point j)| ≤ K * Fit.baseWidth E Y₀.exponent l j ^ (2*l) := by
  refine ⟨|Y₀.value|+1, le_add_of_nonneg_left (abs_nonneg _), ?_⟩
  filter_upwards [(Y₀.on_samples hl).abs.eventually (ge_mem_nhds (lt_add_one _))] with a h
  have pos : 0 < Fit.baseWidth E Y₀.exponent l a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  rwa [abs_div, abs_of_pos (pow_pos pos _), div_le_iff₀ (pow_pos pos _)] at h

end Output

namespace Independent.Realized


variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)


set_option maxHeartbeats 800000 in
/-- Both the positive field and its nonzero limit hold on the
completed ordinary chart, including the case of a newly free
parameter. Source: `05-elimination.tex:818–834`. -/
theorem dominant (out : R.Output) (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (high : 1 < p) (large : p < (4*N+4+t)+4*N)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (pos : ∀ a, 0 < ρ a) (regular : U.prepared.ratio U.prepared.result.b ≠ 0)
    (small : Tendsto (fun a => Fit.baseWidth E out.exponent l a / ρ a) atTop (𝓝 0)) :
    ∃ Z : J.Reduced, Z.limit.value J.correction.result.b ≠ 0 := by
  have bound := U.small_total J.replay formation (by omega) out.graph pos out.positive hl small (out.unit hl)
  have formed := U.form_of_small J.replay J.correction formation uncut high large multiple hl an coeff top bound
  obtain ⟨K, hK, cap⟩ := out.sample_cap hl
  obtain ⟨c, ne, lim⟩ := J.leading_limit formation pos high multiple hl regular
    (σ := Fit.baseWidth E out.exponent l) (fun _ => (Real.rpow_pos_of_pos (Real.exp_pos _) _).le) small hK cap
  obtain ⟨Z, eq⟩ := J.reduced_unit ne lim formed
  exact ⟨Z, eq.trans_ne ne⟩

end Independent.Realized

#print axioms Output.sample_cap
#print axioms Independent.Realized.dominant

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
