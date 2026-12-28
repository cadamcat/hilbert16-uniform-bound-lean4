import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAdjoinedReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterEarlierColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterHeld
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScaled
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTrack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVariation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledHeldStationary
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassivePair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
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
/-! # The physical correction of the inherited parameter response -/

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


variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
    {q N t order : ℕ} {ξ : Fin (E.n+E.k)} {S : Rows V q} {X : ScheduledParameterRows E q ξ}
    (J : U.Realized (R.parameterSquare S X) N order t)

variable {σ : ℕ → ℝ} {M B a : ℕ} {Q : Mark V' R.position.before} (P₁ : U.Paired Q)
  {η : Fin (R.position.before.n+R.position.before.k)} {ζ : Fin (Q.position.before.n+Q.position.before.k)}

private theorem earlier_bound {D : ScheduledPreparedEndpoint source}
    (ok : D.NoCut) (p : ScheduledPreparedPosition source (D.n+D.k)) (mem : p ∈ D.path) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ j in atTop, ‖fderiv ℝ p.input (D.anchors.point j)‖ ≤ G := by
  obtain ⟨G, hG, jets⟩ := ok.common_forward 1
  refine ⟨G, hG, ?_⟩
  filter_upwards [(D.near_self.tendsto_source strictMono_id).eventually jets] with j cap
  have bound := (cap.2 p mem).2.2 1 le_rfl le_rfl
  rw [norm_iteratedFDeriv_one] at bound
  exact bound

set_option maxHeartbeats 2800000 in
/-- Accuracy can be increased after the power of the physical
inverse is fixed. The resulting variation is stationary in every
physical coordinate and has unit derivative in the inherited
parameter. All entries of the earlier argument have the required
accuracy, including the two new entries.
Source: `05-elimination.tex:636–658,870–898,936–968`. -/
theorem stationary (formation : ScheduledPreparedFormationOn source) (front : U.Front)
    (ok : E.NoCut) (old : H.endpoint.NoCut) (orderPos : 1 ≤ order)
    (parameter : U.parameter ∉ range U.paired.position)
    (scale : U.Scaled σ M) (bound : R.WithParameter S ξ σ B)
    (fresh : η ∉ range R.paired.position) (held : ScheduledPassivePair R.position.before Q.position η ζ)
    (depth : t = a+(2*(M+1))*(4*N+1)+B)
    (response : R.Response S ξ (Pi.single η 1) σ (a+(2*(M+1))*(4*N+1))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∃ d, ScheduledFrozen J.correction.result d ∧ d J.parameter = 1 ∧
      fderiv ℝ J.physicalMap (J.correction.result.anchors.point j) d = 0 ∧
      ‖fderiv ℝ (P₁.prior.position.input ∘ J.replay.complete.map)
        (J.correction.result.anchors.point j) d - Pi.single (P₁.g.position ζ) 1‖ ≤
        K * σ (J.selected j) ^ a := by
  obtain ⟨K, hK, approximate⟩ := J.earlier_column P₁ formation front ok orderPos scale bound
    fresh held depth response
  obtain ⟨L, hL, inverse⟩ := J.scaled_inverse formation scale old parameter
  let mark := P₁.prior.corrected J.replay J.correction
  obtain ⟨G, hG, jets⟩ := earlier_bound J.uncut mark.position mark.member
  refine ⟨K + G*(L*K), add_pos hK (mul_pos hG (mul_pos hL hK)), ?_⟩
  filter_upwards [approximate, inverse, jets,
    J.strict.tendsto_atTop.eventually (scale.small.eventually (ge_mem_nhds one_pos))] with j h inv cap low
  let x := J.correction.result.anchors.point j
  exact scheduled_stationary (D := J.correction.result) (E := H.endpoint)
    (q := P₁.prior.position.before.n+P₁.prior.position.before.k)
    (fderiv ℝ J.physicalMap x) (fderiv ℝ (P₁.prior.position.input ∘ J.replay.complete.map) x)
    (scale.positive (J.selected j)) low hG hL hK (ξ := J.parameter) (a := a)
    (N := (2*(M+1))*(4*N+1)) inv cap (v := J.initialDirection j)
    (J.initial_frozen j) (J.initial_parameter j) h.1 h.2.1 (z := Pi.single (P₁.g.position ζ) 1) h.2.2

end Independent.Realized

#print axioms Independent.Realized.stationary

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
