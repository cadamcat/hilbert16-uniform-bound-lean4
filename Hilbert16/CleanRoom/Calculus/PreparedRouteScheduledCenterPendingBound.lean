import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterProduct
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRootRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Vanishing on the earlier product after a thickness solve -/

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

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

def productWidth := J.correction.result.field.monomial J.exponent

theorem product_width (x : Space (J.correction.result.n+J.correction.result.k)) :
    J.productWidth x = monomialValue J.replay.result.field J.replay.pair.width x := by
  change J.replay.result.field.monomial (exponentOfCoordinates J.replay.result.m J.replay.pair.width) x = _
  simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]

set_option maxHeartbeats 900000 in
theorem pending_bound (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (high : 1 < p) (large : p < (4*N+4+t)+4*N)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    {μ : FlagExponent R.position.before.m} (positive : 0 < μ)
    (eq : U.width = raiseExponent U.paired.node μ) (flat : R.Flat μ (2*l)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in J.correction.result.sourceFilter,
      |(Y i).value (J.physicalMap x)| ≤ K * J.productWidth x ^ p := by
  have limit := U.flat_ratio J.replay formation (by omega) positive eq flat
  have cap := real_bound (R := R) J.replay uncut U.aligned U.prepared.form high large
    an coeff top (K := 1) one_pos (by
      filter_upwards [limit.eventually (ge_mem_nhds one_pos)] with x h
      have pos : 0 < monomialValue J.replay.result.field J.replay.pair.width x := Real.exp_pos _
      exact total_controls multiple hl _ pos le_rfl ((div_le_iff₀ (pow_pos pos _)).mp h))
  obtain ⟨K, hK, bound⟩ := cap
  refine ⟨K, hK, ?_⟩
  filter_upwards [(ScheduledComparedLift.before J.correction J.replay.pair.uncut).eventually bound] with x h
  have pos : 0 < monomialValue J.replay.result.field J.replay.pair.width x := Real.exp_pos _
  change |(Y i).value (J.physicalMap x) / monomialValue J.replay.result.field J.replay.pair.width x ^ p| ≤ K at h
  rw [abs_div, abs_of_pos (pow_pos pos _), div_le_iff₀ (pow_pos pos _)] at h
  exact h.trans_eq (congrArg (fun w : ℝ => K * w^p) (J.product_width x).symm)

private theorem ratio_bound {z f w K : ℝ} {M p : ℕ} (pos : 0 < z) (le : w ≤ 1) (hk : 0 < K)
    (high : 1 ≤ p) (eq : w = z ^ (M+1)) (h : |f| ≤ K * w^p) :
    ‖f / z^M‖ ≤ K * z := by
  have hw : 0 < w := eq.symm ▸ pow_pos pos _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos pos _), div_le_iff₀ (pow_pos pos _)]
  refine h.trans ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hw.le le high).trans_eq (pow_one _)) hk.le).trans_eq ?_)
  rw [eq, pow_succ', mul_assoc]

set_option maxHeartbeats 900000 in
/-- The factor from the earlier leading division has magnitude
at most one. A thickness of order one higher than the requested
field tolerance therefore suffices on the full product.
Source: `05-elimination.tex:636–658,870–898,946–968`. -/
theorem pending_flat (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (high : 1 ≤ p)
    (Q : V'.Past H.endpoint) (s : ℕ → ℕ) (hs : StrictMono s)
    (L : V'.Past (J.correction.result.selectAnchors s hs))
    (small : ∀ᶠ x in H.endpoint.sourceFilter, |Q.centerSum x| ≤ |(Y i).value x|)
    (read : ∀ᶠ x in (J.correction.result.selectAnchors s hs).sourceFilter, L.mark.input x = Q.mark.input (J.physicalMap x))
    {M : ℕ} {ν : FlagExponent L.position.before.m}
    (power : ∀ᶠ x in (J.correction.result.selectAnchors s hs).sourceFilter,
      J.productWidth x = L.position.before.field.monomial ν (L.position.input x) ^ (M+1))
    (bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in J.correction.result.sourceFilter,
      |(Y i).value (J.physicalMap x)| ≤ K * J.productWidth x ^ p) :
    L.Flat ν M := by
  obtain ⟨K, hK, on⟩ := bound
  have move := (selected_moves J.correction.result J.uncut s hs).2
  let z : Space (J.correction.result.n+J.correction.result.k) → ℝ := L.position.before.field.monomial ν ∘ L.position.input
  have limit : Tendsto J.productWidth (J.correction.result.selectAnchors s hs).sourceFilter (𝓝 0) :=
    (J.uncut.monomial_decay formation J.exponent_pos).1.comp move
  have decay : Tendsto z (J.correction.result.selectAnchors s hs).sourceFilter (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [limit.eventually (gt_mem_nhds (pow_pos hε (M+1))), power] with x h eq
    have pos : 0 < z x := Real.exp_pos _
    change dist (z x) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos pos]
    exact lt_of_not_ge fun bad => h.not_ge ((pow_le_pow_left₀ hε.le bad _).trans_eq eq.symm)
  have out := decay.const_mul K
  rw [mul_zero] at out
  refine squeeze_zero_norm' ?_ out
  filter_upwards [limit.eventually (ge_mem_nhds one_pos), power, move.eventually on, read,
    ((J.physical_product uncut).comp move).eventually small] with x le eq cap same low
  refine ratio_bound (Real.exp_pos _) le hK high eq (le_trans ?_ cap)
  unfold centerSum
  rw [same]
  exact low

end Independent.Realized
#print axioms Independent.Realized.product_width
#print axioms Independent.Realized.pending_bound
#print axioms Independent.Realized.pending_flat

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
