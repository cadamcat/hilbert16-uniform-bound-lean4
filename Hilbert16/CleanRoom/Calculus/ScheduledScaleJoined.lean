import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledScaleDefect
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJump
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGlue
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeJoined
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeProximity
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeSeams
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The retained scales across the joins

The same interpolation controls the current scale and every later
scale on the selected wedge. On each closed inner piece the value
is within half a unit of the original determination. The bound
for the defect is uniform on the full coupled domain.
Source: `03-separation.tex:270–294,315–411,435–481`,
`04-calculus.tex:34–77,141–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {p : Fin m} {H : RateThreshold m} {z : ℂ}

def scalePieces (T : PacketTest F n b R) (r : Fin m) (s : Bool) (j : Fin m) : ℂ → ℂ :=
  (T.geometry.determination s j).scale r

def joinedScale (σ : StateSeams T H p) (r : Fin m) (z : ℂ) : ℂ :=
  σ.glue (wedgeSign z) (scalePieces T r (wedgeSign z)) z

theorem joinedScale_local (σ : StateSeams T H p) (E : PacketEvaluation C T)
    (r : Fin m) (past : T.geometry.commonStart < z.re) :
    joinedScale σ r =ᶠ[𝓝 z] σ.glue (wedgeSign z) (scalePieces T r (wedgeSign z)) := by
  apply wedgePair_local (fun s => σ.glue s (scalePieces T r s))
  intro axis
  refine (realRootPiece σ _ true C.firstBand_zero past axis).trans
    (Filter.EventuallyEq.trans ?_ (realRootPiece σ _ false C.firstBand_zero past axis).symm)
  have room (s : Bool) : z ∈ (T.geometry.room s C.firstBand).domain := by
    have eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [axis])
    simpa only [eq] using T.geometry.root_ray C.firstBand C.firstBand_zero s z.re
      (by rwa [T.geometry.common_start])
  filter_upwards [(bandRoom_domain_isOpen _).mem_nhds (room true),
    (bandRoom_domain_isOpen _).mem_nhds (room false)] with v h h'
  exact congrArg Complex.exp (first_logarithms E.flagAtoms.toPacketFlagEvaluation C.firstBand_zero h h' r)

set_option maxHeartbeats 3200000 in
theorem joinedScale_regular (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (angular : O.family.InAngularRooms) (empty : [] ∈ R.derivatives) (p : Fin m) :
    ∃ (N : RateThreshold m) (σ : ∀ i, StateSeams (O.family.test i) N p) (H : RateThreshold m) (K : ℝ),
      CommonFar A H ∧ 0 ≤ K ∧
      ∀ i r, p ≤ r → ∀ z, z ∈ coupledDomain (O.family.test i).geometry (wedgeSign z) p →
        H.Ready (A.test i).path z.re →
        let T := O.family.test i
        let f := joinedScale (σ i) r
        ContDiffAt ℝ 1 f z ∧ ‖pathDefect f z‖ ≤ K * Real.exp (-z.re) ∧ |z.im| ≤ 1 ∧
          ∀ j, j ≤ p → z ∈ (T.geometry.room (wedgeSign z) j).domain →
            (j < p → signedHeight (wedgeSign z) z ≤ (T.geometry.room (wedgeSign z) j).good z.re) →
            ‖f z - (T.geometry.determination (wedgeSign z) j).scale r z‖ ≤ 1 / 2 := by
  have numerical : CommonFar O.family O.family.threshold := by
    intro e he
    obtain ⟨x, hx, ex⟩ := O.family_threshold_expressions e he
    rw [ex]
    exact rates x hx
  obtain ⟨N, D, σ, D0, cn, cutoff⟩ := wedgeSeams O rates angular empty p
  obtain ⟨G, cg, jump⟩ := scaleJump O.bounds numerical (D + 1) (by positivity)
  obtain ⟨H, K, ch, pos, pure⟩ := scaleDefectEstimate O.bounds numerical empty
  obtain ⟨L, cl, time⟩ := bandClockThreshold O.family 0
  let gate : RateThreshold m := ⟨N.comparisons ++ H.comparisons ++ G.comparisons ++ L.comparisons⟩
  have names : CommonFar A gate := by
    intro e he
    simp only [gate, List.mem_append] at he
    rcases he with ((h|h)|h)|h
    · exact cn e h
    · exact ch e h
    · exact cg e h
    · exact cl e h
  refine ⟨N, σ, gate, 2 * K + 2, names, by positivity, ?_⟩
  intro i r later z inside ready T f
  obtain ⟨h, rl⟩ := (RateThreshold.ready_append _ L).mp ready
  obtain ⟨h, rg⟩ := (RateThreshold.ready_append _ G).mp h
  obtain ⟨rn, rh⟩ := (RateThreshold.ready_append N H).mp h
  let s := wedgeSign z
  have past := T.geometry.commonStart_lt_of_mem_coupledDomain inside
  have clock := time i z.re past ((O.ready_iff i _ _).mpr rl)
  have gap (j : Fin m) (hj : j < p) (collar : z ∈ (T.geometry.room s j).collar) :=
    (jump i s j (by omega) r (hj.trans_le later) z collar ((O.ready_iff i _ _).mpr rg)).2
  have price := gluedDefect (σ i) (scalePieces T r s) inside pos.le (by
    intro j hj hit
    let B := T.geometry.determination s j
    have near := B.domain_open.mem_nhds (T.geometry.domain_inside s j hit.1)
    have smooth := ((B.logarithm_smooth r).contDiffAt near).cexp
    exact ⟨smooth.of_le (by simp), pure i s j r (hj.trans later) z hit ((O.ready_iff i _ _).mpr rh)⟩)
    (by
      intro j hj collar
      have top : j ≤ T.path.smallestNode := by have := T.path.smallest_last; omega
      have upper := clock.ordered top
      change T.path.referenceLog T.path.smallestNode z.re ≤ _ at upper
      rw [T.path.smallest_log _ (T.geometry.path_start.trans_lt past)] at upper
      apply cutoffCost (show z.re ≤ T.path.referenceLog j z.re by linarith [Real.add_one_le_exp z.re])
        _ (cutoff i s j hj z collar rn)
      rw [norm_sub_rev]
      exact gap j hj collar)
  have same := joinedScale_local (σ i) (O.evaluation i) r past
  have strip : |z.im| ≤ 1 := by
    obtain ⟨j, _, hit, _⟩ := inside
    exact clock.strip hit
  refine ⟨price.1.congr_of_eventuallyEq same, (congrArg norm (pathDefect_congr same)).le.trans price.2, strip, ?_⟩
  intro j hj hit top
  apply glueProximity (σ i) (scalePieces T r s) hj hit top (by norm_num)
  intro l eq collar
  have low := gap l (by omega) collar
  rw [show (⟨l.val + 1, by omega⟩ : Fin m) = j from Fin.ext eq] at low
  refine low.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have large := T.geometry.reference_positive s l l z.re collar.1.1
  norm_num
  nlinarith [Real.add_one_le_exp ((D + 1) * T.path.referenceLog l z.re)]

#print axioms joinedScale_local
#print axioms joinedScale_regular

end Hilbert16.CleanRoom.Route
