import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayUnique
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSlope
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Physical displacement controlled by the transverse value -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverse

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

private theorem vector_control {N : ℕ} (L : Space N →L[ℝ] ℝ) (v : Space N) (j : Fin N)
    {K d B w : ℝ} (pos : 0 < d) (lower : d ≤ |L (Pi.single j 1)|) (bound : ‖L‖ ≤ K)
    (hk : 0 < K) (hw : 0 < w) (value : |L v| ≤ B*w)
    (other : ∀ i, i ≠ j → |v i| ≤ w) :
    ‖v‖ ≤ max 1 ((B+K)/d) * w := by
  let e : Space N := Pi.single j 1
  have rest : ‖v - v j • e‖ ≤ w := by
    refine (pi_norm_le_iff_of_nonneg hw.le).mpr fun i => ?_
    by_cases h : i = j
    · subst i
      simpa [e] using hw.le
    simpa [e, Pi.single_eq_of_ne h, Real.norm_eq_abs] using other i h
  have cost := (L.le_of_opNorm_le bound _).trans (mul_le_mul_of_nonneg_left rest hk.le)
  rw [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs] at cost
  have axis : |v j| * d ≤ (B+K)*w := by
    refine (mul_le_mul_of_nonneg_left lower (abs_nonneg _)).trans ?_
    rw [← abs_mul, add_mul]
    have gap := abs_sub_le (v j * L e) (L v) 0
    rw [sub_zero, sub_zero, abs_sub_comm (v j * L e), add_comm] at gap
    exact gap.trans (add_le_add value cost)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hw.le)).mpr
    fun i => ?_
  rw [Real.norm_eq_abs]
  by_cases h : i = j
  · subst i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    exact axis
  exact (other i h).trans (le_mul_of_one_le_left hw.le (le_max_left _ _))

/-- A common ordinary box suffices for the transverse estimate.
All off-axis errors of at least one width order may be absorbed,
including those in the varying free records.
Source: `05-elimination.tex:319–337,345–378,765–781`. -/
theorem control {i : Fin (D.d+1)} (regular : ScheduledTransverse D i) (uncut : D.NoCut)
    (B : ℝ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a, ∀ y ∈ D.sourceBall r a,
      ∀ w : ℝ, 0 < w → |(D.slots i).value x - (D.slots i).value y| ≤ B*w →
      (∀ j : Fin D.n, j.val+1 < D.n → |x (Fin.castAdd D.k j) - y (Fin.castAdd D.k j)| ≤ w) →
      (∀ j : Fin D.k, x (Fin.natAdd D.n j) = y (Fin.natAdd D.n j)) →
      dist x y ≤ M*w := by
  obtain ⟨axis, c, last, nz, limit⟩ := regular.partial_limit uncut
  let read : PacketFormula.ScheduledPreparedState.Reading D.slots D.anchors (D.slots i).value :=
    ⟨PacketFormula.ScheduledPreparedState.initial D.chain.rawReady, i, fun _ _ => rfl⟩
  obtain ⟨K, hK, bound⟩ := uncut.operand_jets read (D.chain.solverReady.2.1 i) 1
  have pos := abs_pos.mpr nz
  have lower := limit.abs.eventually (le_mem_nhds (half_lt_self pos))
  obtain ⟨r, hr, room⟩ := D.source_eventually.mp (bound.and lower)
  refine ⟨r, max 1 ((B+K)/(|c|/2)), hr, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [room] with a on x hx y hy w hw val ordinary free
  let V := D.sourceBall r a
  let f := (D.slots i).value
  have der : ∀ z ∈ V, HasFDerivWithinAt f (fderiv ℝ f z) V z := fun z hz =>
    (on _ hz).1.1.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  obtain ⟨z, middle, equality⟩ := domain_mvt der convex hy hx
  have h := on z (convex.segment_subset hy hx middle)
  have pay := h.1.2 1 le_rfl
  rw [norm_iteratedFDeriv_one] at pay
  rw [dist_eq_norm]
  refine vector_control (fderiv ℝ f z) _ (Fin.castAdd D.k axis) (half_pos pos) h.2 pay hK hw ?_ ?_
  · rw [← equality]
    exact val
  · intro j ne
    rw [Pi.sub_apply]
    induction j using Fin.addCases with
    | left b =>
      have diff : b ≠ axis := fun eq => ne (congrArg (Fin.castAdd D.k) eq)
      have := Fin.val_ne_of_ne diff
      exact ordinary _ (by omega)
    | right b => rw [free, sub_self, abs_zero]; exact hw.le

#print axioms control

end Hilbert16.CleanRoom.Route.ScheduledTransverse
