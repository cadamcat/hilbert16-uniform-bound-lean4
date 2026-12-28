import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphJoinReferenceLoss
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledScaleJump
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Separation.GoodPhase
/-! # The exceptional constant compared with the join cost

On a fixed backward allowance the exceptional constant is at most
a common multiple of the reference logarithm. A numerical threshold
absorbs this logarithm in any positive fraction of the join cost.
Source: `02-flags.tex:793–805`, `03-separation.tex:1092–1105,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PacketCalculus.SourceAlgebra

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {δ : ℝ} {j q : Fin m}

set_option maxHeartbeats 1300000 in
theorem fringeCost (A : ControlledPacketTests F b R ι) (next : j.val + 1 = q.val)
    (pos : 0 < δ) :
    ∃ H, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u →
      let P := (A.test i).path
      Real.exp (-P.referenceLog j u) ≤ 1 / P.rate j u ∧
        P.enteringExceptional q ≤ δ * P.joinCost j u ∧ u ≤ δ * P.joinCost j u := by
  let L := A.commonBound + |A.startFloor| + 1
  have large := A.commonBound_positive
  have big : 1 ≤ L := by unfold L; linarith [abs_nonneg A.startFloor]
  have low : 0 < L := zero_lt_one.trans_le big
  obtain ⟨H, common, amount⟩ := exists_graphJoin_referenceLoss A
    (D := max 1 (L / δ)) (zero_le_one.trans (le_max_left _ _))
  obtain ⟨J, named, time⟩ := bandClockThreshold A 0
  refine ⟨⟨H.comparisons ++ J.comparisons⟩, common.append named, ?_⟩
  intro i u past ready P
  obtain ⟨rh, rj⟩ := (RateThreshold.ready_append H J).mp ready
  let G := (A.test i).geometry
  let z := atHeight true u ((G.room true j).good u)
  have started : (G.room true j).start < u := by rw [G.common_start]; exact past
  have hit : z ∈ (G.room true j).domain := good_height_mem_band _ started
  have clock := time i u past rj
  have eq : z.re = u := atHeight_re _ _ _
  have paid := amount i true j z hit (by rwa [eq])
  rw [eq] at paid
  let f := P.referenceLog j u
  let V := P.joinCost j u
  have r := G.rates_positive true j u started
  have one : 1 ≤ f := (G.reference_positive true j j u started).le
  have v0 : 0 ≤ V := div_nonneg (Real.exp_pos _).le r.le
  have charge : max 1 (L / δ) * f ≤ V := paid.trans
    (mul_le_of_le_one_left v0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr clock.nonnegative)))
  have cost : L * f ≤ δ * V := by
    have le := (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans one)).trans charge
    rw [div_mul_eq_mul_div, div_le_iff₀ pos, mul_comm V] at le
    exact le
  have high : 1 ≤ V := (one_le_mul_of_one_le_of_one_le (le_max_left _ _) one).trans charge
  have speed : P.rate j u ≤ Real.exp f := by
    have le := (le_div_iff₀ r).mp high
    rw [one_mul] at le
    exact le
  have late : u ≤ f := by
    have last : j ≤ P.smallestNode := by have := P.smallest_last; omega
    have le : P.referenceLog P.smallestNode u ≤ f := clock.ordered last
    rw [P.smallest_log u (G.path_start.trans_lt past)] at le
    linarith [Real.add_one_le_exp u]
  refine ⟨?_, ?_, late.trans ((le_mul_of_one_le_left (zero_le_one.trans one) big).trans cost)⟩
  · rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) r).mpr speed
  have later : 0 < q.val := by omega
  have lower : (G.room true q).start < u := by rw [G.common_start]; exact past
  have bound := enteringExceptional_le_log_speed_anchor G true q later u lower (A.geometry_bound i)
  rw [show (⟨q.val - 1, by omega⟩ : Fin m) = j from Fin.ext (by simp only; omega),
    Real.log_mul large.ne' r.ne'] at bound
  have log : Real.log (P.rate j u) ≤ f := (Real.log_le_iff_le_exp r).mpr speed
  have first : P.anchor - A.startFloor ≤ (G.room true q).start := A.start_floor _ _ _ later
  have base : A.commonBound + |A.startFloor| ≤ (A.commonBound + |A.startFloor|) * f :=
    le_mul_of_one_le_right (by positivity) one
  refine bound.trans ((max_le ?_ ?_).trans cost)
  · unfold L
    linarith [abs_nonneg A.startFloor]
  unfold L
  linarith [Real.log_le_sub_one_of_pos large, le_abs_self A.startFloor]

#print axioms fringeCost

end Hilbert16.CleanRoom.Route
