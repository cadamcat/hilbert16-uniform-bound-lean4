import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphJoinReferenceLoss
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
/-! # Changes of the retained scales on a collar

The adjacent backgrounds are exponentially close in the join
cost. The triangular identities pay for every later scale and
logarithm, including the derivative loss of any fixed cutoff.
Source: `03-separation.tex:270–294,315–411`,
`04-calculus.tex:34–77,141–158,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

private theorem payJoinLoss {c D K d V x y u : ℝ} (pos : 0 < K) (rate : 0 < c)
    (coef : 0 ≤ d) (cost : 0 ≤ V) (early : 0 ≤ u) (one : 1 ≤ x) (le : y ≤ x)
    (large : ((|Real.log K| + d + D) / c) * x ≤ Real.exp (-u) * V) :
    Real.exp (d * y) * (K * Real.exp (-c * V)) ≤ Real.exp (-(D * x)) := by
  have loss := large.trans (mul_le_of_le_one_left cost (Real.exp_le_one_iff.mpr (neg_nonpos.mpr early)))
  rw [div_mul_eq_mul_div, div_le_iff₀ rate] at loss
  have bound := (le_abs_self (Real.log K)).trans
    (le_mul_of_one_le_right (abs_nonneg _) one)
  calc
    _ = Real.exp (d * y + (Real.log K + -c * V)) := by rw [Real.exp_add, Real.exp_add, Real.exp_log pos]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left le coef])

set_option maxHeartbeats 1600000 in
theorem scaleJump (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (D : ℝ) (nonneg : 0 ≤ D) :
    ∃ H, CommonFar A H ∧ ∀ i s (j : Fin m) (hj : j.val + 1 < m) (r : Fin m), j < r →
      ∀ z ∈ ((A.test i).geometry.room s j).collar, H.Ready (A.test i).path z.re →
        let G := (A.test i).geometry
        let e := Real.exp (-(D * (A.test i).path.referenceLog j z.re))
        ‖(G.determination s j).logarithm r z - (G.determination s ⟨j.val + 1, hj⟩).logarithm r z‖ ≤ e ∧
        ‖(G.determination s j).scale r z - (G.determination s ⟨j.val + 1, hj⟩).scale r z‖ ≤ e := by
  obtain ⟨d, d0, factor⟩ := exists_band_difference_multiplier F
  have c := B.joinPrecision_positive
  obtain ⟨H, common, absorb⟩ := exists_graphJoin_referenceLoss A
    (show 0 ≤ (|Real.log B.constant| + d + D) / B.joinPrecision by positivity)
  obtain ⟨L, cl, time⟩ := bandClockThreshold A 0
  have base : CommonFar A B.threshold := by
    intro e he
    obtain ⟨x, hx, eq⟩ := B.threshold_expressions e he
    rw [eq]
    exact rates x hx
  refine ⟨⟨B.threshold.comparisons ++ H.comparisons ++ L.comparisons⟩, (base.append common).append cl, ?_⟩
  intro i s j hj r later z collar ready G e
  obtain ⟨r₀, rl⟩ := (RateThreshold.ready_append _ L).mp ready
  obtain ⟨rb, rh⟩ := (RateThreshold.ready_append B.threshold H).mp r₀
  let T := A.test i
  let next : Fin m := ⟨j.val + 1, hj⟩
  have clock := time i z.re (G.commonStart_lt_of_mem_room collar.1) rl
  have room := (collar_inward_next G hj collar).1
  let charge := B.constant * Real.exp (-B.joinPrecision * T.path.joinCost j z.re)
  have diff (l) (_ : r ≤ l) :
      ‖(G.determination s j).background z l - (G.determination s next).background z l‖ ≤ charge := by
    have result := B.background_join i s j hj l z collar rb
    rw [(E i).background_identity _ _ _ _ collar.1, (E i).background_identity _ _ _ _ room] at result
    exact result
  have nextLe : next ≤ r := Fin.le_def.mpr (Nat.succ_le_of_lt later)
  obtain ⟨log, scale⟩ := factor T.path G s s j next next r r z charge collar.1 room
    (Fin.le_def.mpr (Nat.le_succ _)) le_rfl (by change j.val + 1 ≤ _; omega) le_rfl
    clock.ordered clock.accurate.le (mul_nonneg B.constant_positive.le (Real.exp_pos _).le) diff
  have V0 : 0 ≤ T.path.joinCost j z.re := by
    unfold FreePath.joinCost FreePath.scale
    exact (div_pos (Real.exp_pos _) (G.rates_positive s j z.re collar.1.1)).le
  have paid : Real.exp (d * T.path.referenceLog next z.re) * charge ≤ e :=
    payJoinLoss B.constant_positive c d0.le V0 clock.nonnegative
      (G.reference_positive s j j z.re collar.1.1).le (clock.ordered (Fin.le_def.mpr (Nat.le_succ _)))
      (absorb i s j z collar.1 rh)
  exact ⟨log.trans paid, (scale nextLe).trans paid⟩

#print axioms scaleJump

end Hilbert16.CleanRoom.Route
