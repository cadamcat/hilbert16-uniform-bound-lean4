import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DerivativeLaw
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.ReverseTaylor
/-! # Admissibility of a lifted store

A lifted store re-indexes a center store through the common inputs and
reads its monomials from slots. Its analytic arguments are compared with
those of the center store on the later power balls, to an accuracy that
vanishes with the width. So at the later anchors they converge to the
limits of the center arguments, which lie in the domains of the analytic
operations. With bounded arguments, the lifted store is admissible. The
accuracy needed at the leaves is fixed by the tree of operations of the
center store. Source: `05-elimination.tex:264–300,319–332,425–435`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A coordinate grows with no loss on the cut power balls about anchors
whose coordinate converges. -/
theorem GrowIn.coordinate {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space N)} {order : ℕ} (q : Fin N) {v : ℝ}
    (conv : Tendsto (fun i => a i q) atTop (𝓝 v)) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order 0 (fun _ x => x q) := by
  obtain ⟨c, K, hc, hK, ev⟩ := GrowDIn.of_clm (a := a) (ρ := ρ) (power := power)
    (slice := slice) (order := order) (ContinuousLinearMap.proj q : Space N →L[ℝ] ℝ)
  have near : ∀ᶠ i in atTop, dist (a i q) v < 1 := (Metric.tendsto_nhds.mp conv) 1 one_pos
  refine ⟨min c 1, K + |v| + 2, lt_min hc one_pos, by positivity, ?_⟩
  filter_upwards [ev, near, unit] with i hi hn hu x hx
  have hpow : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  obtain ⟨cd, der⟩ := hi x (mem_region_of_le hpow (min_le_left _ _) hx)
  refine ⟨cd, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    have h1 : dist x (a i) < min c 1 * ρ i ^ power := hx.1
    have h2 : min c 1 * ρ i ^ power ≤ 1 :=
      (mul_le_mul (min_le_right _ _) (pow_le_one₀ hu.1 hu.2) hpow zero_le_one).trans_eq
        (one_mul 1)
    have e1 : |x q - a i q| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_le_pi_dist x (a i) q) (lt_of_lt_of_le h1 h2)
    have e2 : |a i q - v| < 1 := by
      rw [← Real.dist_eq]
      exact hn
    rw [abs_lt] at e1 e2
    have hv1 := le_abs_self v
    have hv2 := neg_abs_le v
    rw [abs_le]
    constructor <;> linarith
  · have e : ‖iteratedFDeriv ℝ j (fun x : Space N => x q) x‖ * ρ i ^ 0 ≤ K := der j pos hj
    have hpos : 0 ≤ |v| + 2 := by positivity
    linarith

namespace PacketFormula

end PacketFormula

end Hilbert16.CleanRoom
