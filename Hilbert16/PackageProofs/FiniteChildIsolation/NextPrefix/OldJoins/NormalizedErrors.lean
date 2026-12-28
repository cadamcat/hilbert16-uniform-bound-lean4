import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.CostGrowth
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.ExponentialProduct
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities4
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.RateDifferences
/-!
# The normalized error on all preceding collars

The later real phases are a vanishing fraction of every earlier join cost.
Their differences retain exponential join precision, so the same finite
normalization preserves each preceding seam estimate.
Source: 03-separation.tex:289–294,1104–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m}

theorem old_normalized_join_eventually (G : SelectedCoupledPrefix V p ell) (a : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ u in atTop,
      ∀ sign (j : Fin m) (hj : j < p) z,
        z ∈ (G.test.geometry.room sign j).collar → z.re = u →
        ‖((G.coupled.packet () sign).piece j hj.le).jet [] z *
            Complex.exp ((a : ℂ) * (G.test.geometry.determination sign j).scale p z) -
          ((G.coupled.packet () sign).piece ⟨j.val + 1, by omega⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z *
            Complex.exp ((a : ℂ) * (G.test.geometry.determination sign ⟨j.val + 1, by omega⟩).scale p z)‖ ≤
          K * Real.exp (-c * G.test.path.joinCost j z.re) := by
  classical
  let C₀ := G.coupled.bounds.constant
  let M : ℝ := ∑ l : Fin m, |ell l|
  let L : ℝ := 3 * C₀ + 2 * M
  let β := min G.coupled.sourcePrecision G.coupled.bounds.joinPrecision
  have hC : 0 < C₀ := G.coupled.bounds.constant_positive
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hL : 0 < L := by dsimp [L]; positivity
  have hβ : 0 < β := lt_min G.coupled.sourcePrecision_positive G.coupled.bounds.joinPrecision_positive
  let δ := min 1 (β / (4 * (L + 2 * |a| + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hβ (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsmall : (L + 2 * |a|) * δ ≤ β / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (L + 2 * |a| + 1))).mp
      (min_le_right 1 (β / (4 * (L + 2 * |a| + 1))))
    nlinarith
  let dent : ℝ := ∑ l : Fin m, |G.test.path.enteringExceptional l|
  have hdent : 0 ≤ dent := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hdentle (l : Fin m) : G.test.path.enteringExceptional l ≤ dent := by
    dsimp only [dent]
    exact (le_abs_self _).trans (Finset.single_le_sum
      (fun i _ => abs_nonneg (G.test.path.enteringExceptional i)) (Finset.mem_univ l))
  obtain ⟨rateFar, hrateBase, hrate⟩ := exists_later_scale_join_errors G.coupled G.control
  have herr : ∀ᶠ u in atTop, G.test.geometry.error.value u ≤ δ :=
    (G.test.geometry.error.tends_zero.eventually (gt_mem_nhds hδ)).mono fun _ h => h.le
  have hfar := eventually_ready_coupledFarThreshold rateFar ()
  have hlarge := eventually_joinCost_ge G ((C₀ + dent) / δ)
  refine ⟨G.coupled.commonBound + |a| * C₀, β / 4,
    add_pos_of_pos_of_nonneg G.coupled.commonBound_positive (mul_nonneg (abs_nonneg _) hC.le),
    div_pos hβ (by norm_num), ?_⟩
  filter_upwards [herr, hfar, hlarge, eventually_ge_atTop (G.test.workingAnchor - G.request.backstep)]
    with u he hr hc hanchorU sign j hj z hz hzu
  have hjm : j.val + 1 < m := by omega
  let next : Fin m := ⟨j.val + 1, hjm⟩
  let J := G.test.path.joinCost j z.re
  have hrateReady : rateFar.threshold.Ready G.test.path z.re := by simpa only [hzu] using hr
  have hparent := hrateBase () z.re hrateReady
  have hpacket := G.control.far.packet_ready () z.re hparent
  have hez : G.test.geometry.error.value z.re ≤ δ := by simpa only [hzu] using he
  have hcost : (C₀ + dent) / δ ≤ J := by simpa [J, hzu] using hc j
  have hbound : C₀ + dent ≤ δ * J := by
    have h := (div_le_iff₀ hδ).mp hcost
    simpa [mul_comm] using h
  have hCδ : C₀ ≤ δ * J := by linarith
  have hdδ : G.test.path.enteringExceptional next ≤ δ * J := by linarith [hdentle next]
  have hJ : 0 ≤ J := by
    exact (div_pos (Real.exp_pos _) (G.test.geometry.rates_positive sign j z.re hz.1.1)).le
  have hβjoin : β ≤ G.coupled.bounds.joinPrecision := min_le_right _ _
  have hdiff (r : Fin m) (hjr : j < r) :
      ‖(G.test.geometry.determination sign j).scale r z -
        (G.test.geometry.determination sign next).scale r z‖ ≤ C₀ * Real.exp (-β / 2 * J) := by
    have h := hrate () sign j hjm r z hjr hz hrateReady
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    change -(G.coupled.bounds.joinPrecision / 2) * J ≤ -β / 2 * J
    nlinarith [mul_le_mul_of_nonneg_right hβjoin hJ]
  have hdiffsmall (r : Fin m) (hjr : j < r) :
      ‖(G.test.geometry.determination sign j).scale r z -
        (G.test.geometry.determination sign next).scale r z‖ ≤ δ * J := by
    refine (hdiff r hjr).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ.le hJ])) hC.le).trans ?_)
    simpa using hCδ
  have hreal (r : Fin m) (hjr : j < r) :
      |((G.test.geometry.determination sign j).scale r z).re| ≤ δ * J := by
    exact (G.test.geometry.later_join_cost sign j r z hjr hz).trans
      (mul_le_mul_of_nonneg_right hez hJ)
  have hnextreal (r : Fin m) (hjr : j < r) :
      |((G.test.geometry.determination sign next).scale r z).re| ≤ 2 * δ * J := by
    exact (abs_re_le_add_norm_sub _ _).trans (by linarith [hreal r hjr, hdiffsmall r hjr])
  have hjnext : j < next := Nat.lt_succ_self _
  have hnextnorm := parent_next_piece_norm_bound G hj sign hz hparent (by rw [hzu]; exact hanchorU)
  have hY : ‖((G.coupled.packet () sign).piece next
      (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤ Real.exp (L * δ * J) := by
    refine hnextnorm.trans (Real.exp_le_exp.mpr ?_)
    have hown := (le_abs_self (((G.test.geometry.determination sign next).scale next z).re)).trans
      (hnextreal next hjnext)
    have h₁ := mul_le_mul_of_nonneg_left hown (add_nonneg hC.le hM)
    have h₂ := mul_le_mul_of_nonneg_left hdδ hC.le
    change (C₀ + M) * _ + C₀ * _ ≤ L * δ * J
    dsimp only [L]
    nlinarith
  have hXY := (G.coupled.packet () sign).join_error j hj z hz
    ⟨by rw [hzu]; exact hanchorU, hpacket⟩
  have hprec := (min_le_left G.coupled.sourcePrecision G.coupled.bounds.joinPrecision).trans
    (G.coupled.join_precision () sign)
  have hXY' : ‖((G.coupled.packet () sign).piece j hj.le).jet [] z -
      ((G.coupled.packet () sign).piece next
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      G.coupled.commonBound * Real.exp (-β * J) := by
    refine hXY.trans (mul_le_mul (G.coupled.join_constant () sign) ?_ (Real.exp_pos _).le
      G.coupled.commonBound_positive.le)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hprec hJ])
  simpa only [neg_div] using normalized_error_bound G.coupled.commonBound_positive.le hC.le hβ hδ.le hJ
    hsmall hL.le hXY' hY (hreal p hj) (hnextreal p hj) (hdiff p hj)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
