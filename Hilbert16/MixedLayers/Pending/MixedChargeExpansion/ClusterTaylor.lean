import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.ClusterEstimatePieces
import Hilbert16.MixedLayers.Pending.NormalizedCircle
/-! # Taylor reconstruction of a reduced collision cluster -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Filter Complex Hilbert16.Blueprint.Elimination

theorem cluster_taylor {r : ℕ} (cost : MixedCostList r) (c₀ ν Hb ρ R M : ℝ)
    (hHb : 0 < Hb) (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 ≤ M)
    (hRad : ∀ H : ℂ, ‖H‖ ≤ Hb →
      1 + ∑ j ∈ mixedCollisionCluster cost c₀ ν, ‖((cost j).2 : ℂ)‖ * ‖H‖ ≤ R)
    (hout : ∀ s H z : ℂ, ‖s‖ ≤ 2 * ρ → ‖H‖ ≤ Hb → ‖z‖ ≤ R →
      (∀ j ∉ mixedCollisionCluster cost c₀ ν,
        z * s + ((mixedMainCost cost c₀ j - ν : ℝ) : ℂ) + ((cost j).2 : ℂ) * (H * s) ≠ 0) ∧
      ‖mixedOutsideCluster cost c₀ ν (z * s) (H * s)‖ ≤ M) :
    ∀ H : ℂ, ‖H‖ < Hb →
      (AnalyticOnNhd ℂ (fun s => mixedReducedCluster cost c₀ ν (s, H)) (Metric.ball 0 (2 * ρ))) ∧
      (∀ s : ℂ, ‖s‖ < 2 * ρ →
        HasSum (fun q => mixedClusterCoefficient cost c₀ ν q H * s ^ q)
          (mixedReducedCluster cost c₀ ν (s, H))) ∧
      ∀ q : ℕ, ‖mixedClusterCoefficient cost c₀ ν q H‖ ≤ R * Real.exp R * M / ρ ^ q := by
  classical
  let J := mixedCollisionCluster cost c₀ ν
  let Rad : ℂ → ℝ := fun H => 1 + ∑ j ∈ J, ‖((cost j).2 : ℂ)‖ * ‖H‖
  have hRad1 : ∀ H, 1 ≤ Rad H := fun H =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hpoleJ : ∀ H z : ℂ, Rad H ≤ ‖z‖ → ∀ j ∈ J,
      1 ≤ ‖z + ((cost j).2 : ℂ) * H‖ := by
    intro H z hz j hj
    have h1 : ‖((cost j).2 : ℂ)‖ * ‖H‖ ≤ ∑ j ∈ J, ‖((cost j).2 : ℂ)‖ * ‖H‖ :=
      Finset.single_le_sum (f := fun j => ‖((cost j).2 : ℂ)‖ * ‖H‖)
        (fun _ _ => by positivity) hj
    have h2 := norm_sub_norm_le z (-(((cost j).2 : ℂ) * H))
    rw [norm_neg, sub_neg_eq_add, norm_mul] at h2
    dsimp [Rad] at hz
    linarith
  let G : (ℂ × ℂ) × ℂ → ℂ := fun w => Complex.exp w.2 *
    mixedOutsideCluster cost c₀ ν (w.2 * w.1.1) (w.1.2 * w.1.1) /
      ∏ j ∈ J, (w.2 + ((cost j).2 : ℂ) * w.1.2)
  have hGan : ∀ s H z : ℂ, ‖s‖ < 2 * ρ → ‖H‖ < Hb → Rad H ≤ ‖z‖ → ‖z‖ ≤ R →
      AnalyticAt ℂ G ((s, H), z) := by
    intro s H z hs hH hz1 hz2
    obtain ⟨hne, -⟩ := hout s H z hs.le hH.le hz2
    have hden : ∏ j ∈ J, (z + ((cost j).2 : ℂ) * H) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h0
      have := hpoleJ H z hz1 j hj
      rw [h0, norm_zero] at this
      linarith
    have a1 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.1) ((s, H), z) := analyticAt_fst.comp analyticAt_fst
    have a2 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.2) ((s, H), z) := analyticAt_snd.comp analyticAt_fst
    have a3 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.2) ((s, H), z) := analyticAt_snd
    refine AnalyticAt.div (AnalyticAt.mul a3.cexp ?_) ?_ hden
    · unfold mixedOutsideCluster
      refine Finset.analyticAt_fun_prod _ fun j hj =>
        AnalyticAt.inv (((a3.mul a1).add analyticAt_const).add (analyticAt_const.mul (a2.mul a1))) ?_
      exact hne j (Finset.mem_sdiff.mp hj).2
    · exact Finset.analyticAt_fun_prod _ fun j _ => a3.add (analyticAt_const.mul a2)
  let F : ℂ × ℂ → ℂ := fun p => normalizedCircleIntegral R (fun z => G (p, z))
  have hFeq : F = fun p => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), G (p, z) := by
    funext p
    exact normalizedCircleIntegral_eq R _
  have hFan : ∀ s ∈ Metric.ball (0 : ℂ) (2 * ρ), ∀ H ∈ Metric.ball (0 : ℂ) Hb,
      AnalyticAt ℂ F (s, H) := by
    intro s hs H hH
    rw [hFeq]
    refine analyticAt_const.mul (analyticOnNhd_circleIntegral_param
      (U := Metric.ball 0 (2 * ρ) ×ˢ Metric.ball 0 Hb) hR.le
      (fun p hp z hz => ?_) (s, H) ⟨hs, hH⟩)
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨hp1, hp2⟩ := hp
    rw [mem_ball_zero_iff] at hp1 hp2
    refine hGan p.1 p.2 z hp1 hp2 ?_ hz.le
    rw [hz]
    exact hRad p.2 hp2.le
  have hred : ∀ s H : ℂ, ‖s‖ < 2 * ρ → ‖H‖ < Hb →
      mixedReducedCluster cost c₀ ν (s, H) = F (s, H) := by
    intro s H hs hH
    have hzG : ∀ z : ℂ, Rad H ≤ ‖z‖ → ‖z‖ ≤ R →
        AnalyticAt ℂ (fun z => G ((s, H), z)) z := fun z h1 h2 =>
      AnalyticAt.comp (g := G) (f := fun z : ℂ => ((s, H), z))
        (hGan s H z hs hH h1 h2) (analyticAt_const.prod analyticAt_id)
    show normalizedCircleIntegral (Rad H) (fun z => G ((s, H), z)) =
      normalizedCircleIntegral R (fun z => G ((s, H), z))
    rw [normalizedCircleIntegral_eq, normalizedCircleIntegral_eq]
    congr 1
    symm
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (by linarith [hRad1 H]) (hRad H hH.le) countable_empty (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨hz1, hz2⟩ := hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz1
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz2
      exact (hzG z hz2 hz1).continuousAt.continuousWithinAt
    · obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
      rw [Metric.mem_ball, dist_zero_right] at hz1
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz2
      exact (hzG z hz2.le hz1.le).differentiableAt
  intro H hH
  have hFslice : AnalyticOnNhd ℂ (fun s => F (s, H)) (Metric.ball 0 (2 * ρ)) := by
    intro s hs
    exact AnalyticAt.comp (g := F) (f := fun t : ℂ => (t, H))
      (hFan s hs H (mem_ball_zero_iff.mpr hH)) (analyticAt_id.prod analyticAt_const)
  have hslice : AnalyticOnNhd ℂ (fun s => mixedReducedCluster cost c₀ ν (s, H))
      (Metric.ball 0 (2 * ρ)) := by
    apply AnalyticOnNhd.congr Metric.isOpen_ball hFslice
    intro s hs
    exact (hred s H (mem_ball_zero_iff.mp hs) hH).symm
  have hcoef : ∀ q : ℕ, mixedClusterCoefficient cost c₀ ν q H =
      iteratedDeriv q (fun s => F (s, H)) 0 / (q.factorial : ℂ) := by
    intro q
    unfold mixedClusterCoefficient
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq q ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 2 * ρ)] with s hs
    exact hred s H (mem_ball_zero_iff.mp hs) hH
  refine ⟨hslice, ?_, fun q => ?_⟩
  · intro s hs
    have ht := Complex.hasSum_taylorSeries_on_ball hslice.differentiableOn (mem_ball_zero_iff.mpr hs)
    convert ht using 1
    ext q
    simp only [mixedClusterCoefficient, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  · rw [hcoef q]
    have hdiff : DiffContOnCl ℂ (fun s => F (s, H)) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ.ne']
      intro s hs
      have hs' : ‖s‖ < 2 * ρ := by rw [mem_closedBall_zero_iff] at hs; linarith
      exact (hFslice s (mem_ball_zero_iff.mpr hs')).differentiableAt.differentiableWithinAt
    have hbound : ∀ s ∈ Metric.sphere (0 : ℂ) ρ, ‖F (s, H)‖ ≤ R * (Real.exp R * M) := by
      intro s hs
      rw [mem_sphere_zero_iff_norm] at hs
      have hGb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G ((s, H), z)‖ ≤ Real.exp R * M := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        obtain ⟨-, hO⟩ := hout s H z (by rw [hs]; linarith) hH.le hz.le
        have hP : 1 ≤ ‖∏ j ∈ J, (z + ((cost j).2 : ℂ) * H)‖ := by
          rw [norm_prod]
          calc (1 : ℝ) = ∏ j ∈ J, (1 : ℝ) := Finset.prod_const_one.symm
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
              (fun j hj => hpoleJ H z (by rw [hz]; exact hRad H hH.le) j hj)
        dsimp only [G]
        rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
        have hE : ‖Complex.exp z‖ ≤ Real.exp R := by
          rw [← hz]
          exact Complex.norm_exp_le_exp_norm z
        calc ‖Complex.exp z‖ * ‖mixedOutsideCluster cost c₀ ν (z * s) (H * s)‖ ≤ Real.exp R * M :=
            mul_le_mul hE hO (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp R * M * ‖∏ j ∈ J, (z + ((cost j).2 : ℂ) * H)‖ :=
            le_mul_of_one_le_right (by positivity) hP
      rw [hFeq, norm_mul]
      have hI := circleIntegral.norm_integral_le_of_norm_le_const hR.le hGb
      have hc : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, mul_one]
      rw [hc]
      calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), G ((s, H), z)‖ ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (Real.exp R * M)) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = R * (Real.exp R * M) := by field_simp
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hρ hdiff hbound
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast q.factorial_pos)]
    calc ‖iteratedDeriv q (fun s => F (s, H)) 0‖ ≤ q.factorial * (R * (Real.exp R * M)) / ρ ^ q := h
      _ = R * Real.exp R * M / ρ ^ q * q.factorial := by ring

end Hilbert16.MixedLayers.MixedChargeExpansion
