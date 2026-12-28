import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.ClusterEstimatePieces
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.Pending.NormalizedCircle
import Hilbert16.MixedLayers.Pending.SeparatedEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
/-!
# The cluster estimate

The reduced cluster function of a charge `ν` is a circle integral whose radius encloses the
cluster poles `-B_j H`. On a fixed bidisk in `(s, H)` the circle may be replaced by one of fixed
radius `R₁` (the integrand is holomorphic on the annulus between), which makes the function
jointly analytic; its Taylor coefficients in `s` are then analytic in `H`, and Cauchy estimates
with the sorted bound of the outside pole factors give `K₁ K^{r+1}/r! ρ^{-q}`.

Source: `08-mixed.tex:440–452`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The cluster estimate: for each charge and detuning bound the Taylor coefficients in `1/L` of the reduced cluster
functions are holomorphic in the detuning and bounded by `K₁ K^{r+1}/r! ρ^{-q}` (`K_ν(t, δ) = ∏_{j ∉ J} (t + ν_j - ν +
B_j δ)^{-1}` on a fixed bidisk: the finitely many low distinct values are separated, every high value pays a fixed multiple
of its sorted index; Cauchy estimates in `s` on the circle of the reduced cluster function). Source:
`08-mixed.tex:440–452`. -/
theorem mixed_contour_cluster (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∀ ν : ℝ, 0 ≤ ν → ∀ Hb : ℝ, 0 < Hb → ∃ ρ K₁ : ℝ, 0 < ρ ∧ 0 ≤ K₁ ∧
        ∀ T : OrderedMixedTree S, ν ∈ mixedMainCharges T.cost c₀ → ∀ q : ℕ,
          AnalyticOnNhd ℂ (mixedClusterCoefficient T.cost c₀ ν q) (Metric.ball 0 Hb) ∧
          ∀ H ∈ Metric.ball (0 : ℂ) Hb, ‖mixedClusterCoefficient T.cost c₀ ν q H‖ ≤
            K₁ * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) / ρ ^ q := by
  by_cases ha : 0 < D.fastLower
  swap
  · refine ⟨1, le_rfl, fun S hS => ?_⟩
    exact absurd (hS ▸ S.fastLower_positive : 0 < D.fastLower) ha
  obtain ⟨K, hK, hprod⟩ := exists_pairLower_prod_bound D.fastLower ha 4 (by norm_num)
  refine ⟨K, hK, fun S hS c₀ hc₀ hrates hfast ν hν Hb hHb => ?_⟩
  have haS : S.fastLower = D.fastLower := by rw [← hS]; rfl
  obtain ⟨K₀, hK₀, hslope⟩ := exists_mixedSlopeCost_bound hc₀ hrates
  have hPfin := mixedCost_finite hc₀ hrates (2 * ν + 1)
  set P := {p : ℚ × ℚ | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ 2 * ν + 1} with hP
  obtain ⟨g₁, hg₁, hgap₁⟩ := exists_pos_le_of_finite
    ((hPfin.image fun p : ℚ × ℚ => |((p.1 : ℝ) + c₀ * (p.2 : ℝ)) - ν|).inter_of_left (Ioi 0)) (fun x hx => hx.2)
  have gap1 : ∀ (T : OrderedMixedTree S) (j : Fin (T.eventCount + 1)), mixedMainCost T.cost c₀ j ≤ 2 * ν + 1 →
      mixedMainCost T.cost c₀ j ≠ ν → g₁ ≤ |mixedMainCost T.cost c₀ j - ν| := by
    intro T j h hne
    refine hgap₁ _ ⟨⟨T.cost j, ⟨T, j, rfl, h⟩, rfl⟩, ?_⟩
    show 0 < |mixedMainCost T.cost c₀ j - ν|
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  set cJ : ℕ := ⌊2 * ν / D.fastLower⌋₊ + 1 with hcJ
  set R₁ : ℝ := 1 + cJ * (K₀ * ν) * Hb with hR₁
  have hcJ1 : (1 : ℝ) ≤ cJ := by rw [hcJ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊2 * ν / D.fastLower⌋₊]
  have hR₁1 : 1 + K₀ * ν * Hb ≤ R₁ := by
    have : K₀ * ν * Hb ≤ cJ * (K₀ * ν) * Hb := by
      have h0 : 0 ≤ K₀ * ν * Hb := by positivity
      nlinarith
    linarith
  have hR₁pos : 0 < R₁ := by
    have : 0 ≤ K₀ * ν * Hb := by positivity
    linarith
  set ρ : ℝ := min (1 / (8 * (R₁ + K₀ * Hb))) (g₁ / (4 * (R₁ + K₀ * (2 * ν + 1) * Hb))) with hρ
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρa : ρ ≤ 1 / (8 * (R₁ + K₀ * Hb)) := min_le_left _ _
  have hρb : ρ ≤ g₁ / (4 * (R₁ + K₀ * (2 * ν + 1) * Hb)) := min_le_right _ _
  obtain ⟨K₂, hK₂, hK₂b⟩ := hprod (2 * ν + 1) (max 1 (2 / g₁)) (by linarith)
  refine ⟨ρ, R₁ * Real.exp R₁ * K₂, hρpos, by positivity, ?_⟩
  intro T hνT q
  set r := T.eventCount with hr
  set J := mixedCollisionCluster T.cost c₀ ν with hJ
  have hmemJ : ∀ j, j ∈ J ↔ mixedMainCost T.cost c₀ j = ν := by
    intro j; simp [hJ, mixedCollisionCluster]
  have hν0 : ∀ j, 0 ≤ mixedMainCost T.cost c₀ j := fun j =>
    mixedMainCharge_nonneg hrates hc₀.le T (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hpair : ∀ j j' : Fin (r + 1), D.fastLower * |(j : ℝ) - (j' : ℝ)| ≤
      mixedMainCost T.cost c₀ j + mixedMainCost T.cost c₀ j' := by
    intro j j'
    have := mixedMainCost_pair_lower hrates hfast hc₀.le T j j'
    rwa [haS] at this
  have hJcard : J.card ≤ cJ := mixedCollisionCluster_card_le ha T hpair
  have hB : ∀ j, ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * mixedMainCost T.cost c₀ j := by
    intro j; rw [Complex.norm_ratCast]; exact hslope T j
  have hBJ : ∀ j ∈ J, ‖((T.cost j).2 : ℂ)‖ ≤ K₀ * ν := fun j hj => by
    have := hB j; rwa [(hmemJ j).mp hj] at this
  set Rad : ℂ → ℝ := fun H => 1 + ∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ with hRad
  have hRad1 : ∀ H, 1 ≤ Rad H := fun H =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => by positivity)
  have hRadR₁ : ∀ H : ℂ, ‖H‖ ≤ Hb → Rad H ≤ R₁ := by
    intro H hH
    have h1 : ∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤ ∑ j ∈ J, K₀ * ν * Hb :=
      Finset.sum_le_sum fun j hj => mul_le_mul (hBJ j hj) hH (norm_nonneg _) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (J.card : ℝ) * (K₀ * ν * Hb) ≤ cJ * (K₀ * ν * Hb) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (by positivity)
    simp only [hRad, hR₁]; nlinarith
  have hpoleJ : ∀ H z : ℂ, Rad H ≤ ‖z‖ → ∀ j ∈ J, 1 ≤ ‖z + ((T.cost j).2 : ℂ) * H‖ := by
    intro H z hz j hj
    have h1 : ‖((T.cost j).2 : ℂ)‖ * ‖H‖ ≤ ∑ j ∈ J, ‖((T.cost j).2 : ℂ)‖ * ‖H‖ :=
      Finset.single_le_sum (f := fun j => ‖((T.cost j).2 : ℂ)‖ * ‖H‖) (fun j _ => by positivity) hj
    have h2 := norm_sub_norm_le z (-(((T.cost j).2 : ℂ) * H))
    rw [norm_neg, sub_neg_eq_add, norm_mul] at h2
    simp only [hRad] at hz
    linarith
  set M : ℝ := K₂ * (K ^ (r + 1) / (r.factorial : ℝ)) with hM
  -- the outside factors on the bidisk
  have hout : ∀ s H z : ℂ, ‖s‖ ≤ 2 * ρ → ‖H‖ ≤ Hb → ‖z‖ ≤ R₁ →
      (∀ j ∉ J, z * s + ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + ((T.cost j).2 : ℂ) * (H * s) ≠ 0) ∧
      ‖mixedOutsideCluster T.cost c₀ ν (z * s) (H * s)‖ ≤ M := by
    intro s H z hs hH hz
    have hy : ∀ j ∉ J, ‖z * s + ((T.cost j).2 : ℂ) * (H * s)‖ ≤
        2 * ρ * R₁ + 2 * ρ * K₀ * Hb * mixedMainCost T.cost c₀ j := by
      intro j _
      calc ‖z * s + ((T.cost j).2 : ℂ) * (H * s)‖ ≤ ‖z‖ * ‖s‖ + ‖((T.cost j).2 : ℂ)‖ * (‖H‖ * ‖s‖) := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
        _ ≤ R₁ * (2 * ρ) + (K₀ * mixedMainCost T.cost c₀ j) * (Hb * (2 * ρ)) := by
            have := hν0 j
            gcongr
            exact hB j
        _ = _ := by ring
    have hab1 : 2 * ρ * R₁ + 2 * ρ * K₀ * Hb * (2 * ν + 1) ≤ g₁ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hρb; nlinarith
    have hab2 : 2 * ρ * R₁ + 2 * ρ * K₀ * Hb ≤ 1 / 4 := by
      rw [le_div_iff₀ (by positivity)] at hρa; nlinarith
    obtain ⟨hne, hle⟩ := mixed_outer_prod_le T hν hg₁ (by positivity) (by positivity) hab1 hab2 (gap1 T)
      (fun f h0 h1 h2 => hK₂b r (fun j => mixedMainCost T.cost c₀ j) f hν0 hpair h0 h1 h2)
      (fun j => z * s + ((T.cost j).2 : ℂ) * (H * s)) hy
    have hfac : ∀ j, z * s + ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + ((T.cost j).2 : ℂ) * (H * s) =
        ((mixedMainCost T.cost c₀ j - ν : ℝ) : ℂ) + (z * s + ((T.cost j).2 : ℂ) * (H * s)) := fun j => by ring
    refine ⟨fun j hj => by rw [hfac]; exact hne j hj, ?_⟩
    unfold mixedOutsideCluster
    rw [norm_prod]
    simp only [hfac]
    exact hle
  -- the integrand and its analyticity
  set G : (ℂ × ℂ) × ℂ → ℂ := fun w => Complex.exp w.2 *
    mixedOutsideCluster T.cost c₀ ν (w.2 * w.1.1) (w.1.2 * w.1.1) /
      ∏ j ∈ J, (w.2 + ((T.cost j).2 : ℂ) * w.1.2) with hG
  have hGan : ∀ s H z : ℂ, ‖s‖ < 2 * ρ → ‖H‖ < Hb → Rad H ≤ ‖z‖ → ‖z‖ ≤ R₁ → AnalyticAt ℂ G ((s, H), z) := by
    intro s H z hs hH hz1 hz2
    obtain ⟨hne, -⟩ := hout s H z hs.le hH.le hz2
    have hden : ∏ j ∈ J, (z + ((T.cost j).2 : ℂ) * H) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h0
      have := hpoleJ H z hz1 j hj
      rw [h0, norm_zero] at this; linarith
    have a1 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.1) ((s, H), z) := analyticAt_fst.comp analyticAt_fst
    have a2 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.1.2) ((s, H), z) := analyticAt_snd.comp analyticAt_fst
    have a3 : AnalyticAt ℂ (fun w : (ℂ × ℂ) × ℂ => w.2) ((s, H), z) := analyticAt_snd
    refine AnalyticAt.div (AnalyticAt.mul a3.cexp ?_) ?_ hden
    · unfold mixedOutsideCluster
      refine Finset.analyticAt_fun_prod _ fun j hj =>
        AnalyticAt.inv (((a3.mul a1).add analyticAt_const).add (analyticAt_const.mul (a2.mul a1))) ?_
      exact hne j (Finset.mem_sdiff.mp hj).2
    · exact Finset.analyticAt_fun_prod _ fun j _ => a3.add (analyticAt_const.mul a2)
  set F : ℂ × ℂ → ℂ := fun p => normalizedCircleIntegral R₁ (fun z => G (p, z)) with hF
  have hFeq : F = fun p => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R₁), G (p, z) := by
    funext p; exact normalizedCircleIntegral_eq R₁ _
  have hFan : ∀ s ∈ Metric.ball (0 : ℂ) (2 * ρ), ∀ H ∈ Metric.ball (0 : ℂ) Hb, AnalyticAt ℂ F (s, H) := by
    intro s hs H hH
    rw [hFeq]
    refine analyticAt_const.mul (analyticOnNhd_circleIntegral_param (U := Metric.ball 0 (2 * ρ) ×ˢ Metric.ball 0 Hb)
      hR₁pos.le (fun p hp z hz => ?_) (s, H) ⟨hs, hH⟩)
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨hp1, hp2⟩ := hp
    rw [mem_ball_zero_iff] at hp1 hp2
    refine hGan p.1 p.2 z hp1 hp2 ?_ hz.le
    rw [hz]; exact hRadR₁ p.2 hp2.le
  -- the reduced cluster function agrees with the fixed-radius integral
  have hred : ∀ s H : ℂ, ‖s‖ < 2 * ρ → ‖H‖ < Hb → mixedReducedCluster T.cost c₀ ν (s, H) = F (s, H) := by
    intro s H hs hH
    have hzG : ∀ z : ℂ, Rad H ≤ ‖z‖ → ‖z‖ ≤ R₁ → AnalyticAt ℂ (fun z => G ((s, H), z)) z := fun z h1 h2 =>
      AnalyticAt.comp (g := G) (f := fun z : ℂ => ((s, H), z)) (hGan s H z hs hH h1 h2)
        (analyticAt_const.prod analyticAt_id)
    show normalizedCircleIntegral (Rad H) (fun z => G ((s, H), z)) = normalizedCircleIntegral R₁ (fun z => G ((s, H), z))
    rw [normalizedCircleIntegral_eq, normalizedCircleIntegral_eq]
    congr 1
    symm
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith [hRad1 H])
      (hRadR₁ H hH.le) countable_empty (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨hz1, hz2⟩ := hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz1
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz2
      exact (hzG z hz2 hz1).continuousAt.continuousWithinAt
    · obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
      rw [Metric.mem_ball, dist_zero_right] at hz1
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz2
      exact (hzG z hz2.le hz1.le).differentiableAt
  have hcoef : ∀ H ∈ Metric.ball (0 : ℂ) Hb, mixedClusterCoefficient T.cost c₀ ν q H =
      iteratedDeriv q (fun s => F (s, H)) 0 / (q.factorial : ℂ) := by
    intro H hH
    rw [mem_ball_zero_iff] at hH
    unfold mixedClusterCoefficient
    congr 1
    refine Filter.EventuallyEq.iteratedDeriv_eq q ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 2 * ρ)] with s hs
    rw [mem_ball_zero_iff] at hs
    exact hred s H hs hH
  refine ⟨?_, fun H hH => ?_⟩
  · refine AnalyticOnNhd.congr Metric.isOpen_ball ?_ (fun H hH => (hcoef H hH).symm)
    intro H hH
    exact (analyticOnNhd_iteratedDeriv_param (by positivity) hFan q H hH).div analyticAt_const
      (by exact_mod_cast q.factorial_ne_zero)
  · rw [hcoef H hH]
    rw [mem_ball_zero_iff] at hH
    have hdiff : DiffContOnCl ℂ (fun s => F (s, H)) (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρpos.ne']
      intro s hs
      have hs' : ‖s‖ < 2 * ρ := by rw [mem_closedBall_zero_iff] at hs; linarith
      exact (AnalyticAt.comp (g := F) (f := fun t : ℂ => (t, H))
        (hFan s (mem_ball_zero_iff.mpr hs') H (mem_ball_zero_iff.mpr hH))
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
    have hbound : ∀ s ∈ Metric.sphere (0 : ℂ) ρ, ‖F (s, H)‖ ≤ R₁ * (Real.exp R₁ * M) := by
      intro s hs
      rw [mem_sphere_zero_iff_norm] at hs
      have hGb : ∀ z ∈ Metric.sphere (0 : ℂ) R₁, ‖G ((s, H), z)‖ ≤ Real.exp R₁ * M := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        obtain ⟨-, hO⟩ := hout s H z (by rw [hs]; linarith) hH.le hz.le
        have hP : 1 ≤ ‖∏ j ∈ J, (z + ((T.cost j).2 : ℂ) * H)‖ := by
          rw [norm_prod]
          calc (1 : ℝ) = ∏ j ∈ J, (1 : ℝ) := Finset.prod_const_one.symm
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
                (fun j hj => hpoleJ H z (by rw [hz]; exact hRadR₁ H hH.le) j hj)
        simp only [hG]
        rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
        have hE : ‖Complex.exp z‖ ≤ Real.exp R₁ := by
          rw [← hz]; exact Complex.norm_exp_le_exp_norm z
        calc ‖Complex.exp z‖ * ‖mixedOutsideCluster T.cost c₀ ν (z * s) (H * s)‖ ≤ Real.exp R₁ * M :=
              mul_le_mul hE hO (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp R₁ * M * ‖∏ j ∈ J, (z + ((T.cost j).2 : ℂ) * H)‖ :=
              le_mul_of_one_le_right (by positivity) hP
      rw [hFeq]
      simp only
      rw [norm_mul]
      have hI := circleIntegral.norm_integral_le_of_norm_le_const hR₁pos.le hGb
      have hc : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, mul_one]
      rw [hc]
      calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R₁), G ((s, H), z)‖ ≤
            (2 * Real.pi)⁻¹ * (2 * Real.pi * R₁ * (Real.exp R₁ * M)) :=
            mul_le_mul_of_nonneg_left hI (by positivity)
        _ = R₁ * (Real.exp R₁ * M) := by field_simp
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hρpos hdiff hbound
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast q.factorial_pos)]
    calc ‖iteratedDeriv q (fun s => F (s, H)) 0‖ ≤ q.factorial * (R₁ * (Real.exp R₁ * M)) / ρ ^ q := h
      _ = R₁ * Real.exp R₁ * K₂ * (K ^ (r + 1) / (r.factorial : ℝ)) / ρ ^ q * q.factorial := by
        rw [hM]; ring

end Hilbert16.MixedLayers
