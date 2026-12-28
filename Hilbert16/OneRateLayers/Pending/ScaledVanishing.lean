import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.JetSliceAnalytic
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Vanishing in the left and right charge directions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def sliceJointDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F : ℂ × W → ℂ) : ℕ → (ℂ × W → ℂ)
  | 0 => F
  | k + 1 => fun z => fderiv ℂ (sliceJointDeriv F k) z (1, 0)

private theorem sliceJointDeriv_analytic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (sliceJointDeriv F k) O := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem sliceJointDeriv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (k : ℕ) (l : ℂ) (w : W), (l, w) ∈ O →
      iteratedDeriv k (fun ζ => F (ζ, w)) l = sliceJointDeriv F k (l, w) := by
  intro k
  induction k with
  | zero => intro l w hlw; rfl
  | succ k ih =>
      intro l w hlw
      rw [iteratedDeriv_succ]
      let V : Set ℂ := {ζ | (ζ, w) ∈ O}
      have hV : IsOpen V := by
        change IsOpen ((fun ζ : ℂ => (ζ, w)) ⁻¹' O)
        exact hO.preimage (continuous_id.prodMk continuous_const)
      have hlV : l ∈ V := hlw
      have heq : (iteratedDeriv k (fun ζ => F (ζ, w))) =ᶠ[nhds l]
          (fun ζ => sliceJointDeriv F k (ζ, w)) := by
        filter_upwards [hV.mem_nhds hlV] with ζ hζ
        exact ih ζ w hζ
      rw [heq.deriv_eq]
      have hJointDiff : DifferentiableAt ℂ (sliceJointDeriv F k) (l, w) :=
        (sliceJointDeriv_analytic hO hF k (l, w) hlw).differentiableAt
      have hmap : HasDerivAt (fun ζ : ℂ => (ζ, w)) ((1 : ℂ), (0 : W)) l :=
        HasDerivAt.prodMk (hasDerivAt_id l) (hasDerivAt_const l w)
      exact (HasFDerivAt.comp_hasDerivAt l hJointDiff.hasFDerivAt hmap).deriv

private theorem slice_iteratedDeriv_analytic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (k : ℕ) :
    AnalyticOnNhd ℂ (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) {w | (0, w) ∈ O} := by
  let A : Set W := {w | (0, w) ∈ O}
  have hA : IsOpen A := by
    change IsOpen ((fun w : W => ((0 : ℂ), w)) ⁻¹' O)
    exact hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (sliceJointDeriv F k) O :=
    sliceJointDeriv_analytic hO hF k
  have hpair : AnalyticOnNhd ℂ (fun w : W => ((0 : ℂ), w)) A := by
    intro w hw
    exact analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => sliceJointDeriv F k (0, w)) A :=
    hJoint.comp hpair (by intro w hw; exact hw)
  have hEq : A.EqOn (fun w => sliceJointDeriv F k (0, w))
      (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) := by
    intro w hw
    exact (sliceJointDeriv_eq hO hF k 0 w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private def weightedScale {n : ℕ} (w : Fin n → ℕ) (l : ℂ) (E : ComplexSpace n) : ComplexSpace n :=
  fun j => E j * l ^ (w j)

private theorem weightedScale_norm_le {n : ℕ} (w : Fin n → ℕ) {l : ℂ} (hl : ‖l‖ ≤ 1)
    (E : ComplexSpace n) : ‖weightedScale w l E‖ ≤ ‖E‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg E)).2
  intro j
  dsimp [weightedScale]
  rw [norm_mul, norm_pow]
  have hpow : ‖l‖ ^ w j ≤ 1 := pow_le_one₀ (norm_nonneg l) hl
  calc
    ‖E j‖ * ‖l‖ ^ w j ≤ ‖E j‖ * 1 := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = ‖E j‖ := mul_one _
    _ ≤ ‖E‖ := norm_le_pi_norm E j

private theorem weightedScale_analytic {n : ℕ} (w : Fin n → ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace n => weightedScale w p.1 p.2) univ := by
  apply AnalyticOnNhd.pi
  intro j p _
  let fstCLM := ContinuousLinearMap.fst ℂ ℂ (ComplexSpace n)
  let sndCLM := ContinuousLinearMap.snd ℂ ℂ (ComplexSpace n)
  let projCLM := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
  have h1 : AnalyticAt ℂ (fun p : ℂ × ComplexSpace n => p.2 j) p :=
    (projCLM.comp sndCLM).analyticAt p
  have h2 : AnalyticAt ℂ (fun p : ℂ × ComplexSpace n => p.1 ^ w j) p :=
    (fstCLM.analyticAt p).pow (w j)
  exact h1.mul h2

private theorem weightedScale_slice_analytic {n : ℕ} (w : Fin n → ℕ) {ρ : ℝ}
    {φ : ComplexSpace n → ℂ} (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun E => iteratedDeriv k (fun l => φ (weightedScale w l E)) 0)
      (Metric.ball 0 ρ) := by
  let O : Set (ℂ × ComplexSpace n) := Metric.ball 0 1 ×ˢ Metric.ball 0 ρ
  have hO : IsOpen O := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hF : AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace n => φ (weightedScale w p.1 p.2)) O := by
    intro p hp
    have hscale : weightedScale w p.1 p.2 ∈ Metric.ball (0 : ComplexSpace n) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hp1 : ‖p.1‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hp.1
      have hp2 : ‖p.2‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hp.2
      calc
        ‖weightedScale w p.1 p.2‖ ≤ ‖p.2‖ := weightedScale_norm_le w hp1.le p.2
        _ < ρ := hp2
    have hφAt : AnalyticAt ℂ φ (weightedScale w p.1 p.2) := hφ _ hscale
    have hscaleAt : AnalyticAt ℂ (fun p : ℂ × ComplexSpace n => weightedScale w p.1 p.2) p :=
      weightedScale_analytic w p trivial
    exact AnalyticAt.comp (f := fun p : ℂ × ComplexSpace n => weightedScale w p.1 p.2)
      (g := φ) (x := p) hφAt hscaleAt
  have hslice := slice_iteratedDeriv_analytic hO hF k
  have hAeq : {w_1 : ComplexSpace n | ((0 : ℂ), w_1) ∈ O} = Metric.ball 0 ρ := by
    ext E
    simp [O, Metric.mem_ball]
  rw [hAeq] at hslice
  exact hslice

private theorem eqOn_zero_of_ball_zero {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ))
    {r : ℝ} (hr : 0 < r) (hzero : ∀ E ∈ Metric.ball (0 : ComplexSpace n) r, f E = 0) :
    ∀ E ∈ Metric.ball (0 : ComplexSpace n) ρ, f E = 0 := by
  have hU : IsPreconnected (Metric.ball (0 : ComplexSpace n) ρ) :=
    (convex_ball (0 : ComplexSpace n) ρ).isPreconnected
  have h0 : (0 : ComplexSpace n) ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_self]
    exact hρ
  have hfz0 : f =ᶠ[nhds 0] 0 := by
    have hball : Metric.ball (0 : ComplexSpace n) r ∈ nhds 0 :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_self]; exact hr)
    filter_upwards [hball] with E hE
    exact hzero E hE
  intro E hE
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0 hfz0 hE

private theorem prod_weightedScale_pow {n : ℕ} (w : Fin n → ℕ) (z : ℂ)
    (E : ComplexSpace n) (α : Fin n → ℕ) :
    (∏ j, (weightedScale w z E j) ^ α j) = (∏ j, E j ^ α j) * z ^ (∑ j, w j * α j) := by
  dsimp [weightedScale]
  have h1 : (fun j => (E j * z ^ w j) ^ α j) = (fun j => E j ^ α j * (z ^ w j) ^ α j) := by
    funext j; rw [mul_pow]
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  have h2 : (fun j => (z ^ w j) ^ α j) = (fun j => z ^ (w j * α j)) := by
    funext j; rw [← pow_mul]
  rw [h2, ← Finset.prod_pow_eq_pow_sum]

private theorem prod_smul_two_pow {n : ℕ} (E : ComplexSpace n) (α : Fin n → ℕ) :
    (∏ j, ((2 : ℂ) • E) j ^ α j) = (2 : ℂ) ^ (∑ j, α j) * ∏ j, E j ^ α j := by
  have h1 : (fun j => ((2 : ℂ) • E) j ^ α j) = (fun j => (2 : ℂ) ^ α j * E j ^ α j) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h1, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]

private theorem summable_norm_bounded {ι : Type*} {f : ι → ℂ} (hf : Summable f) :
    ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C := by
  classical
  rcases hf with ⟨s, hs⟩
  have hs' : Filter.Tendsto (fun t : Finset ι => ∑ b ∈ t, f b) Filter.atTop (nhds s) := hs
  have hball : Metric.ball s 1 ∈ nhds s := Metric.ball_mem_nhds s zero_lt_one
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp (hs'.eventually hball)
  let C : ℝ := 2 + ∑ j ∈ t0, ‖f j‖
  refine ⟨C, fun i => ?_⟩
  by_cases hi : i ∈ t0
  · have hle : ‖f i‖ ≤ ∑ j ∈ t0, ‖f j‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) hi
    linarith
  · have hsub : f i = (∑ j ∈ t0 ∪ {i}, f j) - (∑ j ∈ t0, f j) := by
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr hi), Finset.sum_singleton,
        add_sub_cancel_left]
    have h1 : dist (∑ j ∈ t0 ∪ {i}, f j) s < 1 := ht0 (t0 ∪ {i}) Finset.subset_union_left
    have h2 : dist (∑ j ∈ t0, f j) s < 1 := ht0 t0 (subset_refl _)
    rw [dist_eq_norm] at h1 h2
    have hfi : ‖f i‖ < 2 := by
      calc
        ‖f i‖ = ‖(∑ j ∈ t0 ∪ {i}, f j) - s - ((∑ j ∈ t0, f j) - s)‖ := by
          congr 1; rw [hsub]; abel
        _ ≤ ‖(∑ j ∈ t0 ∪ {i}, f j) - s‖ + ‖(∑ j ∈ t0, f j) - s‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add h1 h2
        _ = 2 := by norm_num
    have hpos : 0 ≤ ∑ j ∈ t0, ‖f j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith

private theorem summable_fastDegree_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ν : Fin k → ℕ => r ^ (∑ i, ν i)) := by
  induction k with
  | zero =>
      apply summable_of_hasFiniteSupport
      have hsub : Function.support (fun ν : Fin 0 → ℕ => r ^ (∑ i, ν i)) ⊆
          {fun _ => (0 : ℕ)} := by
        intro ν _
        exact funext fun i => Fin.elim0 i
      exact (Set.finite_singleton _).subset hsub
  | succ k ih =>
      have hgeom : Summable (fun n : ℕ => r ^ n) :=
        summable_geometric_of_lt_one hr0 hr1
      have hnorm1 : Summable (fun n : ℕ => ‖r ^ n‖) := by
        have heq : (fun n : ℕ => ‖r ^ n‖) = (fun n : ℕ => r ^ n) := by
          funext n
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact hgeom
      have hnorm2 : Summable (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖) := by
        have heq : (fun u : Fin k → ℕ => ‖r ^ (∑ i, u i)‖)
            = (fun u : Fin k → ℕ => r ^ (∑ i, u i)) := by
          funext u
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)]
        rw [heq]
        exact ih
      have hF : Summable (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) :=
        summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
          (g := fun u : Fin k → ℕ => r ^ (∑ i, u i)) hnorm1 hnorm2
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ℕ)
      have heq : (fun ν : Fin (k + 1) → ℕ => r ^ (∑ i, ν i))
          = (fun p : ℕ × (Fin k → ℕ) => r ^ p.1 * r ^ (∑ i, p.2 i)) ∘ e.symm := by
        funext ν
        simp only [Function.comp_apply]
        have h1 : e.symm ν = (ν (Fin.last k), fun i => ν (Fin.castSucc i)) := rfl
        rw [h1]
        show r ^ (∑ i, ν i) = r ^ (ν (Fin.last k)) * r ^ (∑ i, (fun i => ν (Fin.castSucc i)) i)
        rw [← pow_add, Fin.sum_univ_castSucc]
        ring
      rw [heq]
      obtain ⟨A, hA⟩ := hF
      exact ((Equiv.hasSum_iff e.symm).mpr hA).summable

private theorem iteratedDeriv_eq_zero_of_norm_le_pow {f : ℂ → ℂ} {K : ℕ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖f z‖ ≤ M * ‖z‖ ^ (K + 1))
    {i : ℕ} (hi : i ≤ K) :
    iteratedDeriv i f 0 = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖iteratedDeriv i f 0‖ := norm_pos_iff.mpr hne
  let C : ℝ := (i.factorial : ℝ) * max M 0
  have hC_nonneg : 0 ≤ C := by positivity
  let R : ℝ := min (1 / 4) (‖iteratedDeriv i f 0‖ / (C + 1) / 2)
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  have hR_lt_half : R < 1 / 2 := by
    calc
      R ≤ 1 / 4 := min_le_left _ _
      _ < 1 / 2 := by norm_num
  have hR_le_one : R ≤ 1 := by linarith
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M * R ^ (K + 1) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_sphere, dist_zero_right] at hz
      linarith
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hb := hbound z hz_ball
    simpa [hz] using hb
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 R) := by
    have hcl : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hdiff_on : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
      intro z hz
      exact (hf z (hcl hz)).differentiableAt.differentiableWithinAt
    exact (hdiff_on.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR_pos hdiff hsphere
  have hpow_le : R ^ (K + 1) ≤ R ^ (i + 1) := by
    have hdecomp : K + 1 = (i + 1) + (K - i) := by omega
    rw [hdecomp, pow_add]
    have htail : R ^ (K - i) ≤ 1 := pow_le_one₀ hR_pos.le hR_le_one
    calc
      R ^ (i + 1) * R ^ (K - i) ≤ R ^ (i + 1) * 1 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = R ^ (i + 1) := mul_one _
  have hRpow_ne : R ^ i ≠ 0 := pow_ne_zero i (ne_of_gt hR_pos)
  have hpow_div : R ^ (i + 1) / R ^ i = R := by
    rw [pow_succ, mul_div_cancel_left₀ _ hRpow_ne]
  have hcalc : (i.factorial : ℝ) * (M * R ^ (K + 1)) / R ^ i ≤ C * R := by
    calc
      (i.factorial : ℝ) * (M * R ^ (K + 1)) / R ^ i ≤
          (i.factorial : ℝ) * ((max M 0) * R ^ (i + 1)) / R ^ i := by
        gcongr
        exact le_max_left M 0
      _ = C * (R ^ (i + 1) / R ^ i) := by
        dsimp [C]
        ring
      _ = C * R := by rw [hpow_div]
  have hle : ‖iteratedDeriv i f 0‖ ≤ C * R := hcauchy.trans hcalc
  have hcontra : C * R < ‖iteratedDeriv i f 0‖ := by
    have hR_le_quot : R ≤ ‖iteratedDeriv i f 0‖ / (C + 1) / 2 := min_le_right _ _
    have hC_lt : C < C + 1 := by linarith
    calc
      C * R ≤ C * (‖iteratedDeriv i f 0‖ / (C + 1) / 2) :=
        mul_le_mul_of_nonneg_left hR_le_quot hC_nonneg
      _ < (C + 1) * (‖iteratedDeriv i f 0‖ / (C + 1) / 2) :=
        mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = ‖iteratedDeriv i f 0‖ / 2 := by
        have hC1 : C + 1 ≠ 0 := by linarith
        field_simp
      _ < ‖iteratedDeriv i f 0‖ := by linarith
  linarith






set_option maxHeartbeats 800000 in
private theorem weightedScale_iteratedDeriv_eq_zero {n : ℕ} (w : Fin n → ℕ) {ρ : ℝ}
    {φ : ComplexSpace n → ℂ} (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ))
    {K : ℕ} (hvan : ∀ μ : Fin n → ℕ, (∑ j, w j * μ j) ≤ K → multiTaylorCoefficient φ μ = 0)
    {E : ComplexSpace n} (hE : ‖E‖ < ρ) {i : ℕ} (hi : i ≤ K) :
    iteratedDeriv i (fun l : ℂ => φ (weightedScale w l E)) 0 = 0 := by
  have hρ : 0 < ρ := by
    have hE_nonneg : 0 ≤ ‖E‖ := norm_nonneg E
    linarith
  have hF_an : AnalyticOnNhd ℂ (fun E' => iteratedDeriv i (fun l => φ (weightedScale w l E')) 0)
      (Metric.ball 0 ρ) :=
    weightedScale_slice_analytic w hφ i
  let R : ℝ := ρ / 2
  have hR_eq : R = ρ / 2 := rfl
  have hR : 0 < R := half_pos hρ
  have hcl_sub : Metric.closedBall (0 : ComplexSpace n) R ⊆ Metric.ball 0 ρ := by
    intro X hX
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    rw [Metric.mem_ball, dist_zero_right]
    rw [hR_eq] at hX
    linarith
  have hcompact : IsCompact (Metric.closedBall (0 : ComplexSpace n) R) :=
    isCompact_closedBall (0 : ComplexSpace n) R
  have hcont : ContinuousOn φ (Metric.closedBall 0 R) := (hφ.mono hcl_sub).continuousOn
  obtain ⟨x_max, _, h_max⟩ :=
    hcompact.exists_isMaxOn ⟨0, Metric.mem_closedBall_self hR.le⟩ hcont.norm
  let M0 : ℝ := ‖φ x_max‖
  have hM0 : ∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖φ X‖ ≤ M0 := fun X hX => h_max hX
  obtain ⟨c, hc_pos, hc_taylor⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor n
  let r : ℝ := min (min (c * R / 4) (R / 2)) (1 / 4)
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hzero_ball : ∀ E0 ∈ Metric.ball (0 : ComplexSpace n) r,
      iteratedDeriv i (fun l => φ (weightedScale w l E0)) 0 = 0 := by
    intro E0 hE0
    have hE0_norm : ‖E0‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hE0
    have hr_le_cR : r ≤ c * R / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_R2 : r ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2E_norm : ‖(2 : ℂ) • E0‖ < c * R := by
      rw [norm_smul, Complex.norm_two]
      calc
        2 * ‖E0‖ < 2 * r := by linarith
        _ ≤ 2 * (c * R / 4) := mul_le_mul_of_nonneg_left hr_le_cR (by norm_num)
        _ < c * R := by linarith [mul_pos hc_pos hR]
    have hsum2 := hc_taylor φ (Metric.ball 0 ρ) R M0 hR hφ hcl_sub hM0 ((2 : ℂ) • E0) h2E_norm
    have hsumm2 : Summable (fun α : Fin n → ℕ => multiTaylorCoefficient φ α * ∏ j, ((2 : ℂ) • E0) j ^ α j) :=
      hsum2.summable
    have hsum2_rewrite : (fun α : Fin n → ℕ => multiTaylorCoefficient φ α * ∏ j, ((2 : ℂ) • E0) j ^ α j) =
        (fun α => (2 : ℂ) ^ (∑ j, α j) * (multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j)) := by
      funext α
      rw [prod_smul_two_pow E0 α]
      ring
    have hsumm2' : Summable (fun α : Fin n → ℕ =>
        (2 : ℂ) ^ (∑ j, α j) * (multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j)) := by
      rwa [← hsum2_rewrite]
    obtain ⟨C, hC⟩ := summable_norm_bounded hsumm2'
    have hgeom := summable_fastDegree_geometric n (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℝ := max C 0 * ∑' α : Fin n → ℕ, (1 / 2 : ℝ) ^ (∑ j, α j)
    have h_an_g : AnalyticOnNhd ℂ (fun l => φ (weightedScale w l E0)) (Metric.ball 0 1) := by
      have hsub : Metric.ball (0 : ℂ) 1 ⊆ {l : ℂ | ‖weightedScale w l E0‖ < ρ} := by
        intro l hl
        rw [Metric.mem_ball, dist_zero_right] at hl
        have hws := weightedScale_norm_le w hl.le E0
        calc
          ‖weightedScale w l E0‖ ≤ ‖E0‖ := hws
          _ < r := hE0_norm
          _ ≤ R / 2 := hr_le_R2
          _ < ρ := by linarith
      have hmaps : Set.MapsTo (fun l : ℂ => weightedScale w l E0) (Metric.ball 0 1) (Metric.ball 0 ρ) := by
        intro l hl
        rw [Metric.mem_ball, dist_zero_right]
        exact hsub hl
      have han_ws : AnalyticOnNhd ℂ (fun l => weightedScale w l E0) (Metric.ball 0 1) :=
        AnalyticOnNhd.pi (fun j => analyticOnNhd_const.mul (analyticOnNhd_id.pow (w j)))
      exact hφ.comp han_ws hmaps
    have hbound : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
        ‖φ (weightedScale w z E0)‖ ≤ M * ‖z‖ ^ (K + 1) := by
      intro z hz
      have hz_norm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_le_one : ‖z‖ ≤ 1 := by linarith
      have hws_norm : ‖weightedScale w z E0‖ < c * R := by
        calc
          ‖weightedScale w z E0‖ ≤ ‖E0‖ := weightedScale_norm_le w hz_le_one E0
          _ < r := hE0_norm
          _ ≤ c * R / 4 := hr_le_cR
          _ < c * R := by linarith [mul_pos hc_pos hR]
      have hsum_z := hc_taylor φ (Metric.ball 0 ρ) R M0 hR hφ hcl_sub hM0 (weightedScale w z E0) hws_norm
      let term (α : Fin n → ℕ) : ℂ := (multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j) * z ^ (∑ j, w j * α j)
      have hterm_eq : (fun α : Fin n → ℕ => multiTaylorCoefficient φ α * ∏ j, (weightedScale w z E0 j) ^ α j) = term := by
        funext α
        dsimp [term]
        rw [prod_weightedScale_pow w z E0 α, mul_assoc]
      change HasSum (fun α => multiTaylorCoefficient φ α * ∏ j, (weightedScale w z E0 j) ^ α j)
        (φ (weightedScale w z E0)) at hsum_z
      rw [hterm_eq] at hsum_z
      let bound_term (α : Fin n → ℕ) : ℝ := ‖z‖ ^ (K + 1) * (max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j))
      have hterm_le : ∀ α : Fin n → ℕ, ‖term α‖ ≤ bound_term α := by
        intro α
        dsimp [term, bound_term]
        by_cases hle : (∑ j, w j * α j) ≤ K
        · have hvan_α : multiTaylorCoefficient φ α = 0 := hvan α hle
          simp only [hvan_α, zero_mul, norm_zero]
          positivity
        · have hK_le : K + 1 ≤ ∑ j, w j * α j := by omega
          have hdecomp : ∑ j, w j * α j = (K + 1) + ((∑ j, w j * α j) - (K + 1)) := by omega
          rw [norm_mul, norm_pow, hdecomp, pow_add]
          have htail : ‖z‖ ^ ((∑ j, w j * α j) - (K + 1)) ≤ 1 :=
            pow_le_one₀ (norm_nonneg z) hz_le_one
          have hC_α : ‖multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j‖ ≤ max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j) := by
            have hC_orig := hC α
            rw [norm_mul, norm_pow, Complex.norm_two] at hC_orig
            have hpow2_pos : 0 < (2 : ℝ) ^ (∑ j, α j) := by positivity
            have hle_div : ‖multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j‖ ≤ C / (2 : ℝ) ^ (∑ j, α j) := by
              rw [le_div_iff₀ hpow2_pos]
              linarith [hC_orig]
            have hdiv_eq : C / (2 : ℝ) ^ (∑ j, α j) = C * (1 / 2 : ℝ) ^ (∑ j, α j) := by
              rw [one_div_pow, div_eq_mul_inv, one_div]
            rw [hdiv_eq] at hle_div
            calc
              ‖multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j‖ ≤ C * (1 / 2 : ℝ) ^ (∑ j, α j) := hle_div
              _ ≤ max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j) := by
                gcongr; exact le_max_left C 0
          calc
            ‖multiTaylorCoefficient φ α * ∏ j, E0 j ^ α j‖ * (‖z‖ ^ (K + 1) * ‖z‖ ^ ((∑ j, w j * α j) - (K + 1))) ≤
                (max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j)) * (‖z‖ ^ (K + 1) * 1) := by
              gcongr
            _ = ‖z‖ ^ (K + 1) * (max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j)) := by ring
      have hbound_summable : Summable bound_term := by
        change Summable (fun α : Fin n → ℕ => ‖z‖ ^ (K + 1) * (max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j)))
        exact (hgeom.mul_left (max C 0)).mul_left (‖z‖ ^ (K + 1))
      have hsumm_norm : Summable (fun α => ‖term α‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hbound_summable
      have hnorm_tsum_le : ‖∑' α, term α‖ ≤ ∑' α, ‖term α‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
      calc
        ‖φ (weightedScale w z E0)‖ = ‖∑' α, term α‖ := by
          rw [hsum_z.tsum_eq]
        _ ≤ ∑' α, ‖term α‖ := hnorm_tsum_le
        _ ≤ ∑' α, bound_term α := by
          apply Summable.tsum_le_tsum _ hsumm_norm hbound_summable
          intro α
          exact hterm_le α
        _ = ‖z‖ ^ (K + 1) * (max C 0 * ∑' α : Fin n → ℕ, (1 / 2 : ℝ) ^ (∑ j, α j)) := by
          change (∑' α : Fin n → ℕ, ‖z‖ ^ (K + 1) * (max C 0 * (1 / 2 : ℝ) ^ (∑ j, α j))) = _
          rw [tsum_mul_left, tsum_mul_left]
        _ = M * ‖z‖ ^ (K + 1) := by
          dsimp [M]
          ring
    exact iteratedDeriv_eq_zero_of_norm_le_pow h_an_g hbound hi
  have hE_mem : E ∈ Metric.ball (0 : ComplexSpace n) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hE
  exact eqOn_zero_of_ball_zero hρ hF_an hr hzero_ball E hE_mem

/- Proof sketch. Small `E` first: `Hilbert16.MixedLayers.exists_polydisc_taylor` gives `φ Z = Σ_μ multiTaylorCoefficient φ μ * ∏ Z ^ μ` (absolutely) for `‖Z‖ < c ρ'`; for `‖E‖ < c ρ' ` and `‖λ‖ ≤ 1` put `Z = scale λ E` (left coordinates times `λ ^ a`, `‖Z‖ ≤ ‖E‖`), so `f λ = Σ_μ c_μ λ ^ A(μ) E ^ μ` with `A = layerLeftCharge S μ` (for the right version `B = layerRightCharge`), and `c_μ = 0` for `A ≤ K`; hence `‖f λ‖ ≤ ‖λ‖ ^ (K + 1) * Σ ‖c_μ E ^ μ‖` for `‖λ‖ ≤ 1`, and Cauchy's estimate on circles of radius `ε → 0` gives `iteratedDeriv i f 0 = 0` for `i ≤ K`. All `E`: `E ↦ iteratedDeriv i (fun λ => φ (scale λ E)) 0` is analytic on `ball 0 ρ` (jet of the analytic `(λ, E) ↦ φ (scale λ E)`, defined for `‖λ‖ < 1`) and vanishes near `0`; the ball is preconnected (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`). -/
/-- If the Taylor coefficients of a holomorphic function vanish for all fast indices of left charge at most `K` and for all of right charge at most `K`, then scaling the left (resp. right) fast arguments by the weighted powers of one variable gives a function vanishing to order `K + 1` at zero. -/
theorem iteratedDeriv_scaled_eq_zero (S : LayerSpec) (K : ℕ) {ρ : ℝ}
    {φ : ComplexSpace (layerFastDimension S) → ℂ} (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ))
    (hvan : ∀ μ : LayerFastIndex S, chargeRetained S K μ → multiTaylorCoefficient φ μ = 0)
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < ρ) {i : ℕ} (hi : i ≤ K) :
    iteratedDeriv i (fun l : ℂ => φ (Fin.append
        (fun k => E (Fin.castAdd S.right.count k) * l ^ S.left.weight k)
        (fun k => E (Fin.natAdd S.left.count k)))) 0 = 0 ∧
    iteratedDeriv i (fun l : ℂ => φ (Fin.append
        (fun k => E (Fin.castAdd S.right.count k))
        (fun k => E (Fin.natAdd S.left.count k) * l ^ S.right.weight k))) 0 = 0 := by
  let w_L : Fin (layerFastDimension S) → ℕ := Fin.append S.left.weight (fun _ => 0)
  let w_R : Fin (layerFastDimension S) → ℕ := Fin.append (fun _ => 0) S.right.weight
  have hsum_L : ∀ μ : LayerFastIndex S, (∑ j, w_L j * μ j) = layerLeftCharge S μ := by
    intro μ
    have h1 : (∑ j : Fin (layerFastDimension S), w_L j * μ j) =
              (∑ j : Fin (S.left.count + S.right.count), w_L j * μ j) := rfl
    rw [h1, Fin.sum_univ_add]
    have h2 : (∑ i : Fin S.right.count, w_L (Fin.natAdd S.left.count i) * μ (Fin.natAdd S.left.count i)) = 0 := by
      have : ∀ i : Fin S.right.count, w_L (Fin.natAdd S.left.count i) = 0 := fun i => by
        dsimp [w_L]
        rw [Fin.append_right]
      simp [this]
    have h3 : (∑ i : Fin S.left.count, w_L (Fin.castAdd S.right.count i) * μ (Fin.castAdd S.right.count i)) =
              layerLeftCharge S μ := by
      dsimp [layerLeftCharge]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : w_L (Fin.castAdd S.right.count i) = S.left.weight i := by
        dsimp [w_L]
        rw [Fin.append_left]
      rw [this]
    rw [h2, add_zero, h3]
  have hsum_R : ∀ μ : LayerFastIndex S, (∑ j, w_R j * μ j) = layerRightCharge S μ := by
    intro μ
    have h1 : (∑ j : Fin (layerFastDimension S), w_R j * μ j) =
              (∑ j : Fin (S.left.count + S.right.count), w_R j * μ j) := rfl
    rw [h1, Fin.sum_univ_add]
    have h2 : (∑ i : Fin S.left.count, w_R (Fin.castAdd S.right.count i) * μ (Fin.castAdd S.right.count i)) = 0 := by
      have : ∀ i : Fin S.left.count, w_R (Fin.castAdd S.right.count i) = 0 := fun i => by
        dsimp [w_R]
        rw [Fin.append_left]
      simp [this]
    have h3 : (∑ i : Fin S.right.count, w_R (Fin.natAdd S.left.count i) * μ (Fin.natAdd S.left.count i)) =
              layerRightCharge S μ := by
      dsimp [layerRightCharge]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : w_R (Fin.natAdd S.left.count i) = S.right.weight i := by
        dsimp [w_R]
        rw [Fin.append_right]
      rw [this]
    rw [h2, zero_add, h3]
  have hvan_L : ∀ μ : Fin (layerFastDimension S) → ℕ, (∑ j, w_L j * μ j) ≤ K → multiTaylorCoefficient φ μ = 0 := by
    intro μ hle
    rw [hsum_L] at hle
    exact hvan μ (Or.inl hle)
  have hvan_R : ∀ μ : Fin (layerFastDimension S) → ℕ, (∑ j, w_R j * μ j) ≤ K → multiTaylorCoefficient φ μ = 0 := by
    intro μ hle
    rw [hsum_R] at hle
    exact hvan μ (Or.inr hle)
  have h_left_eq : (fun l : ℂ => φ (Fin.append
      (fun k => E (Fin.castAdd S.right.count k) * l ^ S.left.weight k)
      (fun k => E (Fin.natAdd S.left.count k)))) =
      (fun l : ℂ => φ (weightedScale w_L l E)) := by
    funext l
    have hvec : (Fin.append
        (fun k => E (Fin.castAdd S.right.count k) * l ^ S.left.weight k)
        (fun k => E (Fin.natAdd S.left.count k)) : Fin (S.left.count + S.right.count) → ℂ) =
        (weightedScale w_L l E : Fin (S.left.count + S.right.count) → ℂ) := by
      ext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]
        dsimp [weightedScale, w_L]
        rw [Fin.append_left]
      · rw [Fin.append_right]
        dsimp [weightedScale, w_L]
        rw [Fin.append_right, pow_zero, mul_one]
    exact congr_arg φ hvec
  have h_right_eq : (fun l : ℂ => φ (Fin.append
      (fun k => E (Fin.castAdd S.right.count k))
      (fun k => E (Fin.natAdd S.left.count k) * l ^ S.right.weight k))) =
      (fun l : ℂ => φ (weightedScale w_R l E)) := by
    funext l
    have hvec : (Fin.append
        (fun k => E (Fin.castAdd S.right.count k))
        (fun k => E (Fin.natAdd S.left.count k) * l ^ S.right.weight k) :
        Fin (S.left.count + S.right.count) → ℂ) =
        (weightedScale w_R l E : Fin (S.left.count + S.right.count) → ℂ) := by
      ext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]
        dsimp [weightedScale, w_R]
        rw [Fin.append_left, pow_zero, mul_one]
      · rw [Fin.append_right]
        dsimp [weightedScale, w_R]
        rw [Fin.append_right]
    exact congr_arg φ hvec
  constructor
  · rw [h_left_eq]
    exact weightedScale_iteratedDeriv_eq_zero w_L hφ hvan_L hE hi
  · rw [h_right_eq]
    exact weightedScale_iteratedDeriv_eq_zero w_R hφ hvan_R hE hi

end Hilbert16.OneRateLayers
