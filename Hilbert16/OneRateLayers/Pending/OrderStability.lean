import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeTransformAnalytic
import Hilbert16.OneRateLayers.Pending.DriftBounds
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.Pending.FlowLipschitz
import Hilbert16.OneRateLayers.Pending.GronwallApprox
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Stability of the reduced output under raising the slow order
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def slowPoly (a : ℕ → ℂ) (J : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, z ^ j * a j

private def chargeTransformSlowCoeff {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) : ℂ :=
  ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0

private def chargeDriftSlowCoeff {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K j : ℕ) (w : LayerBoundedPoint S)
    (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ) : ℂ :=
  ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
      N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ *
        ζ ^ (layerLeftCharge S μ - 1)
    else 0

private theorem chargeTransform_eq_slowPoly {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (x : OneRatePoint S.ordinaryDimension)
    (E : ComplexSpace (layerFastDimension S)) (h : ℂ) :
    chargeTransform N K J x E h = slowPoly (fun j => chargeTransformSlowCoeff N K j x E) J h := rfl

private theorem chargeDrift_eq_slowPoly {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (w : LayerBoundedPoint S)
    (x : OneRatePoint S.ordinaryDimension) (ζ h : ℂ) :
    chargeDrift N K J w x ζ h = slowPoly (fun j => chargeDriftSlowCoeff N K j w x ζ) J h := rfl

private theorem slowPoly_analytic (a : ℕ → ℂ) (J : ℕ) :
    AnalyticOnNhd ℂ (slowPoly a J) Set.univ := by
  intro z hz
  unfold slowPoly
  fun_prop

private theorem iteratedDeriv_slowPoly (a : ℕ → ℂ) (J k : ℕ) :
    iteratedDeriv k (slowPoly a J) 0 =
      if k < J then (k.factorial : ℂ) * a k else 0 := by
  have hdiff : ∀ j ∈ Finset.range J,
      ContDiffAt ℂ k (fun z : ℂ => z ^ j * a j) 0 := by
    intro j hj
    fun_prop
  change iteratedDeriv k (fun z : ℂ => ∑ j ∈ Finset.range J, z ^ j * a j) 0 = _
  rw [iteratedDeriv_fun_sum hdiff]
  by_cases hk : k < J
  · rw [if_pos hk]
    have hmem : k ∈ Finset.range J := Finset.mem_range.mpr hk
    rw [Finset.sum_eq_single k]
    · rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      simp
    · intro j hj hjk
      rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
      simp [Ne.symm hjk]
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hne : k ≠ j := by omega
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
    simp [hne]

private theorem slowPoly_order_tail_bound {a : ℕ → ℂ} {J J' : ℕ} (hJJ' : J ≤ J')
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DiffContOnCl ℂ (fun z => slowPoly a J' z - slowPoly a J z)
      (Metric.ball (0 : ℂ) r))
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖slowPoly a J' z - slowPoly a J z‖ ≤ M)
    {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖slowPoly a J' h - slowPoly a J h‖ ≤
      ((J' - J : ℝ) * M / r ^ J) * ‖h‖ ^ J := by
  have hcont (k L : ℕ) : ContDiffAt ℂ k (slowPoly a L) 0 := by
    unfold slowPoly
    fun_prop
  have hcoeff (k : ℕ) (hJk : J ≤ k) (hkJ' : k < J') :
      ‖a k‖ ≤ M / r ^ k := by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      k hr hf hbound
    have hderiv : iteratedDeriv k
        (fun z => slowPoly a J' z - slowPoly a J z) 0 = (k.factorial : ℂ) * a k := by
      change iteratedDeriv k (slowPoly a J' - slowPoly a J) 0 = _
      rw [iteratedDeriv_sub (hcont k J') (hcont k J)]
      rw [iteratedDeriv_slowPoly, iteratedDeriv_slowPoly]
      simp [hkJ', not_lt_of_ge hJk]
    have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnorm : ‖(k.factorial : ℂ) * a k‖ = (k.factorial : ℝ) * ‖a k‖ := by
      simp [norm_mul]
    have hineq : (k.factorial : ℝ) * ‖a k‖ ≤
        (k.factorial : ℝ) * (M / r ^ k) := by
      calc
        (k.factorial : ℝ) * ‖a k‖ =
            ‖iteratedDeriv k (fun z => slowPoly a J' z - slowPoly a J z) 0‖ := by
          rw [hderiv, hnorm]
        _ ≤ (k.factorial : ℝ) * M / r ^ k := hcauchy
        _ = (k.factorial : ℝ) * (M / r ^ k) := by ring
    exact (mul_le_mul_iff_of_pos_left hfact).mp hineq
  have hpoly : slowPoly a J' h - slowPoly a J h =
      ∑ m ∈ Finset.range (J' - J), h ^ (J + m) * a (J + m) := by
    unfold slowPoly
    have hdecomp : J' = J + (J' - J) := by omega
    rw [hdecomp, Finset.sum_range_add_sub_sum_range]
    simp
  rw [hpoly]
  let A : ℝ := ‖h‖ ^ J * (M / r ^ J)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  calc
    ‖∑ m ∈ Finset.range (J' - J), h ^ (J + m) * a (J + m)‖ ≤
        ∑ m ∈ Finset.range (J' - J), ‖h ^ (J + m) * a (J + m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (J' - J), A := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' : m < J' - J := Finset.mem_range.mp hm
      have hkm : J + m < J' := by omega
      have hck := hcoeff (J + m) (by omega) hkm
      rw [norm_mul, norm_pow]
      have hnorm_le_r : ‖h‖ ≤ r := by linarith [hh]
      have hn : ‖h‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg _) hnorm_le_r m
      have hnum : ‖h‖ ^ m * M ≤ r ^ m * M := mul_le_mul_of_nonneg_right hn hM
      have hratio : r ^ m * M / r ^ (J + m) = M / r ^ J := by
        rw [pow_add]
        field_simp [ne_of_gt hr]
      calc
        ‖h‖ ^ (J + m) * ‖a (J + m)‖ ≤
            ‖h‖ ^ (J + m) * (M / r ^ (J + m)) :=
          mul_le_mul_of_nonneg_left hck (pow_nonneg (norm_nonneg _) _)
        _ = ‖h‖ ^ J * (‖h‖ ^ m * M / r ^ (J + m)) := by
          rw [pow_add]
          ring
        _ ≤ ‖h‖ ^ J * (r ^ m * M / r ^ (J + m)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hnum (pow_nonneg hr.le _))
            (pow_nonneg (norm_nonneg _) _)
        _ = A := by
          dsimp [A]
          rw [hratio]
    _ = (J' - J : ℝ) * A := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hJJ']
    _ = ((J' - J : ℝ) * M / r ^ J) * ‖h‖ ^ J := by
      dsimp [A]
      ring

private theorem chargeTransform_analytic_inverseClock {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < N.fastRadius) :
    AnalyticOnNhd ℂ (fun h : ℂ => chargeTransform N K J x E h) Set.univ := by
  intro h hh
  let g : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) × ℂ → ℂ :=
    fun z => chargeTransform N K J z.1 z.2.1 z.2.2
  have hgan : AnalyticAt ℂ g (x, (E, h)) := by
    simpa [g] using (analyticOnNhd_chargeTransform N K J (x, E, h)
      ⟨hx, ⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hE), Set.mem_univ h⟩⟩)
  have hg₁ : AnalyticAt ℂ (fun y : ComplexSpace (layerFastDimension S) × ℂ => (x, y))
      (E, h) := by fun_prop
  have hg₂ : AnalyticAt ℂ (fun z : ℂ => (E, z)) h := by fun_prop
  have houter := hgan.comp hg₁
  have hf := houter.comp hg₂
  have hfun : ((g ∘ (fun y : ComplexSpace (layerFastDimension S) × ℂ => (x, y))) ∘
      (fun z : ℂ => (E, z))) = fun z => chargeTransform N K J x E z := by
    funext z
    rfl
  rw [hfun] at hf
  exact hf

private theorem chargeDrift_analytic_inverseClock {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (w : LayerBoundedPoint S)
    (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ) :
    AnalyticOnNhd ℂ (fun h : ℂ => chargeDrift N K J w x ζ h) Set.univ := by
  simpa only [chargeDrift_eq_slowPoly] using
    slowPoly_analytic (fun j => chargeDriftSlowCoeff N K j w x ζ) J

private theorem layerEndpointRight_norm_lt {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N}
    (hB : B.amplitude ≤ layerChargeAmplitude N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖layerEndpointRight S w ζ‖ < N.fastRadius := by
  have hA : 2 * B.amplitude < N.fastRadius := by
    have hfast : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlt := lt_of_lt_of_le B.amplitude_room hfast
    linarith [B.amplitude_positive]
  apply (pi_norm_lt_iff N.fast_positive).2
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerEndpointRight, Fin.append_left]
    exact (norm_le_pi_norm w.1 i).trans_lt (hw.1.trans hA)
  · simp only [layerEndpointRight, Fin.append_right]
    rw [norm_mul, norm_pow]
    have hi : ‖w.2.1 i‖ ≤ ‖w.2.1‖ := norm_le_pi_norm _ _
    have hp : ‖ζ‖ ^ S.right.weight i ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
    calc
      ‖w.2.1 i‖ * ‖ζ‖ ^ S.right.weight i ≤ ‖w.2.1‖ * 1 := by
        calc
          ‖w.2.1 i‖ * ‖ζ‖ ^ S.right.weight i ≤
              ‖w.2.1‖ * ‖ζ‖ ^ S.right.weight i :=
            mul_le_mul_of_nonneg_right hi (pow_nonneg (norm_nonneg _) _)
          _ ≤ ‖w.2.1‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖w.2.1‖ := by ring
      _ < 2 * B.amplitude := hw.2.1
      _ < N.fastRadius := hA

private theorem layerEndpointLeft_norm_lt {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N}
    (hB : B.amplitude ≤ layerChargeAmplitude N) {w : LayerBoundedPoint S}
    (hw : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖layerEndpointLeft S w ζ‖ < N.fastRadius := by
  have hA : 2 * B.amplitude < N.fastRadius := by
    have hfast : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlt := lt_of_lt_of_le B.amplitude_room hfast
    linarith [B.amplitude_positive]
  apply (pi_norm_lt_iff N.fast_positive).2
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [layerEndpointLeft, Fin.append_left]
    rw [norm_mul, norm_pow]
    have hi : ‖w.1 i‖ ≤ ‖w.1‖ := norm_le_pi_norm _ _
    have hp : ‖ζ‖ ^ S.left.weight i ≤ 1 := pow_le_one₀ (norm_nonneg _) hζ
    calc
      ‖w.1 i‖ * ‖ζ‖ ^ S.left.weight i ≤ ‖w.1‖ * 1 := by
        calc
          ‖w.1 i‖ * ‖ζ‖ ^ S.left.weight i ≤
              ‖w.1‖ * ‖ζ‖ ^ S.left.weight i :=
            mul_le_mul_of_nonneg_right hi (pow_nonneg (norm_nonneg _) _)
          _ ≤ ‖w.1‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖w.1‖ := by ring
      _ < 2 * B.amplitude := hw.1
      _ < N.fastRadius := hA
  · simp only [layerEndpointLeft, Fin.append_right]
    exact (norm_le_pi_norm w.2.1 i).trans_lt (hw.2.1.trans hA)

private theorem layerOneRateBox_mem {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {s y : ℂ}
    {η : ComplexSpace S.ordinaryDimension}
    (hs : s ∈ layerTimeRoom (2 * N.timeRadius))
    (hy : ‖y - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius)
    (hη : ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius) :
    (s, y, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) := by
  rcases hs with ⟨t, ht, hst⟩
  refine ⟨⟨t, ht, ?_⟩, ?_, ?_⟩
  · have := N.time_positive
    linarith
  · have := N.state_positive
    linarith
  · have := N.parameter_positive
    linarith

private theorem chargeTransform_order_tail_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J J' : ℕ) (hJJ' : J ≤ J')
    {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    {E : ComplexSpace (layerFastDimension S)} (hE : ‖E‖ < N.fastRadius)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖chargeTransform N K J' x E z - chargeTransform N K J x E z‖ ≤ M)
    {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖chargeTransform N K J' x E h - chargeTransform N K J x E h‖ ≤
      ((J' - J : ℝ) * M / r ^ J) * ‖h‖ ^ J := by
  let a : ℕ → ℂ := fun j => chargeTransformSlowCoeff N K j x E
  have heq : (fun z : ℂ => chargeTransform N K J' x E z - chargeTransform N K J x E z) =
      fun z => slowPoly a J' z - slowPoly a J z := by
    funext z
    simp [a, chargeTransform_eq_slowPoly]
  have han : AnalyticOnNhd ℂ
      (fun z : ℂ => chargeTransform N K J' x E z - chargeTransform N K J x E z) Set.univ := by
    intro z hz
    exact (chargeTransform_analytic_inverseClock N K J' hx hE z (Set.mem_univ z)).sub
      (chargeTransform_analytic_inverseClock N K J hx hE z (Set.mem_univ z))
  have hfd : DiffContOnCl ℂ
      (fun z : ℂ => chargeTransform N K J' x E z - chargeTransform N K J x E z)
      (Metric.ball (0 : ℂ) r) :=
    han.differentiableOn.diffContOnCl_ball (Set.subset_univ _)
  have hf : DiffContOnCl ℂ (fun z : ℂ => slowPoly a J' z - slowPoly a J z)
      (Metric.ball (0 : ℂ) r) := by
    rw [heq] at hfd
    exact hfd
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖slowPoly a J' z - slowPoly a J z‖ ≤ M := by
    intro z hz
    have h' := hbound z hz
    simpa [a, chargeTransform_eq_slowPoly] using h'
  have htail := slowPoly_order_tail_bound (a := a) hJJ' hr hM hf hb hh
  simpa [a, chargeTransform_eq_slowPoly] using htail

private theorem chargeDrift_order_tail_bound {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J J' : ℕ) (hJJ' : J ≤ J')
    (w : LayerBoundedPoint S) (x : OneRatePoint S.ordinaryDimension) (ζ : ℂ)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖chargeDrift N K J' w x ζ z - chargeDrift N K J w x ζ z‖ ≤ M)
    {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖chargeDrift N K J' w x ζ h - chargeDrift N K J w x ζ h‖ ≤
      ((J' - J : ℝ) * M / r ^ J) * ‖h‖ ^ J := by
  let a : ℕ → ℂ := fun j => chargeDriftSlowCoeff N K j w x ζ
  have heq : (fun z : ℂ => chargeDrift N K J' w x ζ z - chargeDrift N K J w x ζ z) =
      fun z => slowPoly a J' z - slowPoly a J z := by
    funext z
    simp [a, chargeDrift_eq_slowPoly]
  have han : AnalyticOnNhd ℂ
      (fun z : ℂ => chargeDrift N K J' w x ζ z - chargeDrift N K J w x ζ z) Set.univ := by
    intro z hz
    exact (chargeDrift_analytic_inverseClock N K J' w x ζ z (Set.mem_univ z)).sub
      (chargeDrift_analytic_inverseClock N K J w x ζ z (Set.mem_univ z))
  have hfd : DiffContOnCl ℂ
      (fun z : ℂ => chargeDrift N K J' w x ζ z - chargeDrift N K J w x ζ z)
      (Metric.ball (0 : ℂ) r) :=
    han.differentiableOn.diffContOnCl_ball (Set.subset_univ _)
  have hf : DiffContOnCl ℂ (fun z : ℂ => slowPoly a J' z - slowPoly a J z)
      (Metric.ball (0 : ℂ) r) := by
    rw [heq] at hfd
    exact hfd
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖slowPoly a J' z - slowPoly a J z‖ ≤ M := by
    intro z hz
    have h' := hbound z hz
    simpa [a, chargeDrift_eq_slowPoly] using h'
  have htail := slowPoly_order_tail_bound (a := a) hJJ' hr hM hf hb hh
  simpa [a, chargeDrift_eq_slowPoly] using htail

/- Proof sketch. Take `ρ, δ` from `reducedTransform_endpoint_bounds` and `chargeDrift_bounds` (shrunk: `ρ ≤ 1`, `δ ≤ 1`, `ρ L ≤ 1/2`). For fixed `J ≤ J'` and `w`, the differences `chargeTransform N K J - chargeTransform N K J'` and `chargeDrift N K J - chargeDrift N K J'` are `Σ_{J ≤ j < J'} h ^ j (…)` with bounded coefficients (Gevrey bounds at fixed `j`), so `≤ C₀ ‖h‖ ^ J` for `‖h‖ ≤ 1`. Inputs: `u_i = z - T_i(0, u_i)` with `u_i = y_i 0` in the state ball (`‖y_i 0 - c‖ ≤ N.stateRadius`); half-Lipschitz gives `‖u₁ - u₂‖ ≤ 2 ‖T_J(0,u₂) - T_{J'}(0,u₂)‖ ≤ 2 C₀ ‖h‖ ^ J`. Paths: `volterra_gronwall_approx`-type estimate (or a direct integral Gronwall) with Lipschitz `‖p.2.1‖ L ≤ 1/2` and defect `‖p.2.1‖ C₀ ‖h‖ ^ J`. Output: `rectFlow_lipschitz` (states within `R.stateRadius / 2`), half-Lipschitz of `T_J(1, ·)` and the difference bound at `y₂ 1`. -/
set_option maxHeartbeats 4000000 in
/-- For small layer exponentials and inverse clocks of size proportional to the inverse slow order, any two reduced inputs and drift solutions of slow orders `J ≤ J'` in the state room give endpoint outputs differing by the `J`-th power of the inverse clock. -/
theorem reduced_order_stability {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N)
    (hB : B.amplitude ≤ layerChargeAmplitude N) (K : ℕ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ ∀ (J J' : ℕ), J ≤ J' →
      ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
      ∃ C : ℝ, ∀ p : ℂ × ℂ × ℂ, ‖p.1‖ < ρ → ‖p.2.1‖ < ρ → ‖p.2.2‖ * (J' + 1) < δ →
      ∀ (u₁ u₂ : ℂ) (y₁ y₂ : ℝ → ℂ),
        w.2.2.1 = u₁ + chargeTransform N K J ((0 : ℂ), u₁, w.2.2.2) (layerEndpointRight S w p.1) p.2.2 →
        w.2.2.1 = u₂ + chargeTransform N K J' ((0 : ℂ), u₂, w.2.2.2) (layerEndpointRight S w p.1) p.2.2 →
        ContinuousOn y₁ (Icc 0 1) → ContinuousOn y₂ (Icc 0 1) →
        (∀ s ∈ Icc (0 : ℝ) 1, y₁ s = u₁ +
          ∫ σ in (0 : ℝ)..s, p.2.1 * chargeDrift N K J w ((σ : ℂ), y₁ σ, w.2.2.2) p.1 p.2.2) →
        (∀ s ∈ Icc (0 : ℝ) 1, y₂ s = u₂ +
          ∫ σ in (0 : ℝ)..s, p.2.1 * chargeDrift N K J' w ((σ : ℂ), y₂ σ, w.2.2.2) p.1 p.2.2) →
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y₁ s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius) →
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y₂ s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius) →
        ‖R.flow ((1 : ℂ), y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, w.2.2.2)
            (layerEndpointLeft S w p.1) p.2.2, w.2.2.2) -
          R.flow ((1 : ℂ), y₂ 1 + chargeTransform N K J' ((1 : ℂ), y₂ 1, w.2.2.2)
            (layerEndpointLeft S w p.1) p.2.2, w.2.2.2)‖ ≤ C * ‖p.2.2‖ ^ J := by
  obtain ⟨ρT, δT, hρT, hδT, hEndpoint⟩ := reducedTransform_endpoint_bounds B hB K
  obtain ⟨δD, M, L, hδD, hDriftBounds⟩ := chargeDrift_bounds N K
  obtain ⟨Lf, hLf, hFlow⟩ := rectFlow_lipschitz R
  let L₀ : ℝ := max L 0
  let ρ : ℝ := min 1 (min ρT (1 / (2 * (L₀ + 1))))
  let δ : ℝ := min (δT / 4) (δD / 4)
  have hρpos : 0 < ρ := by
    dsimp [ρ, L₀]
    positivity
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  have hρone : ρ ≤ 1 := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρTle : ρ ≤ ρT := by
    dsimp [ρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρLle : ρ ≤ 1 / (2 * (L₀ + 1)) := by
    dsimp [ρ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hδTle : δ ≤ δT / 4 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδDle : δ ≤ δD / 4 := by
    dsimp [δ]
    exact min_le_right _ _
  refine ⟨ρ, δ, hρpos, hδpos, ?_⟩
  intro J J' hJJ' w hw
  let rT : ℝ := δT / (2 * ((J' : ℝ) + 1))
  let CT : ℝ := (J' - J : ℝ) * (N.stateRadius / 8) / rT ^ J
  let rD : ℝ := δD / (2 * ((J' : ℝ) + 1))
  let M₀ : ℝ := max M 0
  let CD : ℝ := (J' - J : ℝ) * (2 * M₀) / rD ^ J
  let P : ℝ := (2 * CT + ρ * CD) * Real.exp (1 / 2)
  let C : ℝ := Lf * (3 / 2 * P + CT)
  have hden : 0 < (J' : ℝ) + 1 := by positivity
  have hrT : 0 < rT := by
    dsimp [rT]
    positivity
  have hrD : 0 < rD := by
    dsimp [rD]
    positivity
  have hCT : 0 ≤ CT := by
    have hJdiff : 0 ≤ (J' : ℝ) - (J : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hJJ')
    dsimp [CT]
    exact div_nonneg
      (mul_nonneg hJdiff (div_nonneg N.state_positive.le (by norm_num)))
      (pow_nonneg hrT.le _)
  have hM₀ : 0 ≤ M₀ := by
    dsimp [M₀]
    exact le_max_right _ _
  have hCD : 0 ≤ CD := by
    have hJdiff : 0 ≤ (J' : ℝ) - (J : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hJJ')
    dsimp [CD]
    exact div_nonneg (mul_nonneg hJdiff (mul_nonneg (by norm_num) hM₀))
      (pow_nonneg hrD.le _)
  have hP : 0 ≤ P := by
    dsimp [P]
    positivity
  refine ⟨C, ?_⟩
  intro p hpζ hpQ hph u₁ u₂ y₁ y₂ hinput₁ hinput₂ hy₁c hy₂c hpath₁ hpath₂ hstates₁ hstates₂
  let ζ : ℂ := p.1
  let Q : ℂ := p.2.1
  let h : ℂ := p.2.2
  let η : ComplexSpace S.ordinaryDimension := w.2.2.2
  let t : ℝ := ‖h‖ ^ J
  have hζT : ‖ζ‖ < ρT := lt_of_lt_of_le hpζ hρTle
  have hζone : ‖ζ‖ ≤ 1 := le_trans hpζ.le hρone
  have hsmallCast : ‖h‖ * ((J' : ℝ) + 1) < δ := by
    simpa only [Nat.cast_add, Nat.cast_one] using hph
  have hsmallTprod : ‖h‖ * ((J' : ℝ) + 1) ≤ δT := by
    exact (le_of_lt hsmallCast).trans (by linarith [hδTle])
  have hsmallJprod : ‖h‖ * ((J : ℝ) + 1) ≤ δT := by
    have hJcast : (J : ℝ) + 1 ≤ (J' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJJ'
    exact (mul_le_mul_of_nonneg_left hJcast (norm_nonneg h)).trans hsmallTprod
  have hsmallDprod : ‖h‖ * ((J' : ℝ) + 1) ≤ δD := by
    exact (le_of_lt hsmallCast).trans (by linarith [hδDle])
  have hsmallDJprod : ‖h‖ * ((J : ℝ) + 1) ≤ δD := by
    have hJcast : (J : ℝ) + 1 ≤ (J' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJJ'
    exact (mul_le_mul_of_nonneg_left hJcast (norm_nonneg h)).trans hsmallDprod
  have hδTfrac : δ ≤ δT / 4 := hδTle
  have hδDfrac : δ ≤ δD / 4 := hδDle
  have hsmallh : ‖h‖ < δ / ((J' : ℝ) + 1) := by
    rw [lt_div_iff₀ hden]
    exact hsmallCast
  have hhT : ‖h‖ ≤ rT / 2 := by
    have hquot : δ / ((J' : ℝ) + 1) ≤ (δT / 4) / ((J' : ℝ) + 1) :=
      div_le_div_of_nonneg_right hδTfrac (by positivity)
    have heq : rT / 2 = (δT / 4) / ((J' : ℝ) + 1) := by
      dsimp [rT]
      field_simp
      <;> ring
    rw [heq]
    exact le_of_lt (lt_of_lt_of_le hsmallh hquot)
  have hhD : ‖h‖ ≤ rD / 2 := by
    have hquot : δ / ((J' : ℝ) + 1) ≤ (δD / 4) / ((J' : ℝ) + 1) :=
      div_le_div_of_nonneg_right hδDfrac (by positivity)
    have heq : rD / 2 = (δD / 4) / ((J' : ℝ) + 1) := by
      dsimp [rD]
      field_simp
      <;> ring
    rw [heq]
    exact le_of_lt (lt_of_lt_of_le hsmallh hquot)
  rcases hw with ⟨hwL, hwR, hwinput, hwη⟩
  have hAmpFast : 2 * B.amplitude < N.fastRadius := by
    have hfast : min S.profileRadius (min R.fastRadius N.fastRadius) ≤ N.fastRadius :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlt := lt_of_lt_of_le B.amplitude_room hfast
    linarith [B.amplitude_positive]
  have hParamN : 2 * B.parameterRadius < 2 * N.parameterRadius := by
    have hparam : 16 * B.parameterRadius < N.parameterRadius := by
      have hle : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
          N.parameterRadius := (min_le_right _ _).trans (min_le_right _ _)
      exact lt_of_lt_of_le B.parameter_room hle
    linarith [B.parameter_positive]
  have hParamRoom : ‖η - complexify S.base.parameterCenter‖ < 2 * N.parameterRadius :=
    (hwη.trans hParamN)
  have hAmpLfast : ‖w.1‖ < N.fastRadius := hwL.trans hAmpFast
  have hAmpRfast : ‖w.2.1‖ < N.fastRadius := hwR.trans hAmpFast
  have htimePos : 0 < 2 * N.timeRadius := mul_pos (by norm_num) N.time_positive
  have hs₀ : (0 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) := by
    refine ⟨0, by norm_num, ?_⟩
    simpa using htimePos
  have hs₁ : (1 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) := by
    refine ⟨1, by norm_num, ?_⟩
    simpa using htimePos
  have hy₁₀ : y₁ 0 = u₁ := by
    simpa using hpath₁ 0 (by norm_num)
  have hy₂₀ : y₂ 0 = u₂ := by
    simpa using hpath₂ 0 (by norm_num)
  have hu₁state : ‖u₁ - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    rw [← hy₁₀]
    exact hstates₁ 0 (by norm_num)
  have hu₂state : ‖u₂ - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    rw [← hy₂₀]
    exact hstates₂ 0 (by norm_num)
  have hu₁ball : u₁ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hu₁state (by nlinarith [N.state_positive])
  have hu₂ball : u₂ ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hu₂state (by nlinarith [N.state_positive])
  have hy₁₁state : ‖y₁ 1 - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius :=
    hstates₁ 1 (by norm_num)
  have hy₂₁state : ‖y₂ 1 - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius :=
    hstates₂ 1 (by norm_num)
  have hy₁₁ball : y₁ 1 ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hy₁₁state (by nlinarith [N.state_positive])
  have hy₂₁ball : y₂ 1 ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hy₂₁state (by nlinarith [N.state_positive])
  have hRright : layerEndpointRight S w ζ ∈
      ({layerEndpointRight S w ζ, layerEndpointLeft S w ζ} :
        Set (ComplexSpace (layerFastDimension S))) := by simp
  have hRleft : layerEndpointLeft S w ζ ∈
      ({layerEndpointRight S w ζ, layerEndpointLeft S w ζ} :
        Set (ComplexSpace (layerFastDimension S))) := by simp
  have hTtail : ∀ (s : ℂ), s ∈ layerTimeRoom (2 * N.timeRadius) →
      ∀ u : ℂ, ‖u - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius →
      ∀ E : ComplexSpace (layerFastDimension S),
        E ∈ ({layerEndpointRight S w ζ, layerEndpointLeft S w ζ} :
          Set (ComplexSpace (layerFastDimension S))) →
        ‖chargeTransform N K J (s, u, η) E h - chargeTransform N K J' (s, u, η) E h‖ ≤
          CT * t := by
    intro s hs u hu E hE
    have huBall : u ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hu (by nlinarith [N.state_positive])
    have hx : (s, u, η) ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
        (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) :=
      layerOneRateBox_mem hs hu hParamRoom
    have hEfast : ‖E‖ < N.fastRadius := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
      rcases hE with hEr | hEl
      · rw [hEr]
        exact layerEndpointRight_norm_lt hB ⟨hwL, hwR, hwinput, hwη⟩ hζone
      · rw [hEl]
        exact layerEndpointLeft_norm_lt hB ⟨hwL, hwR, hwinput, hwη⟩ hζone
    have hcircle : ∀ z ∈ Metric.sphere (0 : ℂ) rT,
        ‖chargeTransform N K J' (s, u, η) E z -
          chargeTransform N K J (s, u, η) E z‖ ≤ N.stateRadius / 8 := by
      intro z hz
      have hzNorm : ‖z‖ = rT := by
        have hh := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hh
      have hscaledJ' : ‖z‖ * ((J' : ℝ) + 1) ≤ δT := by
        have heq : rT * ((J' : ℝ) + 1) = δT / 2 := by
          dsimp [rT]
          field_simp
          <;> ring
        calc
          ‖z‖ * ((J' : ℝ) + 1) = δT / 2 := by rw [hzNorm, heq]
          _ ≤ δT := by linarith
      have hJcast : (J : ℝ) + 1 ≤ (J' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJJ'
      have hscaledJ : ‖z‖ * ((J : ℝ) + 1) ≤ δT := by
        calc
          ‖z‖ * ((J : ℝ) + 1) ≤ ‖z‖ * ((J' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hJcast (norm_nonneg _)
          _ ≤ δT := hscaledJ'
      have hbJ' := hEndpoint J' w ζ z s u u ⟨hwL, hwR, hwinput, hwη⟩ hζT
        hscaledJ' hs huBall huBall E hE
      have hbJ := hEndpoint J w ζ z s u u ⟨hwL, hwR, hwinput, hwη⟩ hζT
        hscaledJ hs huBall huBall E hE
      calc
        ‖chargeTransform N K J' (s, u, η) E z -
            chargeTransform N K J (s, u, η) E z‖ ≤
            ‖chargeTransform N K J' (s, u, η) E z‖ +
              ‖chargeTransform N K J (s, u, η) E z‖ := norm_sub_le _ _
        _ ≤ N.stateRadius / 16 + N.stateRadius / 16 := add_le_add hbJ'.1 hbJ.1
        _ = N.stateRadius / 8 := by ring
    have htail := chargeTransform_order_tail_bound N K J J' hJJ' hx hEfast hrT
      (div_nonneg N.state_positive.le (by norm_num)) hcircle hhT
    simpa [CT, t, norm_sub_rev] using htail
  have hDtail : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ∀ y : ℂ, ‖y - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius →
        ‖chargeDrift N K J w ((s : ℂ), y, η) ζ h -
          chargeDrift N K J' w ((s : ℂ), y, η) ζ h‖ ≤ CD * t := by
    intro s hs y hy
    have hsRoom : (s : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) := by
      exact ⟨s, hs, by simpa using htimePos⟩
    have hyBall : y ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hy (by nlinarith [N.state_positive])
    have hcircle : ∀ z ∈ Metric.sphere (0 : ℂ) rD,
        ‖chargeDrift N K J' w ((s : ℂ), y, η) ζ z -
          chargeDrift N K J w ((s : ℂ), y, η) ζ z‖ ≤ 2 * M₀ := by
      intro z hz
      have hzNorm : ‖z‖ = rD := by
        have hh := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hh
      have hscaledJ' : ‖z‖ * ((J' : ℝ) + 1) ≤ δD := by
        have heq : rD * ((J' : ℝ) + 1) = δD / 2 := by
          dsimp [rD]
          field_simp
          <;> ring
        calc
          ‖z‖ * ((J' : ℝ) + 1) = δD / 2 := by rw [hzNorm, heq]
          _ ≤ δD := by linarith
      have hJcast : (J : ℝ) + 1 ≤ (J' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hJJ'
      have hscaledJ : ‖z‖ * ((J : ℝ) + 1) ≤ δD := by
        calc
          ‖z‖ * ((J : ℝ) + 1) ≤ ‖z‖ * ((J' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hJcast (norm_nonneg _)
          _ ≤ δD := hscaledJ'
      have hbJ' := hDriftBounds J' w ζ z η hAmpLfast hAmpRfast hζone hscaledJ' hParamRoom
      have hbJ := hDriftBounds J w ζ z η hAmpLfast hAmpRfast hζone hscaledJ hParamRoom
      calc
        ‖chargeDrift N K J' w ((s : ℂ), y, η) ζ z -
            chargeDrift N K J w ((s : ℂ), y, η) ζ z‖ ≤
            ‖chargeDrift N K J' w ((s : ℂ), y, η) ζ z‖ +
              ‖chargeDrift N K J w ((s : ℂ), y, η) ζ z‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add
          (le_trans (hbJ'.2.1 (s : ℂ) hsRoom y hyBall) (le_max_left M 0))
          (le_trans (hbJ.2.1 (s : ℂ) hsRoom y hyBall) (le_max_left M 0))
        _ = 2 * M₀ := by ring
    have htail := chargeDrift_order_tail_bound N K J J' hJJ' w ((s : ℂ), y, η) ζ hrD
      (mul_nonneg (by norm_num) hM₀) hcircle hhD
    simpa [CD, t, norm_sub_rev] using htail
  have hρL : ‖Q‖ ≤ 1 / (2 * (L₀ + 1)) := (lt_of_lt_of_le hpQ hρLle).le
  have hQfactor : ‖Q‖ * L₀ ≤ 1 / 2 := by
    have hden : 0 < 2 * (L₀ + 1) := by positivity
    have hprod : ‖Q‖ * (2 * (L₀ + 1)) ≤ 1 := (le_div_iff₀ hden).mp hρL
    have hmul : ‖Q‖ * L₀ ≤ ‖Q‖ * (L₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg Q)
    nlinarith [hprod, hmul]
  let Lbar : ℝ := ‖Q‖ * L₀
  let G : ℝ → ℂ → ℂ := fun s y =>
    Q * chargeDrift N K J w ((s : ℂ), y, η) ζ h
  let F : ℝ → ℂ := fun s =>
    Q * (chargeDrift N K J w ((s : ℂ), y₂ s, η) ζ h -
      chargeDrift N K J' w ((s : ℂ), y₂ s, η) ζ h)
  let eps : ℝ := ‖Q‖ * CD * ‖h‖ ^ J
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, ‖F s‖ ≤ eps := by
    intro s hs
    have htail := hDtail s hs (y₂ s) (hstates₂ s hs)
    dsimp [F, eps]
    rw [norm_mul]
    calc
      ‖Q‖ * ‖chargeDrift N K J w ((s : ℂ), y₂ s, η) ζ h -
          chargeDrift N K J' w ((s : ℂ), y₂ s, η) ζ h‖ ≤
          ‖Q‖ * (CD * ‖h‖ ^ J) := mul_le_mul_of_nonneg_left htail (norm_nonneg Q)
      _ = ‖Q‖ * CD * ‖h‖ ^ J := by ring
  have hinputDiff : ‖u₁ - u₂‖ ≤ 2 * CT * t := by
    let T₁ : ℂ := chargeTransform N K J ((0 : ℂ), u₁, η) (layerEndpointRight S w ζ) h
    let T₂ : ℂ := chargeTransform N K J ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h
    let T₂' : ℂ := chargeTransform N K J' ((0 : ℂ), u₂, η) (layerEndpointRight S w ζ) h
    have hsum : u₁ + T₁ = u₂ + T₂' := by
      dsimp [T₁, T₂']
      exact hinput₁.symm.trans hinput₂
    have hbase : u₁ - u₂ = T₂' - T₁ := by linear_combination hsum
    have hsplit : u₁ - u₂ = (T₂' - T₂) + (T₂ - T₁) := by
      rw [hbase]
      dsimp [T₁, T₂, T₂']
      ring
    have htailRaw := hTtail 0 hs₀ u₂ hu₂state (layerEndpointRight S w ζ) hRright
    have htail : ‖T₂' - T₂‖ ≤ CT * t := by
      simpa [T₂, T₂', norm_sub_rev] using htailRaw
    have hlip := (hEndpoint J w ζ h 0 u₁ u₂ ⟨hwL, hwR, hwinput, hwη⟩
      hζT hsmallJprod hs₀ hu₁ball hu₂ball (layerEndpointRight S w ζ) hRright).2
    have hswap : ‖u₂ - u₁‖ = ‖u₁ - u₂‖ := by rw [norm_sub_rev]
    have hstep : ‖u₁ - u₂‖ ≤ CT * t + ‖u₁ - u₂‖ / 2 := by
      calc
        ‖u₁ - u₂‖ = ‖(T₂' - T₂) + (T₂ - T₁)‖ := by rw [hsplit]
        _ ≤ ‖T₂' - T₂‖ + ‖T₂ - T₁‖ := norm_add_le _ _
        _ ≤ CT * t + ‖u₂ - u₁‖ / 2 :=
          add_le_add htail (by simpa [T₁, T₂, norm_sub_rev] using hlip)
        _ = CT * t + ‖u₁ - u₂‖ / 2 := by rw [hswap]
    nlinarith [hstep]
  have hDriftJ := hDriftBounds J w ζ h η hAmpLfast hAmpRfast hζone hsmallDJprod hParamRoom
  have hDriftJ' := hDriftBounds J' w ζ h η hAmpLfast hAmpRfast hζone hsmallDprod hParamRoom
  let fieldJ : ℂ × ℂ → ℂ := fun x =>
    chargeDrift N K J w (x.1, x.2, η) ζ h
  let fieldJ' : ℂ × ℂ → ℂ := fun x =>
    chargeDrift N K J' w (x.1, x.2, η) ζ h
  have harg₁ : ContinuousOn (fun s : ℝ => ((s : ℂ), y₁ s)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.prodMk hy₁c
  have harg₁mem : ∀ s ∈ Icc (0 : ℝ) 1,
      ((s : ℂ), y₁ s) ∈ layerTimeRoom (2 * N.timeRadius) ×ˢ
        Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
    intro s hs
    refine ⟨⟨s, hs, by simpa using htimePos⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (hstates₁ s hs) (by nlinarith [N.state_positive])
  have hfield₁cont : ContinuousOn fieldJ (layerTimeRoom (2 * N.timeRadius) ×ˢ
      Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := by
    simpa [fieldJ] using hDriftJ.1.continuousOn
  have hcomp₁ : ContinuousOn (fun s : ℝ => fieldJ ((s : ℂ), y₁ s))
      (Icc (0 : ℝ) 1) := hfield₁cont.comp harg₁ harg₁mem
  have hyc : ContinuousOn (fun s => G s (y₁ s)) (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun s : ℝ => Q * fieldJ ((s : ℂ), y₁ s)) (Icc (0 : ℝ) 1)
    exact continuousOn_const.mul hcomp₁
  have hstart₁ : y₁ 0 = u₁ := hy₁₀
  have hy : ∀ s ∈ Icc (0 : ℝ) 1,
      y₁ s = y₁ 0 + ∫ σ in (0 : ℝ)..s, G σ (y₁ σ) := by
    intro s hs
    simpa only [← hstart₁] using hpath₁ s hs
  have hclampCont : Continuous (fun s : ℝ => max 0 (min 1 s)) := by fun_prop
  have hclampMem (s : ℝ) : max 0 (min 1 s) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact le_max_left _ _
    · exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩
  have hclampId {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      max 0 (min 1 s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let y₂ext : ℝ → ℂ := fun s => y₂ (max 0 (min 1 s))
  have hy₂extCont : Continuous y₂ext := by
    exact hy₂c.comp_continuous hclampCont hclampMem
  let arg₂ext : ℝ → ℂ × ℂ := fun s => ((max 0 (min 1 s) : ℝ), y₂ext s)
  have harg₂extCont : Continuous arg₂ext := by
    exact (Complex.continuous_ofReal.comp hclampCont).prodMk hy₂extCont
  have harg₂extMem (s : ℝ) : arg₂ext s ∈
      layerTimeRoom (2 * N.timeRadius) ×ˢ Metric.ball (S.base.stateCenter : ℂ)
        (2 * N.stateRadius) := by
    have hs := hclampMem s
    have htime : (arg₂ext s).1 ∈ layerTimeRoom (2 * N.timeRadius) := by
      refine ⟨max 0 (min 1 s), hs, ?_⟩
      change ‖((max 0 (min 1 s) : ℝ) : ℂ) - ((max 0 (min 1 s) : ℝ) : ℂ)‖ <
        2 * N.timeRadius
      simpa using htimePos
    have hstate : (arg₂ext s).2 ∈ Metric.ball (S.base.stateCenter : ℂ)
        (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (hstates₂ _ hs) (by nlinarith [N.state_positive])
    exact ⟨htime, hstate⟩
  have hfield₂cont : ContinuousOn fieldJ' (layerTimeRoom (2 * N.timeRadius) ×ˢ
      Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius)) := by
    simpa [fieldJ'] using hDriftJ'.1.continuousOn
  have hgExtCont : Continuous (fun s : ℝ => Q * fieldJ' (arg₂ext s)) := by
    exact continuous_const.mul (hfield₂cont.comp_continuous harg₂extCont harg₂extMem)
  let gExt : ℝ → ℂ := fun s => Q * fieldJ' (arg₂ext s)
  let z : ℝ → ℂ := fun s => u₂ + ∫ σ in (0 : ℝ)..s, gExt σ
  have hzDeriv (s : ℝ) : HasDerivAt z (gExt s) s := by
    have hder := intervalIntegral.integral_hasDerivAt_right
      (a := (0 : ℝ)) (b := s) (hgExtCont.intervalIntegrable 0 s)
      hgExtCont.aestronglyMeasurable.stronglyMeasurableAtFilter hgExtCont.continuousAt
    have heq : z = fun t => (∫ σ in (0 : ℝ)..t, gExt σ) + u₂ := by
      funext t
      dsimp [z]
      exact add_comm _ _
    rw [heq]
    exact hder.add_const u₂
  have hzPath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : z s = y₂ s := by
    have heqInt :
        ∫ σ in (0 : ℝ)..s, gExt σ =
          ∫ σ in (0 : ℝ)..s,
            Q * chargeDrift N K J' w ((σ : ℂ), y₂ σ, η) ζ h := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      have hσIcc : σ ∈ Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hs.1] at hσ
        exact ⟨hσ.1, le_trans hσ.2 hs.2⟩
      have hcl := hclampId hσIcc
      change Q * chargeDrift N K J' w
          (((max 0 (min 1 σ) : ℝ) : ℂ), y₂ (max 0 (min 1 σ)), η) ζ h =
        Q * chargeDrift N K J' w ((σ : ℂ), y₂ σ, η) ζ h
      rw [hcl]
    rw [show z s = u₂ + ∫ σ in (0 : ℝ)..s, gExt σ by rfl, heqInt]
    exact (hpath₂ s hs).symm
  let Fpath : ℝ → ℂ := F
  have hz : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (G s (z s) - Fpath s) s := by
    intro s hs
    have hvalue : G s (z s) - Fpath s = gExt s := by
      rw [hzPath s hs]
      have hcl := hclampId hs
      simp only [G, Fpath, F, gExt, fieldJ', arg₂ext, y₂ext, hcl]
      ring
    rw [hvalue]
    exact hzDeriv s
  have hLbar0 : 0 ≤ Lbar := by
    dsimp [Lbar]
    positivity
  have hL : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖G s (y₁ s) - G s (z s)‖ ≤ Lbar * ‖y₁ s - z s‖ := by
    intro s hs
    have hsRoom : (s : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
      ⟨s, hs, by simpa using htimePos⟩
    have hy₁ball : y₁ s ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (hstates₁ s hs) (by nlinarith [N.state_positive])
    have hzstate : ‖z s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
      rw [hzPath s hs]
      exact hstates₂ s hs
    have hzball : z s ∈ Metric.ball (S.base.stateCenter : ℂ) (2 * N.stateRadius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hzstate (by nlinarith [N.state_positive])
    have hlocal := hDriftJ.2.2 (s : ℂ) hsRoom (y₁ s) hy₁ball (z s) hzball
    calc
      ‖G s (y₁ s) - G s (z s)‖ =
          ‖Q‖ * ‖chargeDrift N K J w ((s : ℂ), y₁ s, η) ζ h -
            chargeDrift N K J w ((s : ℂ), z s, η) ζ h‖ := by
          dsimp [G]
          rw [← mul_sub, norm_mul]
      _ ≤ ‖Q‖ * (L * ‖y₁ s - z s‖) :=
        mul_le_mul_of_nonneg_left hlocal (norm_nonneg Q)
      _ ≤ ‖Q‖ * (L₀ * ‖y₁ s - z s‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
          (norm_nonneg Q)
      _ = Lbar * ‖y₁ s - z s‖ := by ring
  have hLc : ContinuousOn (fun _ : ℝ => Lbar) (Icc (0 : ℝ) 1) := continuousOn_const
  have hLzero : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Lbar := by
    intro s hs
    exact hLbar0
  have hQL : ‖Q‖ * L₀ ≤ 1 / 2 := by
    have hden : 0 < 2 * (L₀ + 1) := by positivity
    have hprod : ‖Q‖ * (2 * (L₀ + 1)) ≤ 1 := (le_div_iff₀ hden).mp hρL
    have hmul : ‖Q‖ * L₀ ≤ ‖Q‖ * (L₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg Q)
    nlinarith [hprod, hmul]
  have hΛ : ∫ s in (0 : ℝ)..1, Lbar ≤ 1 / 2 := by
    have heq : (∫ s in (0 : ℝ)..1, Lbar) = Lbar := by simp
    rw [heq]
    exact hQfactor
  have hpathEnd : ‖y₁ 1 - y₂ 1‖ ≤ P * t := by
    have hGronwall := volterra_gronwall_approx
      (G := G) (y := y₁) (z := z) (F := Fpath) (L := fun _ => Lbar)
      (ε := eps) (Λ := 1 / 2) hy hyc hz hF hL hLc hLzero hΛ
    have hzOne := hzPath 1 (by norm_num)
    have hinit : ‖y₁ 0 - z 0‖ ≤ 2 * CT * t := by
      rw [hstart₁, hzPath 0 (by norm_num), hy₂₀]
      exact hinputDiff
    have hFsize : eps ≤ ρ * CD * t := by
      dsimp [eps, t]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_of_lt hpQ) hCD) (pow_nonneg (norm_nonneg _) _)
    have hsum : ‖y₁ 0 - z 0‖ + eps ≤ (2 * CT + ρ * CD) * t := by
      calc
        ‖y₁ 0 - z 0‖ + eps ≤ 2 * CT * t + ρ * CD * t := add_le_add hinit hFsize
        _ = (2 * CT + ρ * CD) * t := by ring
    calc
      ‖y₁ 1 - y₂ 1‖ = ‖y₁ 1 - z 1‖ := by rw [hzOne]
      _ ≤ (‖y₁ 0 - z 0‖ + eps) * Real.exp (1 / 2) := hGronwall
      _ ≤ ((2 * CT + ρ * CD) * t) * Real.exp (1 / 2) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)
      _ = P * t := by dsimp [P]; ring
  have hTlipOut := (hEndpoint J w ζ h 1 (y₁ 1) (y₂ 1)
    ⟨hwL, hwR, hwinput, hwη⟩ hζT hsmallJprod hs₁ hy₁₁ball hy₂₁ball
    (layerEndpointLeft S w ζ) hRleft).2
  have hTtailOut := hTtail 1 hs₁ (y₂ 1) hy₂₁state (layerEndpointLeft S w ζ) hRleft
  have hTout₁ := (hEndpoint J w ζ h 1 (y₁ 1) (y₁ 1)
    ⟨hwL, hwR, hwinput, hwη⟩ hζT hsmallJprod hs₁ hy₁₁ball hy₁₁ball
    (layerEndpointLeft S w ζ) hRleft).1
  have hTout₂ := (hEndpoint J' w ζ h 1 (y₂ 1) (y₂ 1)
    ⟨hwL, hwR, hwinput, hwη⟩ hζT hsmallTprod hs₁ hy₂₁ball hy₂₁ball
    (layerEndpointLeft S w ζ) hRleft).1
  let v₁ : ℂ := y₁ 1 + chargeTransform N K J ((1 : ℂ), y₁ 1, η)
    (layerEndpointLeft S w ζ) h
  let v₂ : ℂ := y₂ 1 + chargeTransform N K J' ((1 : ℂ), y₂ 1, η)
    (layerEndpointLeft S w ζ) h
  have hNsmall : N.stateRadius < R.stateRadius / 8 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
    nlinarith [N.state_inside]
  have hsumState : N.stateRadius + N.stateRadius / 16 ≤ R.stateRadius / 2 := by
    have hstrict : N.stateRadius + N.stateRadius / 16 < R.stateRadius / 2 := by
      calc
        N.stateRadius + N.stateRadius / 16 = (17 / 16) * N.stateRadius := by ring
        _ < (17 / 16) * (R.stateRadius / 8) :=
          mul_lt_mul_of_pos_left hNsmall (by norm_num)
        _ = (17 / 128) * R.stateRadius := by ring
        _ ≤ R.stateRadius / 2 := by
          calc
            (17 / 128 : ℝ) * R.stateRadius ≤ (1 / 2 : ℝ) * R.stateRadius :=
              mul_le_mul_of_nonneg_right (by norm_num : (17 : ℝ) / 128 ≤ 1 / 2)
                R.state_positive.le
            _ = R.stateRadius / 2 := by ring
    exact le_of_lt hstrict
  have hv₁state : ‖v₁ - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := by
    have heq : v₁ - (S.base.stateCenter : ℂ) =
        (y₁ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h := by
      dsimp [v₁]
      ring
    rw [heq]
    calc
      ‖(y₁ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h‖ ≤
          ‖y₁ 1 - (S.base.stateCenter : ℂ)‖ +
            ‖chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h‖ := norm_add_le _ _
      _ ≤ N.stateRadius + N.stateRadius / 16 := add_le_add hy₁₁state hTout₁
      _ ≤ R.stateRadius / 2 := hsumState
  have hv₂state : ‖v₂ - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2 := by
    have heq : v₂ - (S.base.stateCenter : ℂ) =
        (y₂ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h := by
      dsimp [v₂]
      ring
    rw [heq]
    calc
      ‖(y₂ 1 - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ ≤
          ‖y₂ 1 - (S.base.stateCenter : ℂ)‖ +
            ‖chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ := norm_add_le _ _
      _ ≤ N.stateRadius + N.stateRadius / 16 := add_le_add hy₂₁state hTout₂
      _ ≤ R.stateRadius / 2 := hsumState
  have hparamR : ‖η - complexify S.base.parameterCenter‖ ≤ R.parameterRadius / 2 := by
    have hroom : 16 * B.parameterRadius < R.parameterRadius := by
      have hle : min S.base.parameterRadius (min R.parameterRadius N.parameterRadius) ≤
          R.parameterRadius := (min_le_right _ _).trans (min_le_left _ _)
      exact lt_of_lt_of_le B.parameter_room hle
    exact le_of_lt (lt_of_lt_of_le hwη (by nlinarith [B.parameter_positive]))
  have hflowOut := hFlow η hparamR v₁ v₂ hv₁state hv₂state
  have hvDiff : ‖v₁ - v₂‖ ≤ (3 / 2 * P + CT) * t := by
    have hsplit : v₁ - v₂ =
        (y₁ 1 - y₂ 1) +
          (chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) := by
      dsimp [v₁, v₂]
      ring
    have hTdiff :
        ‖chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
          chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ ≤
          ‖y₁ 1 - y₂ 1‖ / 2 + CT * t := by
      have hsplitT :
          chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h =
          (chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) +
          (chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) := by ring
      rw [hsplitT]
      calc
        ‖(chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h) +
          (chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)‖ ≤
            ‖chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
              chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ +
            ‖chargeTransform N K J ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h -
              chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ := norm_add_le _ _
        _ ≤ ‖y₁ 1 - y₂ 1‖ / 2 + CT * t :=
          add_le_add hTlipOut hTtailOut
    calc
      ‖v₁ - v₂‖ = ‖(y₁ 1 - y₂ 1) +
          (chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h)‖ := by rw [hsplit]
      _ ≤ ‖y₁ 1 - y₂ 1‖ +
          ‖chargeTransform N K J ((1 : ℂ), y₁ 1, η) (layerEndpointLeft S w ζ) h -
            chargeTransform N K J' ((1 : ℂ), y₂ 1, η) (layerEndpointLeft S w ζ) h‖ := norm_add_le _ _
      _ ≤ ‖y₁ 1 - y₂ 1‖ +
          (‖y₁ 1 - y₂ 1‖ / 2 + CT * t) :=
        add_le_add le_rfl hTdiff
      _ = (3 / 2) * ‖y₁ 1 - y₂ 1‖ + CT * t := by ring
      _ ≤ (3 / 2) * (P * t) + CT * t :=
        add_le_add (mul_le_mul_of_nonneg_left hpathEnd (by norm_num)) le_rfl
      _ = (3 / 2 * P + CT) * t := by ring
  calc
    ‖R.flow ((1 : ℂ), v₁, η) - R.flow ((1 : ℂ), v₂, η)‖ ≤ Lf * ‖v₁ - v₂‖ := hflowOut
    _ ≤ Lf * ((3 / 2 * P + CT) * t) := mul_le_mul_of_nonneg_left hvDiff hLf
    _ = C * t := by dsimp [C]; ring

end Hilbert16.OneRateLayers
