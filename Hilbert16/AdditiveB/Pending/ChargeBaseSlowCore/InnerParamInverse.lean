import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Arguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerFamily
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.InnerParam
import Hilbert16.Blueprint.Controls
/-! # Inner factors of the inverse of a small perturbation of the identity -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom SlowChargeInner SlowChargeInnerLink InnerValid chargeArguments)
open scoped BigOperators Topology
open Classical


private theorem invFderivSlice {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (H : Z × ℂ → ℂ) (z : Z) (u : ℂ) (hH : DifferentiableAt ℂ H (z, u)) (du : ℂ) :
    fderiv ℂ H (z, u) (0, du) = deriv (fun w : ℂ => H (z, w)) u * du := by
  have hι : HasFDerivAt (fun w : ℂ => (z, w))
      ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ)) u :=
    (hasFDerivAt_const z u).prodMk (hasFDerivAt_id u)
  have hcomp : HasFDerivAt (fun w : ℂ => H (z, w))
      ((fderiv ℂ H (z, u)).comp ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ))) u :=
    hH.hasFDerivAt.comp u hι
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => H (z, w)) u := hcomp.differentiableAt
  have heq := hcomp.unique hdiff.hasDerivAt.hasFDerivAt
  have heq_app : ((fderiv ℂ H (z, u)).comp ((0 : ℂ →L[ℂ] Z).prod (ContinuousLinearMap.id ℂ ℂ))) du =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w : ℂ => H (z, w)) u)) du := by
    rw [heq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at heq_app
  rw [heq_app, mul_comm]

private def invSliceEquiv (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : Z × ℂ →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ u : ℂ, L (0, u) = c * u) :
    (Z × ℂ) ≃L[ℂ] (Z × ℂ) := by
  let F : (Z × ℂ) →L[ℂ] (Z × ℂ) := (ContinuousLinearMap.fst ℂ Z ℂ).prod L
  let L_inv : (Z × ℂ) →L[ℂ] ℂ :=
    c⁻¹ • (ContinuousLinearMap.snd ℂ Z ℂ - L.comp ((ContinuousLinearMap.fst ℂ Z ℂ).prod 0))
  let G : (Z × ℂ) →L[ℂ] (Z × ℂ) := (ContinuousLinearMap.fst ℂ Z ℂ).prod L_inv
  have h_add : ∀ (p : Z × ℂ), (p.1, (0 : ℂ)) + (0, p.2) = p := by
    intro p
    ext <;> simp
  have hL_split : ∀ (p : Z × ℂ), L p = L (p.1, 0) + c * p.2 := by
    intro p
    have h1 : L p = L ((p.1, (0 : ℂ)) + (0, p.2)) := by rw [h_add]
    rw [h1, map_add, hslice]
  have hL_inv_apply : ∀ (q : Z × ℂ), L_inv q = c⁻¹ * (q.2 - L (q.1, 0)) := by
    intro q
    change (c⁻¹ • (ContinuousLinearMap.snd ℂ Z ℂ - L.comp ((ContinuousLinearMap.fst ℂ Z ℂ).prod 0))) q =
      c⁻¹ * (q.2 - L (q.1, 0))
    rw [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  have hleft : Function.LeftInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L_inv (p.1, L p) = p.2
      rw [hL_inv_apply (p.1, L p), hL_split p]
      have : L (p.1, 0) + c * p.2 - L (p.1, 0) = c * p.2 := by ring
      rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hright : Function.RightInverse G F := by
    intro p
    apply Prod.ext
    · rfl
    · change L (p.1, L_inv p) = p.2
      rw [hL_inv_apply p]
      rw [hL_split (p.1, c⁻¹ * (p.2 - L (p.1, 0)))]
      have : c * (c⁻¹ * (p.2 - L (p.1, 0))) = (c * c⁻¹) * (p.2 - L (p.1, 0)) := by ring
      rw [this, mul_inv_cancel₀ hc, one_mul]
      ring
  exact ContinuousLinearEquiv.equivOfInverse F G hleft hright

private theorem invAnalyticInverse {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E → F) (c : E) (hf : AnalyticAt 𝕜 f c)
    (i : E ≃L[𝕜] F) (hi : fderiv 𝕜 f c = i.toContinuousLinearMap) :
    ∃ g : F → E, AnalyticAt 𝕜 g (f c) ∧ g (f c) = c ∧
      (∀ᶠ x in nhds c, g (f x) = x) ∧ (∀ᶠ y in nhds (f c), f (g y) = y) := by
  have hd : HasStrictFDerivAt f i.toContinuousLinearMap c := by
    rw [← hi]
    exact hf.hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph f
  have hc : c ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hf
  have hcoeff : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm i.toContinuousLinearMap := by
    apply (continuousMultilinearCurryFin1 𝕜 E F).injective
    rw [(continuousMultilinearCurryFin1 𝕜 E F).apply_symm_apply]
    exact hp.fderiv_eq.symm.trans hi
  have hg : AnalyticAt 𝕜 R.symm (f c) :=
    (R.hasFPowerSeriesAt_symm hc hp hcoeff).analyticAt
  refine ⟨R.symm, hg, ?_, ?_, ?_⟩
  · exact R.left_inv hc
  · exact R.eventually_left_inverse hc
  · exact R.eventually_right_inverse' hc

private theorem isOpen_additiveInnerRoom (θ α : ℝ) (upper : Bool) :
    IsOpen (additiveInnerRoom θ α upper) := by
  have h1 : IsOpen {q : ℂ | θ < q.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(α * q.re) < (if upper then q.im else -q.im)} := by
    cases upper
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  have heq : additiveInnerRoom θ α upper =
      {q : ℂ | θ < q.re} ∩ {q : ℂ | -(α * q.re) < (if upper then q.im else -q.im)} := by
    ext q
    simp [additiveInnerRoom]
  rw [heq]
  exact h1.inter h2

private def paramDom {a : ℕ} (θ₀ α₀ : ℝ) (upper : Bool) (d : ℕ) (r R : ℝ)
    (room : Set (ComplexSpace a)) : Set (ℂ × ℂ × ComplexSpace a) :=
  {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
    p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖}

private theorem isOpen_paramDom {a : ℕ} (θ₀ α₀ : ℝ) (upper : Bool) (d : ℕ) (r R : ℝ)
    {room : Set (ComplexSpace a)} (hroom : IsOpen room) : IsOpen (paramDom θ₀ α₀ upper d r R room) := by
  have h1 : IsOpen {p : ℂ × ℂ × ComplexSpace a | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} :=
    (isOpen_additiveInnerRoom θ₀ α₀ upper).preimage continuous_fst
  have h2 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.1‖ < 2 * R} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h3 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.2.1‖ < 2 * r} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h4 : IsOpen {p : ℂ × ℂ × ComplexSpace a | p.2.2 ∈ room} :=
    hroom.preimage (continuous_snd.comp continuous_snd)
  have hcontL : Continuous fun p : ℂ × ℂ × ComplexSpace a => ‖p.2.1‖ ^ d * R :=
    ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow d).mul continuous_const
  have hcontR : Continuous fun p : ℂ × ℂ × ComplexSpace a => (128 : ℝ) * ‖p.1‖ :=
    continuous_const.mul (continuous_norm.comp continuous_fst)
  have h5 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} :=
    isOpen_lt hcontL hcontR
  have heq : paramDom θ₀ α₀ upper d r R room =
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper} ∩ ({p | ‖p.1‖ < 2 * R} ∩
        ({p | ‖p.2.1‖ < 2 * r} ∩ ({p | p.2.2 ∈ room} ∩ {p | ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖}))) := by
    ext p
    simp [paramDom]
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private theorem state_deriv_le {f : ℂ → ℂ} {c : ℂ} {ρ R M : ℝ} (hR : 0 < R)
    (hd : ∀ z, ‖z - c‖ < ρ → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z - c‖ < ρ → ‖f z‖ ≤ M) {u : ℂ} (hu : ‖u - c‖ + R < ρ) :
    ‖deriv f u‖ ≤ M / R := by
  have hnear : ∀ z, ‖z - u‖ ≤ R → ‖z - c‖ < ρ := by
    intro z hz
    have hsum : ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := by
      have hrw : z - c = (z - u) + (u - c) := by ring
      rw [hrw]
      exact norm_add_le _ _
    linarith
  have hcl : closure (ball u R) ⊆ {z | ‖z - c‖ < ρ} := by
    intro z hz
    have hz' : ‖z - u‖ ≤ R := by
      have h2 : z ∈ closedBall u R := closure_ball_subset_closedBall hz
      rw [mem_closedBall, dist_eq_norm] at h2
      exact h2
    exact hnear z hz'
  have hdOn : DifferentiableOn ℂ f {z | ‖z - c‖ < ρ} :=
    fun z hz => (hd z hz).differentiableWithinAt
  have hDC : DiffContOnCl ℂ f (ball u R) := (hdOn.mono hcl).diffContOnCl
  have hsph : ∀ z ∈ sphere u R, ‖f z‖ ≤ M := by
    intro z hz
    have hz' : ‖z - u‖ = R := by
      rw [mem_sphere, dist_eq_norm] at hz
      exact hz
    exact hM z (hnear z hz'.le)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hDC hsph

private theorem state_lip {f : ℂ → ℂ} {c : ℂ} {ρ R M C : ℝ} (hR : 0 < R) (hρR : R < ρ)
    (hC : M / R ≤ C)
    (hd : ∀ z, ‖z - c‖ < ρ → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z - c‖ < ρ → ‖f z‖ ≤ M)
    {u v : ℂ} (hu : ‖u - c‖ < ρ - R) (hv : ‖v - c‖ < ρ - R) :
    ‖f u - f v‖ ≤ C * ‖u - v‖ := by
  have hdiff : ∀ x ∈ ball c (ρ - R), DifferentiableAt ℂ f x := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact hd x (by linarith)
  have hbound : ∀ x ∈ ball c (ρ - R), ‖deriv f x‖ ≤ C := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact (state_deriv_le hR hd hM (u := x) (by linarith)).trans hC
  have hu' : u ∈ ball c (ρ - R) := by rw [mem_ball, dist_eq_norm]; exact hu
  have hv' : v ∈ ball c (ρ - R) := by rw [mem_ball, dist_eq_norm]; exact hv
  simpa [norm_sub_rev] using
    (convex_ball c (ρ - R)).norm_image_sub_le_of_norm_deriv_le hdiff hbound hv' hu'

private def stateInv (c : ℂ) (ρ : ℝ) (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  if h : ∃ u : ℂ, ‖u - c‖ ≤ ρ / 4 ∧ u + f u = v then Classical.choose h else c

private theorem stateInv_spec {c v : ℂ} {ρ : ℝ} {f : ℂ → ℂ}
    (h : ∃ u : ℂ, ‖u - c‖ ≤ ρ / 4 ∧ u + f u = v) :
    ‖stateInv c ρ f v - c‖ ≤ ρ / 4 ∧ stateInv c ρ f v + f (stateInv c ρ f v) = v := by
  unfold stateInv
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem geomIco_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (J : ℕ) :
    ∑ k ∈ Finset.Ico 1 J, q ^ k ≤ 2 * q := by
  have key : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 (m + 1), q ^ k ≤ 2 * q - 2 * q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hp : q ^ (m + 1 + 1) ≤ q ^ (m + 1) / 2 := by
        rw [pow_succ q (m + 1)]
        nlinarith [pow_nonneg hq0 (m + 1)]
      linarith
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    rw [Finset.Ico_eq_empty_of_le (by omega : (0 : ℕ) ≤ 1), Finset.sum_empty]
    linarith
  · have h := key (J - 1)
    rw [show J - 1 + 1 = J by omega] at h
    linarith [pow_nonneg hq0 J]

private theorem succPow_le_exp_factorial (j : ℕ) :
    ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hx : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := Real.pow_div_factorial_le_exp ((j + 1 : ℕ) : ℝ) hx (j + 1)
  rw [← Real.exp_one_pow] at h
  have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at h
  have h2 : ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ j ≤
      ((j : ℝ) + 1) * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) := by
    calc ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ j = ((j : ℝ) + 1) ^ (j + 1) := by ring
      _ ≤ Real.exp 1 ^ (j + 1) * (((j : ℝ) + 1) * (j.factorial : ℝ)) := h
      _ = ((j : ℝ) + 1) * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) := by ring
  exact le_of_mul_le_mul_left h2 hpos

open Filter Topology in
private theorem iteratedDeriv_vanish {f : ℂ → ℂ} {R δ K : ℝ} {M : ℕ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hK : ∀ z : ℂ, ‖z‖ < δ → ‖f z‖ ≤ K * ‖z‖ ^ M) {k : ℕ} (hk : k < M) :
    iteratedDeriv k f 0 = 0 := by
  have hbound : ∀ r : ℝ, 0 < r → r < δ →
      ‖iteratedDeriv k f 0‖ ≤ (k.factorial : ℝ) * K * r ^ (M - k) := by
    intro r hr hrδ
    have hrR : r < R := lt_of_lt_of_le hrδ hδR
    have hDC : DiffContOnCl ℂ f (Metric.ball 0 r) := by
      refine ⟨hd.mono (Metric.ball_subset_ball hrR.le), ?_⟩
      exact (hd.mono (fun w hw => Metric.closedBall_subset_ball hrR
        (Metric.closure_ball_subset_closedBall hw))).continuousOn
    have hC : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ K * r ^ M := by
      intro z hz
      have hzn : ‖z‖ = r := by simpa using hz
      have h1 := hK z (by rw [hzn]; exact hrδ)
      rw [hzn] at h1
      exact h1
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hDC hC
    have hpow : r ^ M / r ^ k = r ^ (M - k) := by
      rw [pow_sub₀ _ hr.ne' hk.le, div_eq_mul_inv]
    have he : (k.factorial : ℝ) * (K * r ^ M) / r ^ k =
        (k.factorial : ℝ) * K * r ^ (M - k) := by
      rw [← hpow]
      ring
    rw [he] at h2
    exact h2
  have hlim : Filter.Tendsto (fun r : ℝ => (k.factorial : ℝ) * K * r ^ (M - k))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun r : ℝ => (k.factorial : ℝ) * K * r ^ (M - k)) := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hMk : M - k ≠ 0 := by omega
    simpa [zero_pow hMk] using h0
  have hnorm : ‖iteratedDeriv k f 0‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact hbound r hr.1 hr.2
  exact norm_le_zero_iff.mp hnorm

open Metric Finset in
private theorem taylorTail_le {f : ℂ → ℂ} {R r M : ℝ} {z : ℂ} {J : ℕ}
    (hr : 0 < r) (hrR : r < R) (hd : DifferentiableOn ℂ f (ball 0 R)) (hM : 0 ≤ M)
    (hC : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ M) (hz : ‖z‖ ≤ r / 2) :
    ‖f z - ∑ k ∈ range J, (k.factorial : ℂ)⁻¹ * z ^ k * iteratedDeriv k f 0‖ ≤
      2 * M * (‖z‖ / r) ^ J := by
  have hDC : DiffContOnCl ℂ f (ball 0 r) := by
    refine ⟨hd.mono (ball_subset_ball hrR.le), ?_⟩
    exact (hd.mono (fun w hw => closedBall_subset_ball hrR
      (Metric.closure_ball_subset_closedBall hw))).continuousOn
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hd hzR
  have hs' : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * z ^ n * iteratedDeriv n f 0) (f z) := by
    convert hs using 1
    funext n
    simp only [smul_eq_mul, sub_zero]
    ring
  have hs2 := (hasSum_nat_add_iff' J).mpr hs'
  set q : ℝ := ‖z‖ / r with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg z) hr.le
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hr]
    linarith
  have hterm : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * z ^ n * iteratedDeriv n f 0‖ ≤ M * q ^ n := by
    intro n
    have hx := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDC hC
    have hfac0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hr0 : r ≠ 0 := hr.ne'
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hq, div_pow]
    calc (n.factorial : ℝ)⁻¹ * ‖z‖ ^ n * ‖iteratedDeriv n f 0‖
        ≤ (n.factorial : ℝ)⁻¹ * ‖z‖ ^ n * ((n.factorial : ℝ) * M / r ^ n) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = M * (‖z‖ ^ n / r ^ n) := by field_simp
  have hgeom : HasSum (fun n : ℕ => M * q ^ J * q ^ n) (M * q ^ J * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hbd : ‖∑' n : ℕ, (((n + J).factorial : ℂ))⁻¹ * z ^ (n + J) * iteratedDeriv (n + J) f 0‖
      ≤ M * q ^ J * (1 - q)⁻¹ := by
    apply tsum_of_norm_bounded hgeom
    intro n
    calc _ ≤ M * q ^ (n + J) := hterm (n + J)
      _ = M * q ^ J * q ^ n := by rw [pow_add]; ring
  have key : f z - ∑ k ∈ range J, (k.factorial : ℂ)⁻¹ * z ^ k * iteratedDeriv k f 0 =
      ∑' n : ℕ, (((n + J).factorial : ℂ))⁻¹ * z ^ (n + J) * iteratedDeriv (n + J) f 0 :=
    hs2.tsum_eq.symm
  rw [key]
  have h12 : (1 - q)⁻¹ ≤ 2 := by
    have hpos : 0 < 1 - q := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  calc _ ≤ M * q ^ J * (1 - q)⁻¹ := hbd
    _ ≤ M * q ^ J * 2 := mul_le_mul_of_nonneg_left h12 (mul_nonneg hM (pow_nonneg hq0 J))
    _ = 2 * M * q ^ J := by ring

open Filter Topology in
private theorem analytic_iteratedDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [CompleteSpace P] (Ω : Set (ℂ × P)) (hΩ : IsOpen Ω) (k : ℕ) :
    ∀ (H : ℂ × P → ℂ), AnalyticOnNhd ℂ H Ω → ∀ p₀ : P, ((0 : ℂ), p₀) ∈ Ω →
      AnalyticAt ℂ (fun p : P => iteratedDeriv k (fun s : ℂ => H (s, p)) 0) p₀ := by
  induction k with
  | zero =>
    intro H hH p₀ hp₀
    have h1 : AnalyticAt ℂ (fun p : P => ((0 : ℂ), p)) p₀ :=
      analyticAt_const.prod analyticAt_id
    have key : (fun p : P => iteratedDeriv 0 (fun s : ℂ => H (s, p)) 0) =
        fun p : P => H ((0 : ℂ), p) := by
      funext p
      simp
    rw [key]
    exact (hH _ hp₀).comp h1
  | succ k ih =>
    intro H hH p₀ hp₀
    have hDa : AnalyticOnNhd ℂ (fun q : ℂ × P => fderiv ℂ H q (1, 0)) Ω :=
      (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : P))).comp_analyticOnNhd hH.fderiv
    have hopen : ∀ᶠ p in nhds p₀, ((0 : ℂ), p) ∈ Ω :=
      (hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp₀
    have hev : (fun p : P => iteratedDeriv k (fun s : ℂ => fderiv ℂ H (s, p) (1, 0)) 0) =ᶠ[nhds p₀]
        (fun p : P => iteratedDeriv (k + 1) (fun s : ℂ => H (s, p)) 0) := by
      filter_upwards [hopen] with p hp
      have hd : deriv (fun s : ℂ => H (s, p)) =ᶠ[nhds (0 : ℂ)]
          (fun s : ℂ => fderiv ℂ H (s, p) (1, 0)) := by
        have hs : ∀ᶠ s in nhds (0 : ℂ), (s, p) ∈ Ω :=
          (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
        filter_upwards [hs] with s hs
        have hH' : HasFDerivAt H (fderiv ℂ H (s, p)) (s, p) :=
          (hH (s, p) hs).differentiableAt.hasFDerivAt
        have hl : HasDerivAt (fun s : ℂ => ((s, p) : ℂ × P)) ((1 : ℂ), (0 : P)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
        exact (hH'.comp_hasDerivAt s hl).deriv
      rw [iteratedDeriv_succ']
      exact (hd.iteratedDeriv k).self_of_nhds.symm
    exact (ih _ hDa p₀ hp₀).congr hev

private theorem exists_quarter {f : ℂ → ℂ} {c v : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖f u‖ ≤ M)
    (hlip : ∀ u w, ‖u - c‖ ≤ ρ / 4 → ‖w - c‖ ≤ ρ / 4 → ‖f u - f w‖ ≤ (1 / 4) * ‖u - w‖)
    (hv : ‖v - c‖ + M ≤ ρ / 4) :
    ∃ u, ‖u - c‖ ≤ ρ / 4 ∧ u + f u = v := by
  let K := closedBall c (ρ / 4)
  have hmaps : MapsTo (fun u : ℂ => v - f u) K K := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall, dist_eq_norm]
    have hb := hM u hu
    calc ‖v - f u - c‖ ≤ ‖v - c‖ + ‖f u‖ := by
          have hrw : v - f u - c = (v - c) - f u := by ring
          rw [hrw]
          exact norm_sub_le _ _
      _ ≤ ρ / 4 - M + M := by linarith [hv, hb]
      _ = ρ / 4 := by ring
  have hlip' : ∀ u ∈ K, ∀ w ∈ K, ‖(v - f u) - (v - f w)‖ ≤ (1 / 4) * ‖u - w‖ := by
    intro u hu w hw
    rw [mem_closedBall, dist_eq_norm] at hu hw
    have e : (v - f u) - (v - f w) = f w - f u := by ring
    rw [e]
    simpa [norm_sub_rev] using hlip w u hw hu
  have hsc : IsComplete K := isClosed_closedBall.isComplete
  have hcontr : ContractingWith (1 / 4 : NNReal) (hmaps.restrict _ _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := hlip' x.1 x.2 y.1 y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm]
    have hc : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [hc]
    exact h
  have h0 : c ∈ K := by
    rw [mem_closedBall, dist_self]
    linarith
  obtain ⟨y, hyS, hyfix, -, -⟩ := hcontr.exists_fixedPoint' hsc hmaps h0 (edist_ne_top _ _)
  rw [mem_closedBall, dist_eq_norm] at hyS
  refine ⟨y, hyS, ?_⟩
  have hyeq : v - f y = y := hyfix
  linear_combination -hyeq

private theorem unique_quarter {f : ℂ → ℂ} {c u w v : ℂ} {ρ : ℝ}
    (hlip : ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 → ‖f a - f b‖ ≤ (1 / 4) * ‖a - b‖)
    (hu : ‖u - c‖ ≤ ρ / 4) (hw : ‖w - c‖ ≤ ρ / 4)
    (hu_eq : u + f u = v) (hw_eq : w + f w = v) : u = w := by
  have hdiff : u - w = f w - f u := by linear_combination hu_eq - hw_eq
  have h2 : ‖u - w‖ ≤ (1 / 4) * ‖u - w‖ := by
    calc ‖u - w‖ = ‖f w - f u‖ := by rw [hdiff, norm_sub_rev]
      _ ≤ (1 / 4) * ‖u - w‖ := by simpa [norm_sub_rev] using hlip u w hu hw
  have h3 : (3 / 4 : ℝ) * ‖u - w‖ ≤ 0 := by linarith
  have hzero : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem dist_quarter {f g : ℂ → ℂ} {c u w v : ℂ} {ρ : ℝ}
    (hlip : ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 → ‖f a - f b‖ ≤ (1 / 4) * ‖a - b‖)
    (hu : ‖u - c‖ ≤ ρ / 4) (hw : ‖w - c‖ ≤ ρ / 4)
    (hu_eq : u + f u = v) (hw_eq : w + g w = v) :
    ‖u - w‖ ≤ (4 / 3) * ‖f w - g w‖ := by
  have hdiff : u - w = (g w - f w) + (f w - f u) := by linear_combination hu_eq - hw_eq
  have h1 : ‖u - w‖ ≤ ‖f w - g w‖ + (1 / 4) * ‖u - w‖ := by
    calc ‖u - w‖ = ‖(g w - f w) + (f w - f u)‖ := by rw [hdiff]
      _ ≤ ‖g w - f w‖ + ‖f w - f u‖ := norm_add_le _ _
      _ ≤ ‖g w - f w‖ + (1 / 4) * ‖w - u‖ := add_le_add_right (hlip w u hw hu) _
      _ = ‖f w - g w‖ + (1 / 4) * ‖u - w‖ := by
          rw [show ‖g w - f w‖ = ‖f w - g w‖ from norm_sub_rev (g w) (f w),
            show ‖w - u‖ = ‖u - w‖ from norm_sub_rev w u]
  linarith

private theorem close_quarter {f : ℂ → ℂ} {c v : ℂ} {ρ M : ℝ}
    (hM : ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖f u‖ ≤ M) (hv : ‖v - c‖ ≤ ρ / 16)
    (h : ∃ u, ‖u - c‖ ≤ ρ / 4 ∧ u + f u = v) :
    ‖stateInv c ρ f v - c‖ ≤ ρ / 16 + M := by
  obtain ⟨hn, heq⟩ := stateInv_spec h
  have hrw : stateInv c ρ f v - c = (v - c) - f (stateInv c ρ f v) := by
    linear_combination heq
  calc ‖stateInv c ρ f v - c‖ = ‖(v - c) - f (stateInv c ρ f v)‖ := by rw [hrw]
    _ ≤ ‖v - c‖ + ‖f (stateInv c ρ f v)‖ := norm_sub_le _ _
    _ ≤ ρ / 16 + M := add_le_add hv (hM _ hn)

private theorem small_lip {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ z, ‖z - c‖ < ρ → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z - c‖ < ρ → ‖f z‖ ≤ ρ / 8)
    {u v : ℂ} (hu : ‖u - c‖ ≤ ρ / 4) (hv : ‖v - c‖ ≤ ρ / 4) :
    ‖f u - f v‖ ≤ (1 / 4) * ‖u - v‖ := by
  have hR : 0 < 3 * ρ / 5 := by positivity
  have hρR : 3 * ρ / 5 < ρ := by linarith
  have hC : (ρ / 8) / (3 * ρ / 5) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hu' : ‖u - c‖ < ρ - 3 * ρ / 5 := by linarith
  have hv' : ‖v - c‖ < ρ - 3 * ρ / 5 := by linarith
  exact state_lip hR hρR hC hd hM hu' hv'

private theorem small_deriv {f : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ z, ‖z - c‖ < ρ → DifferentiableAt ℂ f z)
    (hM : ∀ z, ‖z - c‖ < ρ → ‖f z‖ ≤ ρ / 8) {u : ℂ} (hu : ‖u - c‖ ≤ ρ / 4) :
    ‖deriv f u‖ ≤ (5 : ℝ) / 24 := by
  have hR : 0 < 3 * ρ / 5 := by positivity
  have hu' : ‖u - c‖ + 3 * ρ / 5 < ρ := by linarith
  have hle := state_deriv_le hR hd hM hu'
  have hquot : (ρ / 8) / (3 * ρ / 5) = (5 : ℝ) / 24 := by
    field_simp
    ring
  rw [← hquot]
  exact hle

/-- The unique fixed point of `u ↦ v - f(u)` on the closed state ball is analytic in the parameter. -/
private theorem analyticOn_stateInv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [CompleteSpace P] {Ω : Set P} (hΩ : IsOpen Ω) {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hgap : ρ / 16 + M < ρ / 4) (f : P → ℂ → ℂ) (v : P → ℂ)
    (hf : AnalyticOnNhd ℂ (fun y : P × ℂ => f y.1 y.2) (Ω ×ˢ Metric.ball c ρ))
    (hv : AnalyticOnNhd ℂ v Ω)
    (hM : ∀ p ∈ Ω, ∀ u ∈ Metric.ball c ρ, ‖f p u‖ ≤ M)
    (hvB : ∀ p ∈ Ω, ‖v p - c‖ ≤ ρ / 16)
    (hlip : ∀ p ∈ Ω, ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 →
      ‖f p a - f p b‖ ≤ (1 / 4) * ‖a - b‖)
    (hderiv : ∀ p ∈ Ω, ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖deriv (f p) u‖ ≤ 1 / 4) :
    AnalyticOnNhd ℂ (fun p => stateInv c ρ (f p) (v p)) Ω := by
  intro p0 hp0
  have hMc : ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖f p0 u‖ ≤ M := by
    intro u hu
    exact hM p0 hp0 u (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hex : ∃ u, ‖u - c‖ ≤ ρ / 4 ∧ u + f p0 u = v p0 :=
    exists_quarter hρ hM0 hMc (hlip p0 hp0) (by linarith [hvB p0 hp0])
  obtain ⟨hu0n, hu0eq⟩ := stateInv_spec (f := f p0) (v := v p0) hex
  set u0 : ℂ := stateInv c ρ (f p0) (v p0)
  have hu0ρ : ‖u0 - c‖ < ρ := by linarith
  have hmem : (p0, u0) ∈ Ω ×ˢ Metric.ball c ρ :=
    ⟨hp0, by rw [Metric.mem_ball, dist_eq_norm]; exact hu0ρ⟩
  let H : P × ℂ → ℂ := fun y => y.2 + f y.1 y.2 - v y.1
  have hH_an : AnalyticAt ℂ H (p0, u0) := by
    have h2 : AnalyticAt ℂ (fun y : P × ℂ => y.2) (p0, u0) := analyticAt_snd
    have hf' : AnalyticAt ℂ (fun y : P × ℂ => f y.1 y.2) (p0, u0) := hf (p0, u0) hmem
    have hv' : AnalyticAt ℂ (fun y : P × ℂ => v y.1) (p0, u0) := (hv p0 hp0).comp analyticAt_fst
    exact (h2.add hf').sub hv'
  let Φ : P × ℂ → P × ℂ := fun y => (y.1, H y)
  have hΦ_an : AnalyticAt ℂ Φ (p0, u0) := analyticAt_fst.prod hH_an
  have hHdiff : DifferentiableAt ℂ H (p0, u0) := hH_an.differentiableAt
  have hdf : DifferentiableAt ℂ (f p0) u0 := by
    have hmap : AnalyticAt ℂ (fun u : ℂ => ((p0, u) : P × ℂ)) u0 :=
      analyticAt_const.prod analyticAt_id
    exact ((hf (p0, u0) hmem).comp hmap).differentiableAt
  have hslice_eq : deriv (fun u : ℂ => H (p0, u)) u0 = 1 + deriv (f p0) u0 := by
    have hfun : (fun u : ℂ => H (p0, u)) = fun u => u + f p0 u - v p0 := by
      ext u; rfl
    rw [hfun]
    rw [deriv_fun_sub (f := fun u => u + f p0 u) (g := fun _ : ℂ => v p0)
      (differentiableAt_id.add hdf) (differentiableAt_const (v p0))]
    rw [deriv_fun_add (f := fun u : ℂ => u) (g := f p0) differentiableAt_id hdf]
    rw [show deriv (fun u : ℂ => u) u0 = 1 by rw [deriv_id''], deriv_const]
    ring
  have hne : deriv (fun u : ℂ => H (p0, u)) u0 ≠ 0 := by
    rw [hslice_eq]
    intro hzero
    have hdlt := hderiv p0 hp0 u0 hu0n
    have : deriv (f p0) u0 = -1 := by linear_combination hzero
    have : ‖deriv (f p0) u0‖ = 1 := by rw [this, norm_neg, norm_one]
    linarith
  have hslice : ∀ du : ℂ, fderiv ℂ H (p0, u0) (0, du) =
      deriv (fun u : ℂ => H (p0, u)) u0 * du :=
    fun du => invFderivSlice H p0 u0 hHdiff du
  have hΦd : fderiv ℂ Φ (p0, u0) =
      (ContinuousLinearMap.fst ℂ P ℂ).prod (fderiv ℂ H (p0, u0)) := by
    have h := ((ContinuousLinearMap.fst ℂ P ℂ).differentiableAt).fderiv_prodMk hHdiff
    rw [ContinuousLinearMap.fderiv] at h
    exact h
  have hi : fderiv ℂ Φ (p0, u0) =
      (invSliceEquiv P (fderiv ℂ H (p0, u0)) (deriv (fun u : ℂ => H (p0, u)) u0) hne
        hslice).toContinuousLinearMap := hΦd
  obtain ⟨g, hg_an, hg_val, -, hg_right⟩ :=
    invAnalyticInverse Φ (p0, u0) hΦ_an _ hi
  have hH0 : H (p0, u0) = 0 := by
    have : u0 + f p0 u0 - v p0 = 0 := by linear_combination hu0eq
    simpa [H] using this
  have hΦ0 : Φ (p0, u0) = (p0, 0) := Prod.ext rfl hH0
  rw [hΦ0] at hg_an hg_val hg_right
  have hgsnd : (g (p0, 0)).2 = u0 := by rw [hg_val]
  set δ : ℝ := ρ / 4 - (ρ / 16 + M) with hδdef
  have hδ : 0 < δ := by linarith
  have hclose : ‖u0 - c‖ ≤ ρ / 16 + M := close_quarter hMc (hvB p0 hp0) hex
  have hmap0 : AnalyticAt ℂ (fun p : P => ((p, (0 : ℂ)) : P × ℂ)) p0 :=
    analyticAt_id.prod analyticAt_const
  have hg0 : AnalyticAt ℂ (fun p : P => g (p, 0)) p0 :=
    AnalyticAt.comp (f := fun p : P => (p, (0 : ℂ))) hg_an hmap0
  have hgs : AnalyticAt ℂ (fun p : P => (g (p, 0)).2) p0 :=
    AnalyticAt.comp (f := fun p : P => g (p, 0)) analyticAt_snd hg0
  have hcont : ContinuousAt (fun p : P => (g (p, 0)).2) p0 := hgs.continuousAt
  have hball : Metric.ball u0 δ ∈ nhds (g (p0, 0)).2 := by
    rw [hgsnd]
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hpre := hcont.preimage_mem_nhds hball
  have hpull : ∀ᶠ p in nhds p0, Φ (g (p, 0)) = (p, 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hg_right
  have hev : (fun p : P => (g (p, 0)).2) =ᶠ[nhds p0]
      (fun p => stateInv c ρ (f p) (v p)) := by
    filter_upwards [hΩ.mem_nhds hp0, hpull, hpre] with p hpΩ hpΦ hpb
    set u : ℂ := (g (p, 0)).2
    have hpb' : ‖u - u0‖ < δ := by
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hpb
      simpa [u] using hpb
    have hfst : (g (p, 0)).1 = p := congrArg Prod.fst hpΦ
    have hsnd : H (g (p, 0)) = 0 := congrArg Prod.snd hpΦ
    have hpair : g (p, 0) = (p, u) := Prod.ext hfst rfl
    have hHu : H (p, u) = 0 := by rw [← hpair]; exact hsnd
    have heq : u + f p u = v p := by
      have : u + f p u - v p = 0 := by simpa [H] using hHu
      linear_combination this
    have hu : ‖u - c‖ ≤ ρ / 4 := by
      have hsum : ‖u - c‖ ≤ ‖u - u0‖ + ‖u0 - c‖ := by
        have hrw : u - c = (u - u0) + (u0 - c) := by ring
        rw [hrw]
        exact norm_add_le _ _
      have hstrict : ‖u - u0‖ + ‖u0 - c‖ < δ + (ρ / 16 + M) := by linarith [hclose, hpb']
      have hδeq : δ + (ρ / 16 + M) = ρ / 4 := by rw [hδdef]; ring
      linarith
    have hMc' : ∀ t, ‖t - c‖ ≤ ρ / 4 → ‖f p t‖ ≤ M := by
      intro t ht
      exact hM p hpΩ t (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hex' : ∃ t, ‖t - c‖ ≤ ρ / 4 ∧ t + f p t = v p :=
      exists_quarter hρ hM0 hMc' (hlip p hpΩ) (by linarith [hvB p hpΩ])
    obtain ⟨hsn, hseq⟩ := stateInv_spec (f := f p) (v := v p) hex'
    exact unique_quarter (hlip p hpΩ) hu hsn heq hseq
  exact hgs.congr hev

private theorem tailNorm_le {T : ℕ → ℂ → ℂ} {c0 : ℂ} {ρ C c₁ : ℝ} {N : ℕ} {s : ℂ}
    (hC : 1 ≤ C) (hρ : 0 < ρ) (hc₁a : c₁ ≤ ρ / (128 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (hbd : ∀ i, ∀ u, ‖u - c0‖ < ρ → ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (hs : (N : ℝ) * ‖s‖ < c₁) {u : ℂ} (hu : ‖u - c0‖ < ρ) :
    ‖∑ i ∈ Finset.Ico 1 N, s ^ i * T i u‖ ≤ ρ / 64 := by
  have hC0 : 0 ≤ C := by linarith
  have hCt : C * c₁ ≤ 1 / 2 := by
    have hCpos : (0 : ℝ) < C := by linarith
    have h := hc₁b
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * C)] at h
    nlinarith
  set t : ℝ := (N : ℝ) * ‖s‖
  have ht0 : 0 ≤ t := by positivity
  have ht : t < c₁ := hs
  set q : ℝ := C * t
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := by nlinarith [hCt, ht.le, hC0]
  have hterm : ∀ i ∈ Finset.Ico 1 N,
      ‖s ^ i * T i u‖ ≤ C * q ^ i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hiN : i ≤ N := by omega
    have hfac : (i.factorial : ℝ) ≤ (N : ℝ) ^ i := by
      exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left hiN i)
    rw [norm_mul, norm_pow]
    have hTb := hbd i u hu
    calc ‖s‖ ^ i * ‖T i u‖
        ≤ ‖s‖ ^ i * (C ^ (i + 1) * (i.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hTb (pow_nonneg (norm_nonneg _) _)
      _ ≤ ‖s‖ ^ i * (C ^ (i + 1) * (N : ℝ) ^ i) := by
          have hnn : 0 ≤ ‖s‖ ^ i := pow_nonneg (norm_nonneg _) _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfac (pow_nonneg hC0 _)) hnn
      _ = C ^ (i + 1) * ((N : ℝ) * ‖s‖) ^ i := by ring
      _ = C * q ^ i := by rw [show q = C * ((N : ℝ) * ‖s‖) by rfl]; ring
  have hsum : ∑ i ∈ Finset.Ico 1 N, ‖s ^ i * T i u‖ ≤ C * ∑ i ∈ Finset.Ico 1 N, q ^ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hgeom := geomIco_le hq0 hq N
  have hC2 : 0 ≤ 2 * C ^ 2 := by positivity
  have h128 : c₁ * (128 * C ^ 2) ≤ ρ := by
    have hpos : (0 : ℝ) < 128 * C ^ 2 := by positivity
    have h := hc₁a
    rwa [le_div_iff₀ hpos] at h
  calc ‖∑ i ∈ Finset.Ico 1 N, s ^ i * T i u‖
      ≤ ∑ i ∈ Finset.Ico 1 N, ‖s ^ i * T i u‖ := norm_sum_le _ _
    _ ≤ C * ∑ i ∈ Finset.Ico 1 N, q ^ i := hsum
    _ ≤ C * (2 * q) := mul_le_mul_of_nonneg_left hgeom hC0
    _ = 2 * C ^ 2 * t := by ring
    _ ≤ 2 * C ^ 2 * c₁ := mul_le_mul_of_nonneg_left ht.le hC2
    _ ≤ ρ / 64 := by
        have : 2 * C ^ 2 * c₁ = (c₁ * (128 * C ^ 2)) / 64 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right h128 (by norm_num)

private theorem truncBound_le {T : ℕ → ℂ → ℂ} {c0 : ℂ} {ρ C c₁ : ℝ} {N : ℕ} {s : ℂ}
    (hN : 1 ≤ N) (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hc₁a : c₁ ≤ ρ / (128 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (h0 : ∀ u, ‖u - c0‖ < ρ → ‖T 0 u‖ ≤ ρ / 8)
    (hbd : ∀ i, ∀ u, ‖u - c0‖ < ρ → ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (hs : (N : ℝ) * ‖s‖ < c₁) {u : ℂ} (hu : ‖u - c0‖ < ρ) :
    ‖∑ i ∈ Finset.range N, s ^ i * T i u‖ ≤ ρ / 8 + ρ / 64 := by
  have hsplit : ∑ i ∈ Finset.range N, s ^ i * T i u =
      T 0 u + ∑ i ∈ Finset.Ico 1 N, s ^ i * T i u := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  rw [hsplit]
  have htail := tailNorm_le hC hρ hc₁a hc₁b hbd hs hu
  calc ‖T 0 u + ∑ i ∈ Finset.Ico 1 N, s ^ i * T i u‖
      ≤ ‖T 0 u‖ + ‖∑ i ∈ Finset.Ico 1 N, s ^ i * T i u‖ := norm_add_le _ _
    _ ≤ ρ / 8 + ρ / 64 := add_le_add (h0 u hu) htail

private theorem lipQuot_le {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ / 8) / (3 * ρ / 5) + (ρ / 64) / (ρ / 2) ≤ (1 : ℝ) / 4 := by
  have h1 : (ρ / 8) / (3 * ρ / 5) ≤ (5 : ℝ) / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (ρ / 64) / (ρ / 2) ≤ (1 : ℝ) / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : (5 : ℝ) / 24 + 1 / 32 ≤ 1 / 4 := by norm_num
  linarith

private theorem truncLip_le {T : ℕ → ℂ → ℂ} {c0 : ℂ} {ρ C c₁ : ℝ} {N : ℕ} {s : ℂ}
    (hN : 1 ≤ N) (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hc₁a : c₁ ≤ ρ / (128 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (hd : ∀ i, ∀ u, ‖u - c0‖ < ρ → DifferentiableAt ℂ (T i) u)
    (h0 : ∀ u, ‖u - c0‖ < ρ → ‖T 0 u‖ ≤ ρ / 8)
    (hbd : ∀ i, ∀ u, ‖u - c0‖ < ρ → ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (hs : (N : ℝ) * ‖s‖ < c₁) {u w : ℂ}
    (hu : ‖u - c0‖ ≤ ρ / 4) (hw : ‖w - c0‖ ≤ ρ / 4) :
    ‖(∑ i ∈ Finset.range N, s ^ i * T i u) - ∑ i ∈ Finset.range N, s ^ i * T i w‖ ≤
      (1 / 4) * ‖u - w‖ := by
  have hsplit : ∀ t : ℂ, ∑ i ∈ Finset.range N, s ^ i * T i t =
      T 0 t + ∑ i ∈ Finset.Ico 1 N, s ^ i * T i t := by
    intro t
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  have hR0 : 0 < 3 * ρ / 5 := by positivity
  have hρR0 : 3 * ρ / 5 < ρ := by linarith
  have hC0 : (ρ / 8) / (3 * ρ / 5) ≤ (ρ / 8) / (3 * ρ / 5) := le_rfl
  have hu0 : ‖u - c0‖ < ρ - 3 * ρ / 5 := by linarith
  have hw0 : ‖w - c0‖ < ρ - 3 * ρ / 5 := by linarith
  have hlip0 := state_lip hR0 hρR0 hC0 (hd 0) h0 hu0 hw0
  let tail : ℂ → ℂ := fun t => ∑ i ∈ Finset.Ico 1 N, s ^ i * T i t
  have hdt : ∀ z, ‖z - c0‖ < ρ → DifferentiableAt ℂ tail z := by
    intro z hz
    refine DifferentiableAt.fun_sum (u := Finset.Ico 1 N) fun i _ => ?_
    exact (hd i z hz).const_mul _
  have hMt : ∀ z, ‖z - c0‖ < ρ → ‖tail z‖ ≤ ρ / 64 :=
    fun z hz => tailNorm_le hC hρ hc₁a hc₁b hbd hs hz
  have hR1 : 0 < ρ / 2 := by positivity
  have hρR1 : ρ / 2 < ρ := by linarith
  have hC1 : (ρ / 64) / (ρ / 2) ≤ (ρ / 64) / (ρ / 2) := le_rfl
  have hu1 : ‖u - c0‖ < ρ - ρ / 2 := by linarith
  have hw1 : ‖w - c0‖ < ρ - ρ / 2 := by linarith
  have hlip1 := state_lip hR1 hρR1 hC1 hdt hMt hu1 hw1
  have hquot := lipQuot_le hρ
  calc ‖(∑ i ∈ Finset.range N, s ^ i * T i u) - ∑ i ∈ Finset.range N, s ^ i * T i w‖
      = ‖(T 0 u + tail u) - (T 0 w + tail w)‖ := by rw [hsplit u, hsplit w]
    _ = ‖(T 0 u - T 0 w) + (tail u - tail w)‖ := by congr 1; ring
    _ ≤ ‖T 0 u - T 0 w‖ + ‖tail u - tail w‖ := norm_add_le _ _
    _ ≤ ((ρ / 8) / (3 * ρ / 5)) * ‖u - w‖ + ((ρ / 64) / (ρ / 2)) * ‖u - w‖ :=
        add_le_add hlip0 hlip1
    _ = ((ρ / 8) / (3 * ρ / 5) + (ρ / 64) / (ρ / 2)) * ‖u - w‖ := by ring
    _ ≤ (1 / 4) * ‖u - w‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)

private theorem truncDeriv_le {T : ℕ → ℂ → ℂ} {c0 : ℂ} {ρ C c₁ : ℝ} {N : ℕ} {s : ℂ}
    (hN : 1 ≤ N) (hC : 1 ≤ C) (hρ : 0 < ρ)
    (hc₁a : c₁ ≤ ρ / (128 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (hd : ∀ i, ∀ u, ‖u - c0‖ < ρ → DifferentiableAt ℂ (T i) u)
    (h0 : ∀ u, ‖u - c0‖ < ρ → ‖T 0 u‖ ≤ ρ / 8)
    (hbd : ∀ i, ∀ u, ‖u - c0‖ < ρ → ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (hs : (N : ℝ) * ‖s‖ < c₁) {u : ℂ} (hu : ‖u - c0‖ ≤ ρ / 4) :
    ‖deriv (fun t => ∑ i ∈ Finset.range N, s ^ i * T i t) u‖ ≤ 1 / 4 := by
  have hsplit : (fun t => ∑ i ∈ Finset.range N, s ^ i * T i t) =
      (fun t => T 0 t) + fun t => ∑ i ∈ Finset.Ico 1 N, s ^ i * T i t := by
    ext t
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  let tail : ℂ → ℂ := fun t => ∑ i ∈ Finset.Ico 1 N, s ^ i * T i t
  have hdt : ∀ z, ‖z - c0‖ < ρ → DifferentiableAt ℂ tail z := by
    intro z hz
    refine DifferentiableAt.fun_sum (u := Finset.Ico 1 N) fun i _ =>
      (hd i z hz).const_mul _
  have hMt : ∀ z, ‖z - c0‖ < ρ → ‖tail z‖ ≤ ρ / 64 :=
    fun z hz => tailNorm_le hC hρ hc₁a hc₁b hbd hs hz
  have hu1 : ‖u - c0‖ + ρ / 2 < ρ := by linarith
  have hd0 := small_deriv hρ (hd 0) h0 hu
  have hd1 := state_deriv_le (by positivity : 0 < ρ / 2) hdt hMt hu1
  have hquot1 : (ρ / 64) / (ρ / 2) ≤ (1 : ℝ) / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsumq : (5 : ℝ) / 24 + 1 / 32 ≤ 1 / 4 := by norm_num
  rw [hsplit, deriv_add (hd 0 u (by linarith)) (hdt u (by linarith))]
  calc ‖deriv (T 0) u + deriv tail u‖ ≤ ‖deriv (T 0) u‖ + ‖deriv tail u‖ := norm_add_le _ _
    _ ≤ 5 / 24 + 1 / 32 := add_le_add hd0 (hd1.trans hquot1)
    _ ≤ 1 / 4 := hsumq

private theorem sliceDiff_of_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ω : Set (ℂ × P)} {H : ℂ × P → ℂ} (hH : AnalyticOnNhd ℂ H Ω) {p : P} {R : ℝ}
    (hsub : ∀ s ∈ Metric.ball (0 : ℂ) R, (s, p) ∈ Ω) :
    DifferentiableOn ℂ (fun s => H (s, p)) (Metric.ball 0 R) := by
  intro s hs
  have h1 : AnalyticAt ℂ (fun s : ℂ => ((s, p) : ℂ × P)) s :=
    analyticAt_id.prod analyticAt_const
  exact (AnalyticAt.comp (f := fun t : ℂ => (t, p)) (hH (s, p) (hsub s hs))
    h1).differentiableAt.differentiableWithinAt

private theorem coeff_local {T : ℕ → ℂ → ℂ} {A B : ℂ → ℂ} {c0 v : ℂ} {ρ C c₁ : ℝ}
    {N M : ℕ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hc₁ : 0 < c₁)
    (hc₁a : c₁ ≤ ρ / (128 * C ^ 2)) (hc₁b : c₁ ≤ 1 / (2 * C))
    (hM : 1 ≤ M) (hMN : M ≤ N)
    (hd : ∀ i, ∀ u, ‖u - c0‖ < ρ → DifferentiableAt ℂ (T i) u)
    (h0 : ∀ u, ‖u - c0‖ < ρ → ‖T 0 u‖ ≤ ρ / 8)
    (hbd : ∀ i, ∀ u, ‖u - c0‖ < ρ → ‖T i u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ))
    (hAd : DifferentiableOn ℂ A (Metric.ball 0 (c₁ / N)))
    (hBd : DifferentiableOn ℂ B (Metric.ball 0 (c₁ / N)))
    (hAn : ∀ s, (N : ℝ) * ‖s‖ < c₁ → ‖A s - c0‖ ≤ ρ / 4)
    (hBn : ∀ s, (M : ℝ) * ‖s‖ < c₁ → ‖B s - c0‖ ≤ ρ / 4)
    (hAe : ∀ s, (N : ℝ) * ‖s‖ < c₁ →
      A s + ∑ i ∈ Finset.range N, s ^ i * T i (A s) = v)
    (hBe : ∀ s, (M : ℝ) * ‖s‖ < c₁ →
      B s + ∑ i ∈ Finset.range M, s ^ i * T i (B s) = v)
    {k : ℕ} (hk : k < M) : iteratedDeriv k A 0 = iteratedDeriv k B 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast hMN
  set δ : ℝ := min (c₁ / ((N : ℝ) + 1)) 1
  have hδ : 0 < δ := lt_min (div_pos hc₁ (by linarith)) one_pos
  have hδ1 : δ ≤ c₁ / ((N : ℝ) + 1) := min_le_left _ _
  have hδ2 : δ ≤ 1 := min_le_right _ _
  have hδR : δ ≤ c₁ / N :=
    le_trans hδ1 (div_le_div_of_nonneg_left hc₁.le hNpos (by linarith))
  set K0 : ℝ := ∑ i ∈ Finset.Ico M N, C ^ (i + 1) * (i.factorial : ℝ)
  have hK0 : 0 ≤ K0 := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  have hest : ∀ s : ℂ, ‖s‖ < δ → ‖A s - B s‖ ≤ (4 / 3) * K0 * ‖s‖ ^ M := by
    intro s hs
    have hs1 : ‖s‖ ≤ 1 := le_trans hs.le hδ2
    have hsN : (N : ℝ) * ‖s‖ < c₁ := by
      have h1 : ‖s‖ < c₁ / ((N : ℝ) + 1) := lt_of_lt_of_le hs hδ1
      rw [lt_div_iff₀ (by linarith)] at h1
      nlinarith [norm_nonneg s]
    have hsM : (M : ℝ) * ‖s‖ < c₁ := by
      have h2 := mul_le_mul_of_nonneg_right hNM (norm_nonneg s)
      linarith
    set a : ℂ := A s
    set b : ℂ := B s
    have ha : ‖a - c0‖ ≤ ρ / 4 := hAn s hsN
    have hb : ‖b - c0‖ ≤ ρ / 4 := hBn s hsM
    have hae := hAe s hsN
    have hbe := hBe s hsM
    have hlip := truncLip_le (T := T) (N := M) (s := s) hM hC hρ hc₁a hc₁b hd h0 hbd hsM hb ha
    have htail_eq : a - b =
        (∑ i ∈ Finset.range M, s ^ i * T i b - ∑ i ∈ Finset.range M, s ^ i * T i a) -
          ∑ i ∈ Finset.Ico M N, s ^ i * T i a := by
      have hNsplit : ∑ i ∈ Finset.range N, s ^ i * T i a =
          ∑ i ∈ Finset.range M, s ^ i * T i a + ∑ i ∈ Finset.Ico M N, s ^ i * T i a :=
        (Finset.sum_range_add_sum_Ico (fun i => s ^ i * T i a) hMN).symm
      linear_combination hae - hbe - hNsplit
    have htail : ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ ≤ K0 * ‖s‖ ^ M := by
      refine (norm_sum_le _ _).trans ?_
      rw [show K0 * ‖s‖ ^ M = ∑ i ∈ Finset.Ico M N, C ^ (i + 1) * (i.factorial : ℝ) * ‖s‖ ^ M by
        rw [Finset.sum_mul]]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [norm_mul, norm_pow]
      have haρ : ‖a - c0‖ < ρ := by linarith
      have hTb := hbd i a haρ
      have hpow : ‖s‖ ^ i ≤ ‖s‖ ^ M :=
        pow_le_pow_of_le_one (norm_nonneg s) hs1 hi.1
      calc ‖s‖ ^ i * ‖T i a‖ ≤ ‖s‖ ^ i * (C ^ (i + 1) * (i.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hTb (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖s‖ ^ M * (C ^ (i + 1) * (i.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
        _ = C ^ (i + 1) * (i.factorial : ℝ) * ‖s‖ ^ M := by ring
    have hmain : ‖a - b‖ ≤ (1 / 4) * ‖a - b‖ + ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := by
      have hsub := norm_sub_le
        (∑ i ∈ Finset.range M, s ^ i * T i b - ∑ i ∈ Finset.range M, s ^ i * T i a)
        (∑ i ∈ Finset.Ico M N, s ^ i * T i a)
      have hba : ‖b - a‖ = ‖a - b‖ := norm_sub_rev b a
      calc ‖a - b‖
          = ‖(∑ i ∈ Finset.range M, s ^ i * T i b - ∑ i ∈ Finset.range M, s ^ i * T i a) -
              ∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := by rw [htail_eq]
        _ ≤ ‖∑ i ∈ Finset.range M, s ^ i * T i b - ∑ i ∈ Finset.range M, s ^ i * T i a‖ +
              ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := hsub
        _ ≤ (1 / 4) * ‖b - a‖ + ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := by linarith [hlip]
        _ = (1 / 4) * ‖a - b‖ + ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := by rw [hba]
    have h43 : ‖a - b‖ ≤ (4 / 3) * ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := by linarith
    calc ‖A s - B s‖ ≤ (4 / 3) * ‖∑ i ∈ Finset.Ico M N, s ^ i * T i a‖ := h43
      _ ≤ (4 / 3) * (K0 * ‖s‖ ^ M) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = (4 / 3) * K0 * ‖s‖ ^ M := by ring
  have hdiffAB : DifferentiableOn ℂ (A - B) (Metric.ball 0 (c₁ / N)) := hAd.sub hBd
  have hvan := iteratedDeriv_vanish (f := A - B) (R := c₁ / N) (δ := δ) (K := (4 / 3) * K0)
    (M := M) (div_pos hc₁ hNpos) hdiffAB hδ hδR hest hk
  have hA0 : ContDiffAt ℂ k A 0 :=
    (hAd.analyticAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (div_pos hc₁ hNpos)))).contDiffAt
  have hB0 : ContDiffAt ℂ k B 0 :=
    (hBd.analyticAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (div_pos hc₁ hNpos)))).contDiffAt
  have hsub := iteratedDeriv_sub hA0 hB0
  rw [hvan] at hsub
  exact sub_eq_zero.mp hsub.symm

private def stateC1 (ρ C : ℝ) : ℝ := min (ρ / (128 * C ^ 2)) (1 / (2 * C))

private theorem stateC1_pos {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) : 0 < stateC1 ρ C := by
  have hC0 : (0 : ℝ) < C := by linarith
  exact lt_min (by positivity) (by positivity)

private theorem stateC1_le_radius {ρ C : ℝ} : stateC1 ρ C ≤ ρ / (128 * C ^ 2) := min_le_left _ _

private theorem stateC1_le_gevrey {ρ C : ℝ} : stateC1 ρ C ≤ 1 / (2 * C) := min_le_right _ _

private theorem inner_slice_differentiable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {R : ℝ} {q z : ℂ} {w : ComplexSpace a}
    (hv : InnerValid θ₀ α₀ upper d r R q z) (hw : w ∈ room) :
    ∀ u, ‖u - G.center‖ < G.radius → DifferentiableAt ℂ (fun u => G.inner R q z w u) u := by
  intro u hu
  have hball : u ∈ Metric.ball G.center G.radius := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hu
  have hmem :
      (q, z, w, u) ∈ {p : ℂ × ℂ × ComplexSpace a × ℂ |
        p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
          p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
          p.2.2.2 ∈ Metric.ball G.center G.radius} :=
    ⟨hv.1, hv.2.1, hv.2.2.1, hw, hv.2.2.2, hball⟩
  have hmap : AnalyticAt ℂ (fun t : ℂ => ((q, z, w, t) : ℂ × ℂ × ComplexSpace a × ℂ)) u :=
    analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  exact (AnalyticAt.comp (f := fun t : ℂ => ((q, z, w, t) : ℂ × ℂ × ComplexSpace a × ℂ))
    (G.inner_analytic R (q, z, w, u) hmem) hmap).differentiableAt

private theorem formal_slice_differentiable {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {k : ℕ} {z : ℂ} {w : ComplexSpace a}
    (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room) :
    ∀ u, ‖u - G.center‖ < G.radius → DifferentiableAt ℂ (fun u => G.innerFormal k z w u) u := by
  intro u hu
  have hmem : (z, w, u) ∈ Metric.ball (0 : ℂ) G.formalRadius ×ˢ room ×ˢ
      Metric.ball G.center G.radius := by
    refine ⟨?_, hw, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact hz
    · rw [Metric.mem_ball, dist_eq_norm]; exact hu
  have hmap : AnalyticAt ℂ (fun t : ℂ => ((z, w, t) : ℂ × ComplexSpace a × ℂ)) u :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  exact (AnalyticAt.comp (f := fun t : ℂ => ((z, w, t) : ℂ × ComplexSpace a × ℂ))
    (G.innerFormal_analytic k (z, w, u) hmem) hmap).differentiableAt

private theorem inner_quarter_lip {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    {R : ℝ} {q z : ℂ} {w : ComplexSpace a}
    (hv : InnerValid θ₀ α₀ upper d r R q z) (hw : w ∈ room) :
    ∀ a b : ℂ, ‖a - G.center‖ ≤ G.radius / 4 → ‖b - G.center‖ ≤ G.radius / 4 →
      ‖G.inner R q z w a - G.inner R q z w b‖ ≤ (1 / 4) * ‖a - b‖ := by
  intro a b ha hb
  exact small_lip G.radius_pos (inner_slice_differentiable G hv hw)
    (fun t ht => hsmall R q z w t hv hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) ha hb

private theorem inner_param_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (R : ℝ)
    {y : (ℂ × ℂ × ComplexSpace a) × ℂ}
    (hp : y.1 ∈ paramDom θ₀ α₀ upper d r R room)
    (hu : y.2 ∈ Metric.ball G.center G.radius) :
    AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ =>
      G.inner R t.1.1 t.1.2.1 t.1.2.2 t.2) y := by
  have hf1 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) y := analyticAt_fst
  have h11 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.1) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) analyticAt_fst hf1
  have h12 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) analyticAt_snd hf1
  have h121 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2.1) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) analyticAt_fst h12
  have h122 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2.2) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) analyticAt_snd h12
  have h2 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.2) y := analyticAt_snd
  have hφ : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ =>
      (t.1.1, t.1.2.1, t.1.2.2, t.2)) y :=
    h11.prod (h121.prod (h122.prod h2))
  have hmem : (y.1.1, y.1.2.1, y.1.2.2, y.2) ∈
      {p : ℂ × ℂ × ComplexSpace a × ℂ |
        p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
          p.2.2.1 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖ ∧
          p.2.2.2 ∈ Metric.ball G.center G.radius} :=
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hu⟩
  exact AnalyticAt.comp
    (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => (t.1.1, t.1.2.1, t.1.2.2, t.2))
    (G.inner_analytic R (y.1.1, y.1.2.1, y.1.2.2, y.2) hmem) hφ

private theorem zin_on_param {a : ℕ} {room : Set (ComplexSpace a)}
    {zin : ComplexSpace a → ℂ} (hzin : AnalyticOnNhd ℂ zin room)
    {p : ℂ × ℂ × ComplexSpace a} (hp : p.2.2 ∈ room) :
    AnalyticAt ℂ (fun t : ℂ × ℂ × ComplexSpace a => zin t.2.2) p := by
  have h2 : AnalyticAt ℂ (fun t : ℂ × ℂ × ComplexSpace a => t.2) p := analyticAt_snd
  have h22 : AnalyticAt ℂ (fun t : ℂ × ℂ × ComplexSpace a => t.2.2) p :=
    AnalyticAt.comp (f := fun t : ℂ × ℂ × ComplexSpace a => t.2) analyticAt_snd h2
  exact AnalyticAt.comp (f := fun t : ℂ × ℂ × ComplexSpace a => t.2.2) (hzin _ hp) h22

private theorem fixed_on_valid {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    {R : ℝ} {q z : ℂ} {w : ComplexSpace a}
    (hv : InnerValid θ₀ α₀ upper d r R q z) (hw : w ∈ room) :
    ‖stateInv G.center G.radius (fun u => G.inner R q z w u) (zin w) - G.center‖ ≤
        G.radius / 4 ∧
      stateInv G.center G.radius (fun u => G.inner R q z w u) (zin w) +
        G.inner R q z w
          (stateInv G.center G.radius (fun u => G.inner R q z w u) (zin w)) = zin w := by
  let ρ : ℝ := G.radius
  have hρ : 0 < ρ := G.radius_pos
  let f : ℂ → ℂ := fun u => G.inner R q z w u
  have hM : ∀ t, ‖t - G.center‖ ≤ ρ / 4 → ‖f t‖ ≤ ρ / 8 := by
    intro t ht
    exact hsmall R q z w t hv hw
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hlip := inner_quarter_lip G hsmall hv hw
  have hvb : ‖zin w - G.center‖ + ρ / 8 ≤ ρ / 4 := by linarith [hzc w hw]
  exact stateInv_spec (exists_quarter hρ (by positivity) hM hlip hvb)

private theorem fixed_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    (R : ℝ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a =>
      stateInv G.center G.radius (fun u => G.inner R p.1 p.2.1 p.2.2 u) (zin p.2.2))
      (paramDom θ₀ α₀ upper d r R room) := by
  let ρ : ℝ := G.radius
  have hρ : 0 < ρ := G.radius_pos
  let P := ℂ × ℂ × ComplexSpace a
  let Ω := paramDom θ₀ α₀ upper d r R room
  let f : P → ℂ → ℂ := fun p u => G.inner R p.1 p.2.1 p.2.2 u
  let v : P → ℂ := fun p => zin p.2.2
  refine analyticOn_stateInv (isOpen_paramDom θ₀ α₀ upper d r R hroom) hρ (by positivity)
    (by linarith : ρ / 16 + ρ / 8 < ρ / 4) f v ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hy' := Set.mem_prod.mp hy
    exact inner_param_analytic G R hy'.1 hy'.2
  · intro p hp
    exact zin_on_param hzin hp.2.2.2.1
  · intro p hp u hu
    exact hsmall R p.1 p.2.1 p.2.2 u ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩ hp.2.2.2.1 hu
  · intro p hp
    exact hzc p.2.2 hp.2.2.2.1
  · intro p hp a b ha hb
    exact inner_quarter_lip G hsmall ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩ hp.2.2.2.1 a b ha hb
  · intro p hp u hu
    have hv : InnerValid θ₀ α₀ upper d r R p.1 p.2.1 :=
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
    have h5 := small_deriv hρ (inner_slice_differentiable G hv hp.2.2.2.1)
      (fun t ht => hsmall R p.1 p.2.1 p.2.2 t hv hp.2.2.2.1
        (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) hu
    exact h5.trans (by norm_num)

private def truncState {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (zin : ComplexSpace a → ℂ)
    (N : ℕ) (s z : ℂ) (w : ComplexSpace a) : ℂ :=
  stateInv G.center G.radius
    (fun u => ∑ i ∈ Finset.range N, s ^ i * G.innerFormal i z w u) (zin w)

private theorem isOpen_seriesDom {a : ℕ} {room : Set (ComplexSpace a)} (hroom : IsOpen room)
    (N : ℕ) (c₁ formalRadius : ℝ) :
    IsOpen {p : ℂ × ℂ × ComplexSpace a |
      (N : ℝ) * ‖p.1‖ < c₁ ∧ ‖p.2.1‖ < formalRadius ∧ p.2.2 ∈ room} := by
  have h1 : IsOpen {p : ℂ × ℂ × ComplexSpace a | (N : ℝ) * ‖p.1‖ < c₁} :=
    isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_fst)) continuous_const
  have h2 : IsOpen {p : ℂ × ℂ × ComplexSpace a | ‖p.2.1‖ < formalRadius} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {p : ℂ × ℂ × ComplexSpace a | p.2.2 ∈ room} :=
    hroom.preimage (continuous_snd.comp continuous_snd)
  have heq : {p : ℂ × ℂ × ComplexSpace a |
      (N : ℝ) * ‖p.1‖ < c₁ ∧ ‖p.2.1‖ < formalRadius ∧ p.2.2 ∈ room} =
      {p | (N : ℝ) * ‖p.1‖ < c₁} ∩
        ({p | ‖p.2.1‖ < formalRadius} ∩ {p | p.2.2 ∈ room}) := by
    ext p; simp
  rw [heq]
  exact h1.inter (h2.inter h3)

private theorem trunc_on_small {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    {N : ℕ} (hN : 1 ≤ N) {s z : ℂ} {w : ComplexSpace a}
    (hs : (N : ℝ) * ‖s‖ < stateC1 G.radius G.gevrey)
    (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room) :
    ‖truncState G zin N s z w - G.center‖ ≤ G.radius / 4 ∧
      truncState G zin N s z w +
        ∑ i ∈ Finset.range N, s ^ i * G.innerFormal i z w (truncState G zin N s z w) =
        zin w := by
  let ρ : ℝ := G.radius
  let C : ℝ := G.gevrey
  let c₁ : ℝ := stateC1 ρ C
  have hρ : 0 < ρ := G.radius_pos
  have hC : 1 ≤ C := G.one_le_gevrey
  let f : ℂ → ℂ := fun u => ∑ i ∈ Finset.range N, s ^ i * G.innerFormal i z w u
  have hd : ∀ i, ∀ u, ‖u - G.center‖ < ρ → DifferentiableAt ℂ (fun t => G.innerFormal i z w t) u :=
    fun i => formal_slice_differentiable G hz hw
  have h0 : ∀ u, ‖u - G.center‖ < ρ → ‖G.innerFormal 0 z w u‖ ≤ ρ / 8 := by
    intro u hu
    exact hsmall0 z w u hz hw (by rw [Metric.mem_ball, dist_eq_norm]; exact hu)
  have hbd : ∀ i, ∀ u, ‖u - G.center‖ < ρ →
      ‖G.innerFormal i z w u‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) := by
    intro i u hu
    exact G.innerFormal_bound i z w u hz hw (by rw [Metric.mem_ball, dist_eq_norm]; exact hu)
  have hM : ∀ u, ‖u - G.center‖ ≤ ρ / 4 → ‖f u‖ ≤ ρ / 8 + ρ / 64 := by
    intro u hu
    exact truncBound_le (T := fun i => G.innerFormal i z w) hN hC hρ stateC1_le_radius
      stateC1_le_gevrey h0 hbd hs (by linarith)
  have hlip : ∀ a b, ‖a - G.center‖ ≤ ρ / 4 → ‖b - G.center‖ ≤ ρ / 4 →
      ‖f a - f b‖ ≤ (1 / 4) * ‖a - b‖ := by
    intro a b ha hb
    exact truncLip_le (T := fun i => G.innerFormal i z w) hN hC hρ stateC1_le_radius
      stateC1_le_gevrey hd h0 hbd hs ha hb
  have hvb : ‖zin w - G.center‖ + (ρ / 8 + ρ / 64) ≤ ρ / 4 := by linarith [hzc w hw]
  simpa [truncState, f, ρ] using stateInv_spec (exists_quarter hρ (by positivity) hM hlip hvb)

private theorem trunc_sum_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {N : ℕ}
    {Ω : Set (ℂ × ℂ × ComplexSpace a)}
    (hΩ : ∀ p, p ∈ Ω → ‖p.2.1‖ < G.formalRadius ∧ p.2.2 ∈ room)
    {y : (ℂ × ℂ × ComplexSpace a) × ℂ}
    (hy : y.1 ∈ Ω ∧ y.2 ∈ Metric.ball G.center G.radius) :
    AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ =>
      ∑ i ∈ Finset.range N, t.1.1 ^ i * G.innerFormal i t.1.2.1 t.1.2.2 t.2) y := by
  refine Finset.analyticAt_fun_sum (𝕜 := ℂ) (E := (ℂ × ℂ × ComplexSpace a) × ℂ) (F := ℂ)
    (f := fun i (t : (ℂ × ℂ × ComplexSpace a) × ℂ) =>
      t.1.1 ^ i * G.innerFormal i t.1.2.1 t.1.2.2 t.2)
    (c := y) (Finset.range N) fun i _ => ?_
  have hf1 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) y := analyticAt_fst
  have h11 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.1) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) analyticAt_fst hf1
  have h12 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1) analyticAt_snd hf1
  have h121 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2.1) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) analyticAt_fst h12
  have h122 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2.2) y :=
    AnalyticAt.comp (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.1.2) analyticAt_snd h12
  have h2 : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => t.2) y := analyticAt_snd
  have hψ : AnalyticAt ℂ (fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => (t.1.2.1, t.1.2.2, t.2)) y :=
    h121.prod (h122.prod h2)
  have hmem : (y.1.2.1, y.1.2.2, y.2) ∈ Metric.ball (0 : ℂ) G.formalRadius ×ˢ room ×ˢ
      Metric.ball G.center G.radius := by
    obtain ⟨hz, hw⟩ := hΩ y.1 hy.1
    refine ⟨?_, hw, hy.2⟩
    rw [Metric.mem_ball, dist_zero_right]; exact hz
  have hGan := G.innerFormal_analytic i (y.1.2.1, y.1.2.2, y.2) hmem
  exact ((h11.fun_pow i).fun_mul (AnalyticAt.comp
    (f := fun t : (ℂ × ℂ × ComplexSpace a) × ℂ => (t.1.2.1, t.1.2.2, t.2)) hGan hψ))

private theorem trunc_joint_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    {N : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => truncState G zin N p.1 p.2.1 p.2.2)
      {p | (N : ℝ) * ‖p.1‖ < stateC1 G.radius G.gevrey ∧ ‖p.2.1‖ < G.formalRadius ∧
        p.2.2 ∈ room} := by
  let ρ : ℝ := G.radius
  let C : ℝ := G.gevrey
  let c₁ : ℝ := stateC1 ρ C
  have hρ : 0 < ρ := G.radius_pos
  have hC : 1 ≤ C := G.one_le_gevrey
  let P := ℂ × ℂ × ComplexSpace a
  let Ω : Set P := {p | (N : ℝ) * ‖p.1‖ < c₁ ∧ ‖p.2.1‖ < G.formalRadius ∧ p.2.2 ∈ room}
  let f : P → ℂ → ℂ := fun p u => ∑ i ∈ Finset.range N, p.1 ^ i * G.innerFormal i p.2.1 p.2.2 u
  let v : P → ℂ := fun p => zin p.2.2
  have hM0 : (0 : ℝ) ≤ ρ / 8 + ρ / 64 := by positivity
  have hgap : ρ / 16 + (ρ / 8 + ρ / 64) < ρ / 4 := by linarith
  refine analyticOn_stateInv (isOpen_seriesDom hroom N c₁ G.formalRadius) hρ hM0 hgap f v
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hy' := Set.mem_prod.mp hy
    simpa [f] using trunc_sum_analytic G (Ω := Ω)
      (fun p hp => ⟨hp.2.1, hp.2.2⟩) ⟨hy'.1, hy'.2⟩
  · intro p hp
    exact zin_on_param hzin hp.2.2
  · intro p hp u hu
    have hs : (N : ℝ) * ‖p.1‖ < c₁ := hp.1
    have hz : ‖p.2.1‖ < G.formalRadius := hp.2.1
    have hw : p.2.2 ∈ room := hp.2.2
    have hu' : ‖u - G.center‖ < ρ := by rw [Metric.mem_ball, dist_eq_norm] at hu; exact hu
    have hd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        DifferentiableAt ℂ (fun x => G.innerFormal i p.2.1 p.2.2 x) t :=
      fun i => formal_slice_differentiable G hz hw
    have h0 : ∀ t, ‖t - G.center‖ < ρ → ‖G.innerFormal 0 p.2.1 p.2.2 t‖ ≤ ρ / 8 := by
      intro t ht
      exact hsmall0 p.2.1 p.2.2 t hz hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    have hbd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        ‖G.innerFormal i p.2.1 p.2.2 t‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) := by
      intro i t ht
      exact G.innerFormal_bound i p.2.1 p.2.2 t hz hw
        (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    simpa [f] using truncBound_le (T := fun i => G.innerFormal i p.2.1 p.2.2) hN hC hρ
      stateC1_le_radius stateC1_le_gevrey h0 hbd hs hu'
  · intro p hp
    exact hzc p.2.2 hp.2.2
  · intro p hp a b ha hb
    have hd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        DifferentiableAt ℂ (fun x => G.innerFormal i p.2.1 p.2.2 x) t :=
      fun i => formal_slice_differentiable G hp.2.1 hp.2.2
    have h0 : ∀ t, ‖t - G.center‖ < ρ → ‖G.innerFormal 0 p.2.1 p.2.2 t‖ ≤ ρ / 8 := by
      intro t ht
      exact hsmall0 p.2.1 p.2.2 t hp.2.1 hp.2.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    have hbd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        ‖G.innerFormal i p.2.1 p.2.2 t‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) := by
      intro i t ht
      exact G.innerFormal_bound i p.2.1 p.2.2 t hp.2.1 hp.2.2
        (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    simpa [f] using truncLip_le (T := fun i => G.innerFormal i p.2.1 p.2.2) hN hC hρ
      stateC1_le_radius stateC1_le_gevrey hd h0 hbd hp.1 ha hb
  · intro p hp u hu
    have hd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        DifferentiableAt ℂ (fun x => G.innerFormal i p.2.1 p.2.2 x) t :=
      fun i => formal_slice_differentiable G hp.2.1 hp.2.2
    have h0 : ∀ t, ‖t - G.center‖ < ρ → ‖G.innerFormal 0 p.2.1 p.2.2 t‖ ≤ ρ / 8 := by
      intro t ht
      exact hsmall0 p.2.1 p.2.2 t hp.2.1 hp.2.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    have hbd : ∀ i, ∀ t, ‖t - G.center‖ < ρ →
        ‖G.innerFormal i p.2.1 p.2.2 t‖ ≤ C ^ (i + 1) * (i.factorial : ℝ) := by
      intro i t ht
      exact G.innerFormal_bound i p.2.1 p.2.2 t hp.2.1 hp.2.2
        (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)
    simpa [f] using truncDeriv_le (T := fun i => G.innerFormal i p.2.1 p.2.2) hN hC hρ
      stateC1_le_radius stateC1_le_gevrey hd h0 hbd hp.1 hu

private theorem trunc_slice_diff {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    {N : ℕ} (hN : 1 ≤ N) {z : ℂ} {w : ComplexSpace a}
    (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room) :
    DifferentiableOn ℂ (fun s => truncState G zin N s z w)
      (Metric.ball 0 (stateC1 G.radius G.gevrey / N)) := by
  have hjoint := trunc_joint_analytic hroom G hzin hzc hsmall0 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine sliceDiff_of_analytic
    (H := fun q : ℂ × (ℂ × ComplexSpace a) => truncState G zin N q.1 q.2.1 q.2.2) hjoint
    (p := (z, w)) (R := stateC1 G.radius G.gevrey / N) ?_
  intro s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  refine ⟨?_, hz, hw⟩
  have hmul : ‖s‖ * (N : ℝ) < stateC1 G.radius G.gevrey := by
    rwa [lt_div_iff₀ hNpos] at hs
  simpa [mul_comm] using hmul

private def invCoeff {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ} {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (zin : ComplexSpace a → ℂ)
    (k : ℕ) (z : ℂ) (w : ComplexSpace a) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun s => truncState G zin (k + 1) s z w) 0

private theorem invCoeff_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    (k : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => invCoeff G zin k p.1 p.2)
      (Metric.ball 0 G.formalRadius ×ˢ room) := by
  intro p₀ hp₀
  have hp := Set.mem_prod.mp hp₀
  have hz : ‖p₀.1‖ < G.formalRadius := by
    rw [Metric.mem_ball, dist_zero_right] at hp
    exact hp.1
  have hw : p₀.2 ∈ room := hp.2
  have hmem : ((0 : ℂ), p₀) ∈ {q : ℂ × (ℂ × ComplexSpace a) |
      ((k + 1 : ℕ) : ℝ) * ‖q.1‖ < stateC1 G.radius G.gevrey ∧
        ‖q.2.1‖ < G.formalRadius ∧ q.2.2 ∈ room} := by
    refine ⟨?_, hz, hw⟩
    simp only [norm_zero, mul_zero]
    exact stateC1_pos G.radius_pos G.one_le_gevrey
  have hder := analytic_iteratedDeriv
    {q : ℂ × (ℂ × ComplexSpace a) |
      ((k + 1 : ℕ) : ℝ) * ‖q.1‖ < stateC1 G.radius G.gevrey ∧
        ‖q.2.1‖ < G.formalRadius ∧ q.2.2 ∈ room}
    (isOpen_seriesDom hroom (k + 1) (stateC1 G.radius G.gevrey) G.formalRadius) k
    (fun q => truncState G zin (k + 1) q.1 q.2.1 q.2.2)
    (trunc_joint_analytic hroom G hzin hzc hsmall0 (by omega)) p₀ hmem
  simpa [invCoeff, smul_eq_mul] using
    hder.fun_const_smul (c := (k.factorial : ℂ)⁻¹)

private theorem invCoeff_norm {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    (k : ℕ) {z : ℂ} {w : ComplexSpace a} (hz : ‖z‖ < G.formalRadius) (hw : w ∈ room) :
    ‖invCoeff G zin k z w‖ ≤
      (max 1 (max ((‖G.center‖ + G.radius) * Real.exp 1)
        (2 * Real.exp 1 / stateC1 G.radius G.gevrey))) ^ (k + 1) * (k.factorial : ℝ) := by
  let B : ℝ := ‖G.center‖ + G.radius
  let c₁ : ℝ := stateC1 G.radius G.gevrey
  let N : ℕ := k + 1
  let rad : ℝ := c₁ / (2 * (N : ℝ))
  let g : ℝ := max 1 (max (B * Real.exp 1) (2 * Real.exp 1 / c₁))
  have hρ : 0 < G.radius := G.radius_pos
  have hB : 0 < B := by linarith [norm_nonneg G.center]
  have hc₁ : 0 < c₁ := stateC1_pos hρ G.one_le_gevrey
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hc0 : c₁ ≠ 0 := hc₁.ne'
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hrad : 0 < rad := by positivity
  have hrad_lt : rad < c₁ / (N : ℝ) := by
    rw [show rad = c₁ / (2 * (N : ℝ)) by rfl]
    rw [div_lt_div_iff₀ (by positivity) hNpos]
    nlinarith
  let f : ℂ → ℂ := fun s => truncState G zin N s z w
  have hd_big : DifferentiableOn ℂ f (Metric.ball 0 (c₁ / N)) := by
    simpa [f, c₁, N] using trunc_slice_diff hroom G hzin hzc hsmall0
      (by omega : 1 ≤ N) hz hw
  have hDC : DiffContOnCl ℂ f (Metric.ball 0 rad) := by
    refine ⟨hd_big.mono (Metric.ball_subset_ball hrad_lt.le), ?_⟩
    exact (hd_big.mono (fun ζ hζ => Metric.closedBall_subset_ball hrad_lt
      (Metric.closure_ball_subset_closedBall hζ))).continuousOn
  have hhalf : (N : ℝ) * rad = c₁ / 2 := by
    rw [show rad = c₁ / (2 * (N : ℝ)) by rfl]
    field_simp
  have hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) rad, ‖f ζ‖ ≤ B := by
    intro ζ hζ
    have hzn : ‖ζ‖ = rad := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hs : (N : ℝ) * ‖ζ‖ < c₁ := by rw [hzn, hhalf]; linarith
    have hspec := trunc_on_small G hzc hsmall0 (by omega : 1 ≤ N) hs hz hw
    have htri : ‖f ζ‖ ≤ ‖f ζ - G.center‖ + ‖G.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (f ζ - G.center) G.center
    linarith [hspec.1]
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hrad hDC hC
  have hpow_inv : B / rad ^ k = B * (2 * (N : ℝ) / c₁) ^ k := by
    have hrad_def : rad = c₁ / (2 * (N : ℝ)) := rfl
    rw [hrad_def, div_eq_mul_inv, ← inv_pow, inv_div]
  have hV : ‖invCoeff G zin k z w‖ ≤ B * (2 * (N : ℝ) / c₁) ^ k := by
    have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    calc ‖invCoeff G zin k z w‖
        = ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0‖ := by simp [invCoeff, f, N]
      _ = (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * B / rad ^ k) :=
          mul_le_mul_of_nonneg_left hcauchy (by positivity)
      _ = B / rad ^ k := by field_simp
      _ = B * (2 * (N : ℝ) / c₁) ^ k := hpow_inv
  have hNcast : (N : ℝ) = (k : ℝ) + 1 := by simp [N]
  have hexp : Real.exp 1 ^ (k + 1) = Real.exp 1 * Real.exp 1 ^ k := by rw [pow_succ]; ring
  have hprod : B * (2 * (N : ℝ) / c₁) ^ k ≤
      (B * Real.exp 1) * (2 * Real.exp 1 / c₁) ^ k * (k.factorial : ℝ) := by
    have hsucc := succPow_le_exp_factorial k
    have hcoeff : 0 ≤ B * (2 / c₁) ^ k :=
      mul_nonneg hB.le (pow_nonneg (div_nonneg (by norm_num) hc₁.le) k)
    calc B * (2 * (N : ℝ) / c₁) ^ k
        = B * ((2 / c₁) * (N : ℝ)) ^ k := by ring
      _ = B * (2 / c₁) ^ k * (N : ℝ) ^ k := by rw [mul_pow]; ring
      _ = B * (2 / c₁) ^ k * ((k : ℝ) + 1) ^ k := by rw [hNcast]
      _ ≤ B * (2 / c₁) ^ k * (Real.exp 1 ^ (k + 1) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hsucc hcoeff
      _ = B * (2 / c₁) ^ k * (Real.exp 1 * Real.exp 1 ^ k * (k.factorial : ℝ)) := by rw [hexp]
      _ = (B * Real.exp 1) * ((2 / c₁) * Real.exp 1) ^ k * (k.factorial : ℝ) := by
          rw [show B * (2 / c₁) ^ k * (Real.exp 1 * Real.exp 1 ^ k * (k.factorial : ℝ)) =
              (B * Real.exp 1) * ((2 / c₁) ^ k * Real.exp 1 ^ k) * (k.factorial : ℝ) by ring,
            ← mul_pow]
      _ = (B * Real.exp 1) * (2 * Real.exp 1 / c₁) ^ k * (k.factorial : ℝ) := by
          rw [show (2 / c₁) * Real.exp 1 = 2 * Real.exp 1 / c₁ by ring]
  have hinner : max (B * Real.exp 1) (2 * Real.exp 1 / c₁) ≤ g := le_max_right _ _
  have hBe : B * Real.exp 1 ≤ g := le_trans (le_max_left _ _) hinner
  have h2e : 2 * Real.exp 1 / c₁ ≤ g := le_trans (le_max_right _ _) hinner
  have hpk : (2 * Real.exp 1 / c₁) ^ k ≤ g ^ k :=
    pow_le_pow_left₀ (by positivity) h2e k
  have hmul : (B * Real.exp 1) * (2 * Real.exp 1 / c₁) ^ k ≤ g * g ^ k :=
    mul_le_mul hBe hpk (pow_nonneg (by positivity) k) (le_trans zero_le_one (le_max_left _ _))
  have hgg : g * g ^ k = g ^ (k + 1) := by rw [pow_succ]; ring
  have hfin : (B * Real.exp 1) * (2 * Real.exp 1 / c₁) ^ k * (k.factorial : ℝ) ≤
      g ^ (k + 1) * (k.factorial : ℝ) := by
    rw [← hgg]
    exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hVg : ‖invCoeff G zin k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) := by
    exact le_trans hV (le_trans hprod hfin)
  simpa [g, B, c₁] using hVg

private theorem formal_of_fixed {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hroom : IsOpen room) (hθ₀ : 2 ≤ θ₀)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzin : AnalyticOnNhd ℂ zin room)
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    (F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hFeq : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖F R q z w - G.center‖ ≤ G.radius / 4 ∧
      F R q z w + G.inner R q z w (F R q z w) = zin w) :
    ∃ (innerFormal : ℕ → ℂ → ComplexSpace a → ℂ) (formalRadius g : ℝ),
      4 * r < formalRadius ∧ 1 ≤ g ∧
      (∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
        (Metric.ball 0 formalRadius ×ˢ room)) ∧
      (∀ (k : ℕ) (z : ℂ) (w : ComplexSpace a), ‖z‖ < formalRadius → w ∈ room →
        ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ)) ∧
      ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
        ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
        ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
        ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z →
          w ∈ room → ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
            constant * Real.exp (-(decay * ‖q‖)) := by
  let ρ : ℝ := G.radius
  let C : ℝ := G.gevrey
  let c₁ : ℝ := stateC1 ρ C
  let B : ℝ := ‖G.center‖ + ρ
  let g : ℝ := max 1 (max (B * Real.exp 1) (2 * Real.exp 1 / c₁))
  have hρ : 0 < ρ := G.radius_pos
  have hc₁ : 0 < c₁ := stateC1_pos hρ G.one_le_gevrey
  have hB : 0 < B := by linarith [norm_nonneg G.center]
  have hg : 1 ≤ g := le_max_left _ _
  let innerFormal : ℕ → ℂ → ComplexSpace a → ℂ := fun k z w => invCoeff G zin k z w
  have hIan : ∀ k, AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => innerFormal k p.1 p.2)
      (Metric.ball 0 G.formalRadius ×ˢ room) := by
    intro k
    simpa [innerFormal] using invCoeff_analytic hroom G hzin hzc hsmall0 k
  have hIbd : ∀ k z w, ‖z‖ < G.formalRadius → w ∈ room →
      ‖innerFormal k z w‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) := by
    intro k z w hz hw
    simpa [innerFormal, g, B, c₁, ρ, C] using invCoeff_norm hroom G hzin hzc hsmall0 k hz hw
  obtain ⟨p₀, hp₀, hGf⟩ := G.inner_formal
  refine ⟨innerFormal, G.formalRadius, g, G.formalRadius_gt, hg, hIan, hIbd, ?_⟩
  let proportion₀ : ℝ := min p₀ (c₁ / 4)
  have hprop₀ : 0 < proportion₀ := lt_min hp₀ (by linarith : 0 < c₁ / 4)
  refine ⟨proportion₀, hprop₀, ?_⟩
  intro proportion hppos hple
  have hpp₀ : proportion ≤ p₀ := le_trans hple (min_le_left _ _)
  have hpc : proportion ≤ c₁ / 4 := le_trans hple (min_le_right _ _)
  obtain ⟨decay, constant, hdec, hconst, hrem⟩ := hGf proportion hppos hpp₀
  let decay' : ℝ := min decay (proportion * Real.log 2 / 2)
  let constant' : ℝ := (4 / 3) * constant + 2 * B
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdec' : 0 < decay' := lt_min hdec (by positivity)
  have hconst' : 0 < constant' := by
    simp only [constant']
    positivity
  refine ⟨decay', constant', hdec', hconst', ?_⟩
  intro R q z w hv hw J hJ1 hJ2
  have hz : ‖z‖ < G.formalRadius := by
    have hz2 : ‖z‖ < 2 * r := hv.2.2.1
    have hrpos : 0 < r := by linarith [norm_nonneg z, hz2]
    linarith [hz2, hrpos, G.formalRadius_gt]
  have hqmem := hv.1
  simp only [additiveInnerRoom, Set.mem_ofPred_eq] at hqmem
  have hqbig : 2 < ‖q‖ := lt_of_lt_of_le (by linarith [hθ₀, hqmem.1]) (Complex.re_le_norm q)
  have hJnat : 1 ≤ J := by
    by_contra hlt
    have hJ0 : J = 0 := by omega
    have hzero : proportion * ‖q‖ ≤ 0 := by simpa [hJ0] using hJ1
    linarith [mul_pos hppos (by linarith : 0 < ‖q‖)]
  set s : ℂ := q⁻¹
  have hq0 : 0 < ‖q‖ := by linarith
  have hs_norm : ‖s‖ = ‖q‖⁻¹ := by simp [s, norm_inv]
  have hsJ : (J : ℝ) * ‖s‖ ≤ proportion := by
    rw [hs_norm, ← div_eq_mul_inv, div_le_iff₀ hq0]
    exact hJ2
  have hsJlt : (J : ℝ) * ‖s‖ < c₁ := by linarith
  have hW := trunc_on_small G hzc hsmall0 hJnat hsJlt hz hw
  have hF := hFeq R q z w hv hw
  have hlip := inner_quarter_lip G hsmall hv hw
  have hdist := dist_quarter (f := fun u => G.inner R q z w u)
    (g := fun u => ∑ i ∈ Finset.range J, s ^ i * G.innerFormal i z w u)
    hlip hF.1 hW.1 hF.2 hW.2
  have hWball : truncState G zin J s z w ∈ Metric.ball G.center ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hW.1]
  have hGerr := hrem R q z w (truncState G zin J s z w) hv hw hWball J hJ1 hJ2
  have hsumeq : ∑ i ∈ Finset.range J, s ^ i * G.innerFormal i z w (truncState G zin J s z w) =
      ∑ k ∈ Finset.range J, G.innerFormal k z w (truncState G zin J s z w) * q⁻¹ ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [s]
    ring
  have hclose : ‖G.inner R q z w (truncState G zin J s z w) -
      ∑ i ∈ Finset.range J, s ^ i * G.innerFormal i z w (truncState G zin J s z w)‖ ≤
      constant * Real.exp (-(decay * ‖q‖)) := by
    rw [hsumeq]
    simpa [s] using hGerr
  have hFW : ‖F R q z w - truncState G zin J s z w‖ ≤
      (4 / 3) * constant * Real.exp (-(decay * ‖q‖)) := by
    calc ‖F R q z w - truncState G zin J s z w‖
        ≤ (4 / 3) * ‖G.inner R q z w (truncState G zin J s z w) -
            ∑ i ∈ Finset.range J, s ^ i * G.innerFormal i z w (truncState G zin J s z w)‖ := hdist
      _ ≤ (4 / 3) * (constant * Real.exp (-(decay * ‖q‖))) :=
          mul_le_mul_of_nonneg_left hclose (by norm_num)
      _ = (4 / 3) * constant * Real.exp (-(decay * ‖q‖)) := by ring
  let radT : ℝ := c₁ / (2 * (J : ℝ))
  have hradT : 0 < radT := by positivity
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hrad_lt : radT < c₁ / (J : ℝ) := by
    rw [show radT = c₁ / (2 * (J : ℝ)) by rfl, div_lt_div_iff₀ (by positivity) hJpos]
    nlinarith
  have hdW : DifferentiableOn ℂ (fun t => truncState G zin J t z w) (Metric.ball 0 (c₁ / J)) :=
    trunc_slice_diff hroom G hzin hzc hsmall0 hJnat hz hw
  have hJle : (J : ℝ) ≤ (c₁ / 4) * ‖q‖ := by
    calc (J : ℝ) ≤ proportion * ‖q‖ := hJ2
      _ ≤ (c₁ / 4) * ‖q‖ := mul_le_mul_of_nonneg_right hpc (norm_nonneg _)
  have hsle : ‖s‖ ≤ radT / 2 := by
    have hradhalf : radT / 2 = c₁ / (4 * (J : ℝ)) := by
      rw [show radT = c₁ / (2 * (J : ℝ)) by rfl]
      field_simp
      ring
    rw [hs_norm, hradhalf, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (J : ℝ))]
    have h4 : 4 * (J : ℝ) ≤ c₁ * ‖q‖ := by nlinarith [hJle]
    calc ‖q‖⁻¹ * (4 * (J : ℝ)) = (4 * (J : ℝ)) / ‖q‖ := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ c₁ := by rwa [div_le_iff₀ hq0]
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) radT, ‖truncState G zin J ζ z w‖ ≤ B := by
    intro ζ hζ
    have hzn : ‖ζ‖ = radT := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
    have hmul : (J : ℝ) * radT = c₁ / 2 := by
      rw [show radT = c₁ / (2 * (J : ℝ)) by rfl]; field_simp
    have hsζ : (J : ℝ) * ‖ζ‖ < c₁ := by rw [hzn, hmul]; linarith
    have hspec := trunc_on_small G hzc hsmall0 hJnat hsζ hz hw
    have htri : ‖truncState G zin J ζ z w‖ ≤
        ‖truncState G zin J ζ z w - G.center‖ + ‖G.center‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (truncState G zin J ζ z w - G.center) G.center
    linarith [hspec.1]
  have h2B : 0 ≤ 2 * B := mul_nonneg (by norm_num) hB.le
  have htail := taylorTail_le (f := fun t => truncState G zin J t z w) (R := c₁ / (J : ℝ))
    (r := radT) (M := B) (z := s) (J := J) hradT hrad_lt hdW hB.le hsphere hsle
  have hcoef : ∀ k, k < J → iteratedDeriv k (fun t => truncState G zin J t z w) 0 =
      iteratedDeriv k (fun t => truncState G zin (k + 1) t z w) 0 := by
    intro k hk
    have hM1 : 1 ≤ k + 1 := by omega
    have hMN : k + 1 ≤ J := by omega
    have hBd : DifferentiableOn ℂ (fun t => truncState G zin (k + 1) t z w)
        (Metric.ball 0 (c₁ / (J : ℝ))) := by
      have hbig := trunc_slice_diff hroom G hzin hzc hsmall0 hM1 hz hw
      have hsub : Metric.ball (0 : ℂ) (c₁ / (J : ℝ)) ⊆
          Metric.ball (0 : ℂ) (stateC1 G.radius G.gevrey / ((k + 1 : ℕ) : ℝ)) := by
        apply Metric.ball_subset_ball
        have hposk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < k + 1 by omega)
        have hMNcast : ((k + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hMN
        have hc₁def : c₁ = stateC1 G.radius G.gevrey := by simp [c₁, ρ, C]
        rw [← hc₁def]
        exact div_le_div_of_nonneg_left hc₁.le hposk hMNcast
      exact hbig.mono hsub
    exact coeff_local (T := fun i u => G.innerFormal i z w u)
      (A := fun t => truncState G zin J t z w)
      (B := fun t => truncState G zin (k + 1) t z w)
      (c0 := G.center) (v := zin w) (ρ := ρ) (C := C) (c₁ := c₁) (N := J) (M := k + 1)
      hρ G.one_le_gevrey hc₁ stateC1_le_radius stateC1_le_gevrey hM1 hMN
      (fun i => formal_slice_differentiable G hz hw)
      (fun u hu => hsmall0 z w u hz hw (by rw [Metric.mem_ball, dist_eq_norm]; exact hu))
      (fun i u hu => G.innerFormal_bound i z w u hz hw
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hu))
      hdW hBd
      (fun t ht => (trunc_on_small G hzc hsmall0 hJnat ht hz hw).1)
      (fun t ht => (trunc_on_small G hzc hsmall0 hM1 ht hz hw).1)
      (fun t ht => (trunc_on_small G hzc hsmall0 hJnat ht hz hw).2)
      (fun t ht => (trunc_on_small G hzc hsmall0 hM1 ht hz hw).2) (by omega)
  have hTaylor : ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * s ^ k *
      iteratedDeriv k (fun t => truncState G zin J t z w) 0 =
      ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [innerFormal, invCoeff, hcoef k hk]
    ring
  have hqratio : ‖s‖ / radT ≤ 1 / 2 := by rw [div_le_iff₀ hradT]; linarith [hsle]
  have hpowle : (‖s‖ / radT) ^ J ≤ ((1 : ℝ) / 2) ^ J :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hradT.le) hqratio J
  have hhalf : ((1 : ℝ) / 2) ^ J = Real.exp (-(J : ℝ) * Real.log 2) := by
    have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ J := by positivity
    rw [← Real.exp_log hpos]
    congr 1
    rw [Real.log_pow, show ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hJge : proportion * ‖q‖ / 2 ≤ (J : ℝ) := by linarith [hJ1]
  have hexpJ : Real.exp (-(J : ℝ) * Real.log 2) ≤
      Real.exp (-(proportion * Real.log 2 / 2) * ‖q‖) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hJge hlog.le
    linarith
  have hWT : ‖truncState G zin J s z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k‖ ≤
      2 * B * Real.exp (-(proportion * Real.log 2 / 2) * ‖q‖) := by
    calc ‖truncState G zin J s z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k‖
        = ‖truncState G zin J s z w - ∑ k ∈ Finset.range J, (k.factorial : ℂ)⁻¹ * s ^ k *
            iteratedDeriv k (fun t => truncState G zin J t z w) 0‖ := by rw [hTaylor]
      _ ≤ 2 * B * (‖s‖ / radT) ^ J := htail
      _ ≤ 2 * B * ((1 : ℝ) / 2) ^ J :=
          mul_le_mul_of_nonneg_left hpowle h2B
      _ = 2 * B * Real.exp (-(J : ℝ) * Real.log 2) := by rw [hhalf]
      _ ≤ 2 * B * Real.exp (-(proportion * Real.log 2 / 2) * ‖q‖) :=
          mul_le_mul_of_nonneg_left hexpJ h2B
  have hsumS : ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k =
      ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k := by simp [s]
  have hexp1 : Real.exp (-(decay * ‖q‖)) ≤ Real.exp (-(decay' * ‖q‖)) := by
    rw [Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg q))
  have hexp2 : Real.exp (-(proportion * Real.log 2 / 2) * ‖q‖) ≤
      Real.exp (-(decay' * ‖q‖)) := by
    rw [Real.exp_le_exp]
    have hle : decay' * ‖q‖ ≤ (proportion * Real.log 2 / 2) * ‖q‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)
    have hneg : -((proportion * Real.log 2 / 2) * ‖q‖) ≤ -(decay' * ‖q‖) := neg_le_neg hle
    have hL : -(proportion * Real.log 2 / 2) * ‖q‖ =
        -((proportion * Real.log 2 / 2) * ‖q‖) :=
      neg_mul (proportion * Real.log 2 / 2) ‖q‖
    exact le_trans (le_of_eq hL) hneg
  have htri : ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖ ≤
      ‖F R q z w - truncState G zin J s z w‖ +
        ‖truncState G zin J s z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k‖ := by
    rw [hsumS]
    have e : F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k =
        (F R q z w - truncState G zin J s z w) +
          (truncState G zin J s z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k) := by ring
    rw [e]
    exact norm_add_le _ _
  calc ‖F R q z w - ∑ k ∈ Finset.range J, innerFormal k z w * q⁻¹ ^ k‖
      ≤ ‖F R q z w - truncState G zin J s z w‖ +
          ‖truncState G zin J s z w - ∑ k ∈ Finset.range J, innerFormal k z w * s ^ k‖ := htri
    _ ≤ (4 / 3) * constant * Real.exp (-(decay * ‖q‖)) +
          2 * B * Real.exp (-(proportion * Real.log 2 / 2) * ‖q‖) := add_le_add hFW hWT
    _ ≤ (4 / 3) * constant * Real.exp (-(decay' * ‖q‖)) +
          2 * B * Real.exp (-(decay' * ‖q‖)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (by norm_num) hconst.le)
          · exact mul_le_mul_of_nonneg_left hexp2 h2B
    _ = ((4 / 3) * constant + 2 * B) * Real.exp (-(decay' * ‖q‖)) := by ring
    _ = constant' * Real.exp (-(decay' * ‖q‖)) := by simp only [constant']

private theorem real_le_of_forall_pos {a : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ ε) : a ≤ 0 := by
  by_contra hlt
  have ha : 0 < a := lt_of_not_ge hlt
  linarith [h (a / 2) (by linarith)]

private theorem halfGeom_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i ≤ 2 := by
  have hne : ((1 : ℝ) / 2) ≠ 1 := by norm_num
  rw [geom_sum_eq hne]
  have hden : ((1 : ℝ) / 2) - 1 = -(1 / 2) := by ring
  rw [hden]
  have hnum : (((1 : ℝ) / 2) ^ n - 1) / -(1 / 2) = 2 * (1 - ((1 : ℝ) / 2) ^ n) := by ring
  rw [hnum]
  have hpow : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
  nlinarith

private theorem gevreyTerm_le_aux {g t : ℝ} (hg : 1 ≤ g) (ht : 0 < t) {n : ℕ}
    (hn : (n : ℝ) + 1 ≤ t / (2 * g)) :
    g ^ (n + 2) * ((n + 1).factorial : ℝ) / t ^ (n + 1) ≤
      (1 / 2) * (g ^ (n + 1) * (n.factorial : ℝ) / t ^ n) := by
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hratio : g * ((n : ℝ) + 1) / t ≤ 1 / 2 := by
    rw [div_le_iff₀ ht, show (1 / 2) * t = t / 2 by ring,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h2g : (0 : ℝ) < 2 * g := by positivity
    have hn' : ((n : ℝ) + 1) * (2 * g) ≤ t := by
      rwa [le_div_iff₀ h2g] at hn
    linarith
  have hbase : 0 ≤ g ^ (n + 1) * (n.factorial : ℝ) / t ^ n := by positivity
  calc
    g ^ (n + 2) * ((n + 1).factorial : ℝ) / t ^ (n + 1)
        = (g ^ (n + 1) * (n.factorial : ℝ) / t ^ n) * (g * ((n : ℝ) + 1) / t) := by
          rw [hfac, pow_succ g (n + 1), pow_succ t n]
          field_simp
    _ ≤ (g ^ (n + 1) * (n.factorial : ℝ) / t ^ n) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hratio hbase
    _ = (1 / 2) * (g ^ (n + 1) * (n.factorial : ℝ) / t ^ n) := by ring

private theorem gevreyTerm_ind {g t : ℝ} {J : ℕ} (hg : 1 ≤ g) (ht : 0 < t)
    (hJ : (J : ℝ) ≤ t / (2 * g)) :
    ∀ n : ℕ, n + 1 < J →
      g ^ (n + 2) * ((n + 1).factorial : ℝ) / t ^ (n + 1) ≤
        (g ^ 2 / t) * ((1 : ℝ) / 2) ^ n := by
  intro n hn
  induction n with
  | zero =>
    have hfac : ((0 + 1).factorial : ℝ) = 1 := by simp [Nat.factorial]
    have hl : g ^ (0 + 2) * ((0 + 1).factorial : ℝ) / t ^ (0 + 1) = g ^ 2 / t := by
      rw [hfac]
      simp
    have hrhs : (g ^ 2 / t) * ((1 : ℝ) / 2) ^ 0 = g ^ 2 / t := by simp
    linarith
  | succ n ih =>
    have hn1 : n + 1 < J := by omega
    have ihn := ih hn1
    have hcast : (↑(n + 1) : ℝ) + 1 ≤ t / (2 * g) := by
      calc (↑(n + 1) : ℝ) + 1 = (↑(n + 2) : ℝ) := by norm_cast
        _ ≤ (J : ℝ) := by exact_mod_cast Nat.le_of_lt hn
        _ ≤ t / (2 * g) := hJ
    have hstep := gevreyTerm_le_aux (n := n + 1) hg ht hcast
    calc
      g ^ (n + 1 + 2) * (((n + 1) + 1).factorial : ℝ) / t ^ (n + 1 + 1)
          ≤ (1 / 2) * (g ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) / t ^ (n + 1)) := hstep
      _ ≤ (1 / 2) * ((g ^ 2 / t) * ((1 : ℝ) / 2) ^ n) :=
          mul_le_mul_of_nonneg_left ihn (by norm_num)
      _ = (g ^ 2 / t) * ((1 : ℝ) / 2) ^ (n + 1) := by
          rw [pow_succ]
          ring

private theorem gevreyTail_le {g t : ℝ} {J : ℕ} (hg : 1 ≤ g) (ht : 0 < t)
    (hJ : (J : ℝ) ≤ t / (2 * g)) :
    ∑ k ∈ Finset.Ico 1 J, g ^ (k + 1) * (k.factorial : ℝ) / t ^ k ≤ 2 * g ^ 2 / t := by
  by_cases hJ1 : J ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hJ1, Finset.sum_empty]
    positivity
  · have hterms := gevreyTerm_ind hg ht hJ
    have hsum : ∑ k ∈ Finset.Ico 1 J, g ^ (k + 1) * (k.factorial : ℝ) / t ^ k =
        ∑ n ∈ Finset.range (J - 1),
          g ^ (n + 2) * ((n + 1).factorial : ℝ) / t ^ (n + 1) := by
      rw [Finset.sum_Ico_eq_sum_range
        (fun k => g ^ (k + 1) * (k.factorial : ℝ) / t ^ k) 1 J]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : 1 + n = n + 1 := by omega
      have h2 : n + 1 + 1 = n + 2 := by omega
      simp only [h1, h2]
    calc
      ∑ k ∈ Finset.Ico 1 J, g ^ (k + 1) * (k.factorial : ℝ) / t ^ k
          = ∑ n ∈ Finset.range (J - 1),
              g ^ (n + 2) * ((n + 1).factorial : ℝ) / t ^ (n + 1) := hsum
      _ ≤ ∑ n ∈ Finset.range (J - 1), (g ^ 2 / t) * ((1 : ℝ) / 2) ^ n := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_range] at hn
          exact hterms n (by omega)
      _ = (g ^ 2 / t) * ∑ n ∈ Finset.range (J - 1), ((1 : ℝ) / 2) ^ n := by
          rw [Finset.mul_sum]
      _ ≤ (g ^ 2 / t) * 2 :=
          mul_le_mul_of_nonneg_left (halfGeom_le (J - 1)) (by positivity)
      _ = 2 * g ^ 2 / t := by ring

private theorem series_order0_close {φ : ℕ → ℂ} {value q : ℂ} {g constant decay : ℝ} {J : ℕ}
    (hg : 1 ≤ g) (hq : 0 < ‖q‖) (hJg : (J : ℝ) ≤ ‖q‖ / (2 * g)) (hJpos : 0 < J)
    (hbd : ∀ k, ‖φ k‖ ≤ g ^ (k + 1) * (k.factorial : ℝ))
    (hrem : ‖value - ∑ k ∈ Finset.range J, φ k * q⁻¹ ^ k‖ ≤
      constant * Real.exp (-(decay * ‖q‖))) :
    ‖value - φ 0‖ ≤ constant * Real.exp (-(decay * ‖q‖)) + 2 * g ^ 2 / ‖q‖ := by
  have hsplit : ∑ k ∈ Finset.range J, φ k * q⁻¹ ^ k =
      φ 0 + ∑ k ∈ Finset.Ico 1 J, φ k * q⁻¹ ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hJpos]
    simp
  have hterm : ∀ k ∈ Finset.Ico 1 J,
      ‖φ k * q⁻¹ ^ k‖ ≤ g ^ (k + 1) * (k.factorial : ℝ) / ‖q‖ ^ k := by
    intro k hk
    rw [norm_mul, norm_pow, norm_inv]
    calc ‖φ k‖ * ‖q‖⁻¹ ^ k
        ≤ (g ^ (k + 1) * (k.factorial : ℝ)) * ‖q‖⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right (hbd k) (by positivity)
      _ = g ^ (k + 1) * (k.factorial : ℝ) / ‖q‖ ^ k := by
          rw [inv_pow, ← div_eq_mul_inv]
  have htail : ‖∑ k ∈ Finset.Ico 1 J, φ k * q⁻¹ ^ k‖ ≤ 2 * g ^ 2 / ‖q‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    exact le_trans (Finset.sum_le_sum hterm) (gevreyTail_le hg hq hJg)
  have e : value - φ 0 =
      (value - ∑ k ∈ Finset.range J, φ k * q⁻¹ ^ k) +
        ∑ k ∈ Finset.Ico 1 J, φ k * q⁻¹ ^ k := by
    rw [hsplit]
    ring
  calc ‖value - φ 0‖
      ≤ ‖value - ∑ k ∈ Finset.range J, φ k * q⁻¹ ^ k‖ +
          ‖∑ k ∈ Finset.Ico 1 J, φ k * q⁻¹ ^ k‖ := by
        rw [e]
        exact norm_add_le _ _
    _ ≤ constant * Real.exp (-(decay * ‖q‖)) + 2 * g ^ 2 / ‖q‖ := add_le_add hrem htail

private theorem exists_large_clock (θ₀ prop ε c₁ d₁ g₁ c₂ d₂ g₂ : ℝ)
    (hθ : 0 ≤ θ₀) (hp : 0 < prop) (hε : 0 < ε)
    (hc₁ : 0 ≤ c₁) (hd₁ : 0 < d₁) (hg₁ : 1 ≤ g₁)
    (hc₂ : 0 ≤ c₂) (hd₂ : 0 < d₂) (hg₂ : 1 ≤ g₂) :
    ∃ t : ℝ, θ₀ < t ∧ 2 / prop ≤ t ∧
      c₁ * Real.exp (-(d₁ * t)) ≤ ε / 2 ∧ 2 * g₁ ^ 2 / t ≤ ε / 2 ∧
      c₂ * Real.exp (-(d₂ * t)) ≤ ε / 2 ∧ 2 * g₂ ^ 2 / t ≤ ε / 2 := by
  let A : ℝ := max (4 * g₁ ^ 2 / ε) (Real.log (2 * (c₁ + 1) / ε) / d₁)
  let B : ℝ := max (4 * g₂ ^ 2 / ε) (Real.log (2 * (c₂ + 1) / ε) / d₂)
  let M : ℝ := max θ₀ (max (2 / prop) (max A B))
  let t : ℝ := M + 1
  have htθ : θ₀ < t := by
    have : θ₀ ≤ M := le_max_left _ _
    linarith
  have ht2 : 2 / prop ≤ t := by
    have : 2 / prop ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have htpos : 0 < t := by linarith
  have hAle : A ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hBle : B ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpair : ∀ (c d g : ℝ), 0 ≤ c → 0 < d → 1 ≤ g →
      4 * g ^ 2 / ε ≤ M → Real.log (2 * (c + 1) / ε) / d ≤ M →
      c * Real.exp (-(d * t)) ≤ ε / 2 ∧ 2 * g ^ 2 / t ≤ ε / 2 := by
    intro c d g hc hd hg hpoly hlog
    refine ⟨?_, ?_⟩
    · have harg : 0 < 2 * (c + 1) / ε := by positivity
      have hlogt : Real.log (2 * (c + 1) / ε) ≤ d * t := by
        have : Real.log (2 * (c + 1) / ε) / d ≤ t := by linarith
        rw [div_le_iff₀ hd] at this
        linarith
      have hexp : Real.exp (-(d * t)) ≤ ε / (2 * (c + 1)) := by
        calc Real.exp (-(d * t)) ≤ Real.exp (-Real.log (2 * (c + 1) / ε)) := by
              apply Real.exp_le_exp.mpr
              linarith
          _ = (2 * (c + 1) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg]
          _ = ε / (2 * (c + 1)) := by rw [inv_div]
      calc c * Real.exp (-(d * t)) ≤ (c + 1) * Real.exp (-(d * t)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ ≤ (c + 1) * (ε / (2 * (c + 1))) :=
            mul_le_mul_of_nonneg_left hexp (by linarith)
        _ = ε / 2 := by field_simp
    · have hpoly' : 4 * g ^ 2 ≤ t * ε := by
        have : 4 * g ^ 2 / ε ≤ t := by linarith
        rwa [div_le_iff₀ hε] at this
      rw [div_le_div_iff₀ htpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
  obtain ⟨h1, h2⟩ := hpair c₁ d₁ g₁ hc₁ hd₁ hg₁
    (le_trans (le_max_left _ _) hAle) (le_trans (le_max_right _ _) hAle)
  obtain ⟨h3, h4⟩ := hpair c₂ d₂ g₂ hc₂ hd₂ hg₂
    (le_trans (le_max_left _ _) hBle) (le_trans (le_max_right _ _) hBle)
  exact ⟨t, htθ, ht2, h1, h2, h3, h4⟩

private def invClock (α₀ t : ℝ) (upper : Bool) : ℂ :=
  ⟨t, if upper then |α₀| * t + 1 else -(|α₀| * t + 1)⟩

private theorem invClock_valid {d : ℕ} (hd : 0 < d) {θ₀ α₀ r t : ℝ} {upper : Bool} {z : ℂ}
    (hθ₀ : 2 ≤ θ₀) (ht : θ₀ < t) (hz : ‖z‖ < min r 1) (hr : 0 < r) :
    InnerValid θ₀ α₀ upper d r ‖invClock α₀ t upper‖ (invClock α₀ t upper) z := by
  let q : ℂ := invClock α₀ t upper
  have ht0 : 0 < t := by linarith
  have hre : q.re = t := by simp [q, invClock]
  have hangle : -(α₀ * t) < |α₀| * t + 1 := by
    have hneg : -α₀ ≤ |α₀| := by
      rcases le_or_gt α₀ 0 with hα | hα
      · rw [abs_of_nonpos hα]
      · rw [abs_of_pos hα]
        linarith
    have : -(α₀ * t) ≤ |α₀| * t := by
      have : (-α₀) * t ≤ |α₀| * t := mul_le_mul_of_nonneg_right hneg ht0.le
      simpa [neg_mul] using this
    linarith
  have hqroom : q ∈ additiveInnerRoom θ₀ α₀ upper := by
    simp only [additiveInnerRoom, Set.mem_ofPred_eq]
    refine ⟨by simpa [q, invClock] using ht, ?_⟩
    cases upper <;> simpa [q, invClock, hre] using hangle
  have hqne : q ≠ 0 := by
    intro h0
    cases upper
    · have him : q.im = -(|α₀| * t + 1) := by simp [q, invClock]
      have : |α₀| * t + 1 = 0 := by
        have : q.im = 0 := by simp [h0]
        linarith
      have : 0 ≤ |α₀| * t := mul_nonneg (abs_nonneg _) ht0.le
      linarith
    · have him : q.im = |α₀| * t + 1 := by simp [q, invClock]
      have : q.im = 0 := by simp [h0]
      have : 0 ≤ |α₀| * t := mul_nonneg (abs_nonneg _) ht0.le
      linarith
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hqne
  have hge : t ≤ ‖q‖ := by
    have habs : |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
    have : |q.re| = t := by rw [hre, abs_of_pos ht0]
    linarith
  have hqR : ‖q‖ < 2 * ‖q‖ := by linarith
  have hzr : ‖z‖ < r := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : ‖z‖ < 2 * r := lt_trans hzr (by linarith)
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hpow : ‖z‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg _) hz1 hd.ne'
  have hcap : ‖z‖ ^ d * ‖q‖ < 128 * ‖q‖ := by
    have h1 : ‖z‖ ^ d * ‖q‖ < 1 * ‖q‖ := mul_lt_mul_of_pos_right hpow hqpos
    have h2 : 1 * ‖q‖ ≤ 128 * ‖q‖ := by nlinarith
    exact lt_of_lt_of_le h1 h2
  exact ⟨hqroom, hqR, hz2, hcap⟩

private theorem formal0_state_analytic {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    {w : ComplexSpace a} (hw : w ∈ room) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => stateInv G.center G.radius (fun u => G.innerFormal 0 z w u) (zin w))
      (Metric.ball (0 : ℂ) G.formalRadius) := by
  let ρ : ℝ := G.radius
  have hρ : 0 < ρ := G.radius_pos
  let f : ℂ → ℂ → ℂ := fun z u => G.innerFormal 0 z w u
  let v : ℂ → ℂ := fun _ => zin w
  refine analyticOn_stateInv Metric.isOpen_ball hρ (by positivity)
    (by linarith : ρ / 16 + ρ / 8 < ρ / 4) f v ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have hy' := Set.mem_prod.mp hy
    have hz : ‖y.1‖ < G.formalRadius := by
      rw [Metric.mem_ball, dist_zero_right] at hy'
      exact hy'.1
    have hmem : (y.1, w, y.2) ∈ Metric.ball (0 : ℂ) G.formalRadius ×ˢ room ×ˢ
        Metric.ball G.center G.radius := by
      refine ⟨?_, hw, hy'.2⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hz
    have hmap : AnalyticAt ℂ (fun t : ℂ × ℂ => (t.1, w, t.2)) y :=
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have hcomp := AnalyticAt.comp_of_eq
      (f := fun t : ℂ × ℂ => (t.1, w, t.2))
      (g := fun p : ℂ × ComplexSpace a × ℂ => G.innerFormal 0 p.1 p.2.1 p.2.2)
      (G.innerFormal_analytic 0 (y.1, w, y.2) hmem) hmap rfl
    have hfun : ((fun p : ℂ × ComplexSpace a × ℂ => G.innerFormal 0 p.1 p.2.1 p.2.2) ∘
        fun t : ℂ × ℂ => (t.1, w, t.2)) = fun t => f t.1 t.2 := by
      ext t
      simp [f, Function.comp]
    rw [hfun] at hcomp
    exact hcomp
  · intro z hz
    exact analyticAt_const
  · intro z hz u hu
    exact hsmall0 z w u (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz) hw hu
  · intro z hz
    exact hzc w hw
  · intro z hz a b ha hb
    have hz' : ‖z‖ < G.formalRadius := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz
    exact small_lip hρ (formal_slice_differentiable G hz' hw)
      (fun t ht => hsmall0 z w t hz' hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) ha hb
  · intro z hz u hu
    have hz' : ‖z‖ < G.formalRadius := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz
    exact (small_deriv hρ (formal_slice_differentiable G hz' hw)
      (fun t ht => hsmall0 z w t hz' hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) hu).trans
      (by norm_num)

private theorem order0_small_eq {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hθ₀ : 2 ≤ θ₀) (hr : 0 < r)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    (F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hFeq : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖F R q z w - G.center‖ ≤ G.radius / 4 ∧
        F R q z w + G.inner R q z w (F R q z w) = zin w)
    (I : SlowChargeInner d r θ₀ α₀ room upper)
    (hI : ∀ R q z w, I.inner R q z w = F R q z w)
    {z : ℂ} {w : ComplexSpace a} (hz : ‖z‖ < min r 1) (hw : w ∈ room) :
    I.innerFormal 0 z w =
      stateInv G.center G.radius (fun u => G.innerFormal 0 z w u) (zin w) := by
  let ρ : ℝ := G.radius
  let c : ℂ := G.center
  have hρ : 0 < ρ := G.radius_pos
  let gI : ℝ := I.gevrey
  let gG : ℝ := G.gevrey
  have hgI : 1 ≤ gI := I.one_le_gevrey
  have hgG : 1 ≤ gG := G.one_le_gevrey
  obtain ⟨pI, hpI, hIf⟩ := I.inner_formal
  obtain ⟨pG, hpG, hGf⟩ := G.inner_formal
  let prop : ℝ := min pI (min pG (min (1 / (2 * gI)) (1 / (2 * gG))))
  have hprop : 0 < prop := by
    have hI2 : 0 < 1 / (2 * gI) := by positivity
    have hG2 : 0 < 1 / (2 * gG) := by positivity
    exact lt_min hpI (lt_min hpG (lt_min hI2 hG2))
  have hpI' : prop ≤ pI := min_le_left _ _
  have hpG' : prop ≤ pG := le_trans (min_le_right _ _) (min_le_left _ _)
  have hp_gI : prop ≤ 1 / (2 * gI) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp_gG : prop ≤ 1 / (2 * gG) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨dI, cI, hdI, hcI, hremI⟩ := hIf prop hprop hpI'
  obtain ⟨dG, cG, hdG, hcG, hremG⟩ := hGf prop hprop hpG'
  have hzI : ‖z‖ < I.formalRadius := by
    have hzr : ‖z‖ < r := lt_of_lt_of_le hz (min_le_left _ _)
    exact lt_trans hzr (by linarith [I.formalRadius_gt])
  have hzG : ‖z‖ < G.formalRadius := by
    have hzr : ‖z‖ < r := lt_of_lt_of_le hz (min_le_left _ _)
    exact lt_trans hzr (by linarith [G.formalRadius_gt])
  let a0 : ℂ := I.innerFormal 0 z w
  have hnear : ∀ ε : ℝ, 0 < ε → ∃ q : ℂ,
      InnerValid θ₀ α₀ upper d r ‖q‖ q z ∧
      ‖F ‖q‖ q z w - a0‖ ≤ ε ∧
      ‖G.inner ‖q‖ q z w (F ‖q‖ q z w) - G.innerFormal 0 z w (F ‖q‖ q z w)‖ ≤ ε := by
    intro ε hε
    obtain ⟨t, htθ, ht2, hIe, hIt, hGe, hGt⟩ :=
      exists_large_clock θ₀ prop ε cI dI gI cG dG gG
        (by linarith) hprop hε hcI.le hdI hgI hcG.le hdG hgG
    have heI : cI * Real.exp (-(dI * t)) + 2 * gI ^ 2 / t ≤ ε := by linarith
    have heG : cG * Real.exp (-(dG * t)) + 2 * gG ^ 2 / t ≤ ε := by linarith
    let q : ℂ := invClock α₀ t upper
    have hv : InnerValid θ₀ α₀ upper d r ‖q‖ q z := invClock_valid hd hθ₀ htθ hz hr
    have ht0 : 0 < t := by linarith
    have hge : t ≤ ‖q‖ := by
      have habs : |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
      have hre : q.re = t := by simp [q, invClock]
      have : |q.re| = t := by rw [hre, abs_of_pos ht0]
      linarith
    have hqpos : 0 < ‖q‖ := lt_of_lt_of_le ht0 hge
    have hx : (2 : ℝ) ≤ prop * ‖q‖ := by
      have hpt : prop * (2 / prop) = 2 := by field_simp
      have : 2 ≤ prop * t := by
        have := mul_le_mul_of_nonneg_left ht2 hprop.le
        linarith [hpt]
      exact le_trans this (mul_le_mul_of_nonneg_left hge hprop.le)
    let J : ℕ := Nat.floor (prop * ‖q‖)
    have hJle : (J : ℝ) ≤ prop * ‖q‖ := Nat.floor_le (by positivity)
    have hJge : prop * ‖q‖ ≤ 2 * (J : ℝ) := by
      have hlt : prop * ‖q‖ - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
      have h2 : prop * ‖q‖ ≤ 2 * (prop * ‖q‖ - 1) := by linarith
      have hlt2 : 2 * (prop * ‖q‖ - 1) < 2 * (J : ℝ) := by linarith
      exact le_of_lt (lt_of_le_of_lt h2 hlt2)
    have hJpos : 0 < J := by
      have h2 : 2 ≤ J := Nat.le_floor hx
      omega
    have hJgI : (J : ℝ) ≤ ‖q‖ / (2 * gI) := by
      calc (J : ℝ) ≤ prop * ‖q‖ := hJle
        _ ≤ (1 / (2 * gI)) * ‖q‖ := mul_le_mul_of_nonneg_right hp_gI (norm_nonneg _)
        _ = ‖q‖ / (2 * gI) := by ring
    have hJgG : (J : ℝ) ≤ ‖q‖ / (2 * gG) := by
      calc (J : ℝ) ≤ prop * ‖q‖ := hJle
        _ ≤ (1 / (2 * gG)) * ‖q‖ := mul_le_mul_of_nonneg_right hp_gG (norm_nonneg _)
        _ = ‖q‖ / (2 * gG) := by ring
    have hremI' : ‖F ‖q‖ q z w - ∑ k ∈ Finset.range J, I.innerFormal k z w * q⁻¹ ^ k‖ ≤
        cI * Real.exp (-(dI * ‖q‖)) := by
      simpa [hI] using hremI ‖q‖ q z w hv.1 hv.2.1 hv.2.2.1 hw hv.2.2.2 J hJge hJle
    have hFI := series_order0_close (φ := fun k => I.innerFormal k z w)
      (value := F ‖q‖ q z w) hgI hqpos hJgI hJpos
      (fun k => I.innerFormal_bound k z w hzI hw) hremI'
    have hFs := hFeq ‖q‖ q z w hv hw
    have hFball : F ‖q‖ q z w ∈ Metric.ball c ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hremG' := hremG ‖q‖ q z w (F ‖q‖ q z w) hv hw hFball J hJge hJle
    have hFG := series_order0_close
      (φ := fun k => G.innerFormal k z w (F ‖q‖ q z w))
      (value := G.inner ‖q‖ q z w (F ‖q‖ q z w)) hgG hqpos hJgG hJpos
      (fun k => G.innerFormal_bound k z w (F ‖q‖ q z w) hzG hw hFball) hremG'
    have hexpI : cI * Real.exp (-(dI * ‖q‖)) ≤ cI * Real.exp (-(dI * t)) := by
      apply mul_le_mul_of_nonneg_left _ hcI.le
      rw [Real.exp_le_exp]
      have : dI * t ≤ dI * ‖q‖ := mul_le_mul_of_nonneg_left hge hdI.le
      linarith
    have hdivI : 2 * gI ^ 2 / ‖q‖ ≤ 2 * gI ^ 2 / t := by
      rw [div_le_div_iff₀ hqpos ht0]
      nlinarith
    have hexpG : cG * Real.exp (-(dG * ‖q‖)) ≤ cG * Real.exp (-(dG * t)) := by
      apply mul_le_mul_of_nonneg_left _ hcG.le
      rw [Real.exp_le_exp]
      have : dG * t ≤ dG * ‖q‖ := mul_le_mul_of_nonneg_left hge hdG.le
      linarith
    have hdivG : 2 * gG ^ 2 / ‖q‖ ≤ 2 * gG ^ 2 / t := by
      rw [div_le_div_iff₀ hqpos ht0]
      nlinarith
    have hcloseI : ‖F ‖q‖ q z w - a0‖ ≤ ε := by
      calc ‖F ‖q‖ q z w - a0‖
          ≤ cI * Real.exp (-(dI * ‖q‖)) + 2 * gI ^ 2 / ‖q‖ := hFI
        _ ≤ cI * Real.exp (-(dI * t)) + 2 * gI ^ 2 / t := add_le_add hexpI hdivI
        _ ≤ ε := heI
    have hcloseG : ‖G.inner ‖q‖ q z w (F ‖q‖ q z w) -
        G.innerFormal 0 z w (F ‖q‖ q z w)‖ ≤ ε := by
      calc ‖G.inner ‖q‖ q z w (F ‖q‖ q z w) - G.innerFormal 0 z w (F ‖q‖ q z w)‖
          ≤ cG * Real.exp (-(dG * ‖q‖)) + 2 * gG ^ 2 / ‖q‖ := hFG
        _ ≤ cG * Real.exp (-(dG * t)) + 2 * gG ^ 2 / t := add_le_add hexpG hdivG
        _ ≤ ε := heG
    exact ⟨q, hv, hcloseI, hcloseG⟩
  have ha0_quarter : ‖a0 - c‖ ≤ ρ / 4 := by
    have hε : ∀ ε : ℝ, 0 < ε → ‖a0 - c‖ ≤ ρ / 4 + ε := by
      intro ε hε
      obtain ⟨q, hv, hFclose, -⟩ := hnear ε hε
      have hFs := hFeq ‖q‖ q z w hv hw
      calc ‖a0 - c‖ ≤ ‖a0 - F ‖q‖ q z w‖ + ‖F ‖q‖ q z w - c‖ := by
            have e : a0 - c = (a0 - F ‖q‖ q z w) + (F ‖q‖ q z w - c) := by ring
            rw [e]
            exact norm_add_le _ _
        _ ≤ ε + ρ / 4 := by
            rw [norm_sub_rev a0 (F ‖q‖ q z w)]
            linarith
        _ = ρ / 4 + ε := by ring
    have : ‖a0 - c‖ - ρ / 4 ≤ 0 :=
      real_le_of_forall_pos fun ε' hε' => by linarith [hε ε' hε']
    linarith
  have ha0_eq : a0 + G.innerFormal 0 z w a0 = zin w := by
    have herr : ∀ ε : ℝ, 0 < ε → ‖a0 + G.innerFormal 0 z w a0 - zin w‖ ≤ ε := by
      intro ε hε
      let δ : ℝ := 4 * ε / 9
      have hδ : 0 < δ := by positivity
      obtain ⟨q, hv, hFclose, hGclose⟩ := hnear δ hδ
      have hFs := hFeq ‖q‖ q z w hv hw
      set u : ℂ := F ‖q‖ q z w
      have hu : ‖u - c‖ ≤ ρ / 4 := hFs.1
      have hlip := small_lip hρ (formal_slice_differentiable G hzG hw)
        (fun t ht => hsmall0 z w t hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht))
        ha0_quarter hu
      have halg : a0 + G.innerFormal 0 z w a0 - zin w =
          (a0 - u) + (G.innerFormal 0 z w a0 - G.innerFormal 0 z w u) +
            (G.innerFormal 0 z w u - G.inner ‖q‖ q z w u) := by
        have : zin w = u + G.inner ‖q‖ q z w u := hFs.2.symm
        rw [this]
        ring
      have hsum : ‖(a0 - u) + (G.innerFormal 0 z w a0 - G.innerFormal 0 z w u) +
          (G.innerFormal 0 z w u - G.inner ‖q‖ q z w u)‖ ≤
          ‖a0 - u‖ + ‖G.innerFormal 0 z w a0 - G.innerFormal 0 z w u‖ +
            ‖G.innerFormal 0 z w u - G.inner ‖q‖ q z w u‖ := by
        refine le_trans (norm_add_le _ _) ?_
        exact add_le_add (norm_add_le _ _) le_rfl
      have h1 : ‖a0 - u‖ ≤ δ := by
        rw [norm_sub_rev]
        exact hFclose
      have h3 : ‖G.innerFormal 0 z w u - G.inner ‖q‖ q z w u‖ ≤ δ := by
        rw [norm_sub_rev]
        exact hGclose
      have hnine : (9 / 4 : ℝ) * δ = ε := by
        simp only [δ]
        field_simp
      calc ‖a0 + G.innerFormal 0 z w a0 - zin w‖
          = ‖(a0 - u) + (G.innerFormal 0 z w a0 - G.innerFormal 0 z w u) +
              (G.innerFormal 0 z w u - G.inner ‖q‖ q z w u)‖ := by rw [halg]
        _ ≤ ‖a0 - u‖ + ‖G.innerFormal 0 z w a0 - G.innerFormal 0 z w u‖ +
              ‖G.innerFormal 0 z w u - G.inner ‖q‖ q z w u‖ := hsum
        _ ≤ δ + (1 / 4) * δ + δ := by nlinarith [hlip, h1, h3]
        _ = (9 / 4) * δ := by ring
        _ = ε := hnine
    exact sub_eq_zero.mp <| norm_eq_zero.mp <|
      le_antisymm (real_le_of_forall_pos herr) (norm_nonneg _)
  let f0 : ℂ → ℂ := fun u => G.innerFormal 0 z w u
  have hex : ∃ u, ‖u - c‖ ≤ ρ / 4 ∧ u + f0 u = zin w := by
    have hM : ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖f0 u‖ ≤ ρ / 8 := by
      intro u hu
      exact hsmall0 z w u hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hlip : ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 →
        ‖f0 a - f0 b‖ ≤ (1 / 4) * ‖a - b‖ :=
      fun a b ha hb => small_lip hρ (formal_slice_differentiable G hzG hw)
        (fun t ht => hsmall0 z w t hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) ha hb
    exact exists_quarter hρ (by positivity) hM hlip (by linarith [hzc w hw])
  obtain ⟨hUn, hUeq⟩ := stateInv_spec (f := f0) (v := zin w) hex
  have hlip : ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 →
      ‖f0 a - f0 b‖ ≤ (1 / 4) * ‖a - b‖ :=
    fun a b ha hb => small_lip hρ (formal_slice_differentiable G hzG hw)
      (fun t ht => hsmall0 z w t hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) ha hb
  exact unique_quarter hlip ha0_quarter hUn ha0_eq hUeq

private theorem order0_extend {a : ℕ} {d : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : 0 < r)
    (G : SlowChargeInnerParam d r θ₀ α₀ room upper) {zin : ComplexSpace a → ℂ}
    (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    (I : SlowChargeInner d r θ₀ α₀ room upper)
    (hsmall_eq : ∀ z w, ‖z‖ < min r 1 → w ∈ room →
      I.innerFormal 0 z w =
        stateInv G.center G.radius (fun u => G.innerFormal 0 z w u) (zin w))
    {z : ℂ} {w : ComplexSpace a}
    (hz : ‖z‖ < min I.formalRadius G.formalRadius) (hw : w ∈ room) :
    ‖I.innerFormal 0 z w - G.center‖ ≤ G.radius / 4 ∧
      I.innerFormal 0 z w + G.innerFormal 0 z w (I.innerFormal 0 z w) = zin w := by
  let ρ : ℝ := G.radius
  let c : ℂ := G.center
  have hρ : 0 < ρ := G.radius_pos
  let ρf : ℝ := min I.formalRadius G.formalRadius
  have hρf : 0 < ρf := by
    have : 4 * r < ρf := lt_min I.formalRadius_gt G.formalRadius_gt
    linarith
  let U : Set ℂ := Metric.ball 0 ρf
  have hpre : IsPreconnected U := (convex_ball (0 : ℂ) ρf).isPreconnected
  have hfI : AnalyticOnNhd ℂ (fun ζ => I.innerFormal 0 ζ w) U := by
    intro ζ0 hζ0
    have hζ0' : ζ0 ∈ Metric.ball (0 : ℂ) I.formalRadius :=
      Metric.ball_subset_ball (min_le_left _ _) hζ0
    have hmap : AnalyticAt ℂ (fun ζ : ℂ => (ζ, w)) ζ0 := analyticAt_id.prod analyticAt_const
    have hmem : (ζ0, w) ∈ Metric.ball 0 I.formalRadius ×ˢ room := ⟨hζ0', hw⟩
    have hcomp := AnalyticAt.comp_of_eq
      (f := fun ζ : ℂ => (ζ, w))
      (g := fun p : ℂ × ComplexSpace a => I.innerFormal 0 p.1 p.2)
      (I.innerFormal_analytic 0 (ζ0, w) hmem) hmap rfl
    have hfun : ((fun p : ℂ × ComplexSpace a => I.innerFormal 0 p.1 p.2) ∘ fun ζ => (ζ, w)) =
        fun ζ => I.innerFormal 0 ζ w := by
      ext ζ
      rfl
    rw [hfun] at hcomp
    exact hcomp
  have hfU : AnalyticOnNhd ℂ
      (fun ζ => stateInv G.center G.radius (fun u => G.innerFormal 0 ζ w u) (zin w)) U :=
    (formal0_state_analytic G hzc hsmall0 hw).mono (Metric.ball_subset_ball (min_le_right _ _))
  have hmin : 0 < min r 1 := lt_min hr one_pos
  have heq_small : EqOn (fun ζ => I.innerFormal 0 ζ w)
      (fun ζ => stateInv G.center G.radius (fun u => G.innerFormal 0 ζ w u) (zin w))
      (Metric.ball 0 (min r 1)) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact hsmall_eq ζ w hζ hw
  have hev : (fun ζ => I.innerFormal 0 ζ w) =ᶠ[nhds (0 : ℂ)]
      (fun ζ => stateInv G.center G.radius (fun u => G.innerFormal 0 ζ w u) (zin w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hmin)] with ζ hζ
    exact heq_small hζ
  have hident := hfI.eqOn_of_preconnected_of_eventuallyEq hfU hpre (Metric.mem_ball_self hρf) hev
  have hzG : ‖z‖ < G.formalRadius := lt_of_lt_of_le hz (min_le_right _ _)
  let f0 : ℂ → ℂ := fun u => G.innerFormal 0 z w u
  have hex : ∃ u, ‖u - c‖ ≤ ρ / 4 ∧ u + f0 u = zin w := by
    have hM : ∀ u, ‖u - c‖ ≤ ρ / 4 → ‖f0 u‖ ≤ ρ / 8 := by
      intro u hu
      exact hsmall0 z w u hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    have hlip : ∀ a b, ‖a - c‖ ≤ ρ / 4 → ‖b - c‖ ≤ ρ / 4 →
        ‖f0 a - f0 b‖ ≤ (1 / 4) * ‖a - b‖ :=
      fun a b ha hb => small_lip hρ (formal_slice_differentiable G hzG hw)
        (fun t ht => hsmall0 z w t hzG hw (by rw [Metric.mem_ball, dist_eq_norm]; exact ht)) ha hb
    exact exists_quarter hρ (by positivity) hM hlip (by linarith [hzc w hw])
  obtain ⟨hn, heq⟩ := stateInv_spec (f := f0) (v := zin w) hex
  have hzeq : I.innerFormal 0 z w =
      stateInv G.center G.radius (fun u => G.innerFormal 0 z w u) (zin w) :=
    hident (by rw [Metric.mem_ball, dist_zero_right]; exact hz)
  rw [hzeq]
  exact ⟨hn, heq⟩

/-- If `u ↦ u + G(u)` is a small perturbation of the identity on the state disc (`G` a parametric inner family bounded by `ρ/8`, as the pure-left transformation is, `pure_left_small`), the
solution `u` of `u + G(u) = z_in` (for a bounded-argument value `z_in` within `ρ/16` of the center) is an inner factor, linked to the
actual solution of the actual equation; its formal value of order `0` solves the formal equation of order `0` in the quarter disc.
Proof sketch: fixed point `u = z_in - G(u)` on `closedBall center (ρ/4)`: a `1/6`-contraction since `‖∂_u G‖ ≤ (ρ/8)/(3ρ/4)` there
(Cauchy in `u` on discs of radius `3ρ/4` inside the state disc, `hsmall`), mapping the ball into itself (`ρ/16 + ρ/8 < ρ/4`); define `F R q z w :=` the fixed point
(`ContractingWith.fixedPoint` or `Classical.choose` of the unique solution). Analytic in `(q, z, w)`: the analytic implicit function theorem
for `(p, u) ↦ u + G(p, u) - zin(w)` (`∂_u = 1 + O(1/4)` invertible), as in `exists_lateral_inverse` (AdditiveA/Pending/LateralInverse.lean)
and uniqueness. Bound: `‖F - center‖ ≤ ρ/4`. Anchor: `‖F_R - F_{R'}‖ ≤ (4/3) ‖G_R(F_{R'}) - G_{R'}(F_{R'})‖`. Formal: the formal inverse of
`u + ∑_k s^k G_k(u)` order by order (`AdditiveA.exists_gevrey_inverse`-type, GevreyInverse.lean, with the parameter `z`), remainder by the
contraction (`‖F - F^{<J}‖ ≤ (4/3) ‖F^{<J} + G(F^{<J}) - zin‖`). Link: on the wide room `InnerValid θ₀ α₀ upper d r R q ζ₀` holds (`AdditiveA.chargeArguments_wide` and `hr`), and the
actual solution `h` of `h + g(h) = zin` vs `F`: `(4/3) ‖g(F) - G(F)‖`.
`exists_slowChargeInner_of_family` gives the record. The formal value of order `0` is the fixed point of `u ↦ zin - G.innerFormal 0 z w u`
on `closedBall center (ρ/4)` (`hsmall0`, a contraction by the Cauchy estimate as above), on `‖z‖ < I.formalRadius ≤ G.formalRadius`. Source: `06-additive.tex:1162–1166` (the pure-left inverse `H₀(q, z_in)`). -/
theorem SlowChargeInnerParam.exists_inverse {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (hr : Hilbert16.AdditiveA.additiveAChargeRadius d ≤ r) (hθ₀ : 2 ≤ θ₀)
    (hroom : IsOpen room) (G : SlowChargeInnerParam d r θ₀ α₀ room upper) (zin : ComplexSpace a → ℂ)
    (hzin : AnalyticOnNhd ℂ zin room) (hzc : ∀ w ∈ room, ‖zin w - G.center‖ ≤ G.radius / 16)
    (hsmall : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.inner R q z w u‖ ≤ G.radius / 8)
    (hsmall0 : ∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < G.formalRadius → w ∈ room →
      u ∈ Metric.ball G.center G.radius → ‖G.innerFormal 0 z w u‖ ≤ G.radius / 8)
    {g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ} (hG : SlowChargeInnerParamLink s₀ G g)
    {h : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hh : ∃ T₀ : ℝ, ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T₀ < ‖Q‖ → ∀ w ∈ room, ∀ R : ℝ,
      ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ‖h R q Q w - G.center‖ ≤ G.radius / 4 ∧ h R q Q w + g R q Q w (h R q Q w) = zin w) :
    ∃ I : SlowChargeInner d r θ₀ α₀ room upper,
      (∀ R q z w, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
        ‖I.inner R q z w - G.center‖ ≤ G.radius / 4 ∧ I.inner R q z w + G.inner R q z w (I.inner R q z w) = zin w) ∧
      (∀ z w, ‖z‖ < I.formalRadius → w ∈ room →
        ‖I.innerFormal 0 z w - G.center‖ ≤ G.radius / 4 ∧
          I.innerFormal 0 z w + G.innerFormal 0 z w (I.innerFormal 0 z w) = zin w) ∧
      SlowChargeInnerLink s₀ I h := by

  have hr0 : 0 < r := by
    have hpos : (0 : ℝ) < Hilbert16.AdditiveA.additiveAChargeRadius d := by
      unfold Hilbert16.AdditiveA.additiveAChargeRadius
      positivity
    exact lt_of_lt_of_le hpos hr
  let F : ℝ → ℂ → ℂ → ComplexSpace a → ℂ :=
    fun R q z w => stateInv G.center G.radius (fun u => G.inner R q z w u) (zin w)
  have hFeq : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖F R q z w - G.center‖ ≤ G.radius / 4 ∧
      F R q z w + G.inner R q z w (F R q z w) = zin w := by
    intro R q z w hv hw
    simpa [F] using fixed_on_valid G hzc hsmall hv hw
  have han : ∀ R : ℝ, AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => F R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom θ₀ α₀ upper ∧ ‖p.1‖ < 2 * R ∧ ‖p.2.1‖ < 2 * r ∧
        p.2.2 ∈ room ∧ ‖p.2.1‖ ^ d * R < 128 * ‖p.1‖} := by
    intro R
    simpa [F, paramDom] using fixed_analytic hroom G hzin hzc hsmall R
  have hbd : ∃ Bnd : ℝ, 1 ≤ Bnd ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → ‖F R q z w‖ ≤ Bnd := by
    refine ⟨max 1 (‖G.center‖ + G.radius), le_max_left _ _, ?_⟩
    intro R q z w hv hw
    have hFs := hFeq R q z w hv hw
    have htri : ‖F R q z w‖ ≤ ‖F R q z w - G.center‖ + ‖G.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (F R q z w - G.center) G.center
    have hle : ‖F R q z w‖ ≤ ‖G.center‖ + G.radius := by linarith [hFs.1, G.radius_pos]
    exact le_trans hle (le_max_right _ _)
  have hanc : ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
        ‖F R q z w - F R' q z w‖ ≤ A * (1 + R) ^ P' * Real.exp (-c * R) := by
    obtain ⟨c, A, P', hc, hA, hP, hGanc⟩ := G.inner_anchor
    refine ⟨c, (4 / 3) * A, P', hc, mul_pos (by norm_num) hA, hP, ?_⟩
    intro R R' q z w hR1 hRR hR2 hq hqR hz hw hcap
    have hcapR : ‖z‖ ^ d * R < 128 * ‖q‖ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR (pow_nonneg (norm_nonneg z) d)) hcap
    have hv : InnerValid θ₀ α₀ upper d r R q z := ⟨hq, hqR, hz, hcapR⟩
    have hv' : InnerValid θ₀ α₀ upper d r R' q z := ⟨hq, by linarith, hz, hcap⟩
    have hFs := hFeq R q z w hv hw
    have hFs' := hFeq R' q z w hv' hw
    have hlip := inner_quarter_lip G hsmall hv hw
    have hdist := dist_quarter (f := fun u => G.inner R q z w u)
      (g := fun u => G.inner R' q z w u) hlip hFs.1 hFs'.1 hFs.2 hFs'.2
    have hball : F R' q z w ∈ Metric.ball G.center G.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hFs'.1, G.radius_pos]
    have herr := hGanc R R' q z w (F R' q z w) hR1 hRR hR2 hq hqR hz hw hcap hball
    calc ‖F R q z w - F R' q z w‖
        ≤ (4 / 3) * ‖G.inner R q z w (F R' q z w) - G.inner R' q z w (F R' q z w)‖ := hdist
      _ ≤ (4 / 3) * (A * (1 + R) ^ P' * Real.exp (-c * R)) :=
          mul_le_mul_of_nonneg_left herr (by norm_num)
      _ = ((4 / 3) * A) * (1 + R) ^ P' * Real.exp (-c * R) := by ring
  have hformal := formal_of_fixed hroom hθ₀ G hzin hzc hsmall hsmall0 F hFeq
  obtain ⟨I, hI⟩ := exists_slowChargeInner_of_family hd hr0 hθ₀ hroom F han hbd hanc hformal
  have hsmall_eq : ∀ z w, ‖z‖ < min r 1 → w ∈ room →
      I.innerFormal 0 z w =
        stateInv G.center G.radius (fun u => G.innerFormal 0 z w u) (zin w) :=
    fun z w hz hw => order0_small_eq hd hθ₀ hr0 G hzc hsmall hsmall0 F hFeq I hI hz hw
  have horder : ∀ z w, ‖z‖ < min I.formalRadius G.formalRadius → w ∈ room →
      ‖I.innerFormal 0 z w - G.center‖ ≤ G.radius / 4 ∧
        I.innerFormal 0 z w + G.innerFormal 0 z w (I.innerFormal 0 z w) = zin w :=
    fun z w hz hw => order0_extend hr0 G hzc hsmall0 I hsmall_eq hz hw
  let I' : SlowChargeInner d r θ₀ α₀ room upper :=
    { I with
      formalRadius := min I.formalRadius G.formalRadius
      formalRadius_gt := lt_min I.formalRadius_gt G.formalRadius_gt
      innerFormal_analytic := fun k =>
        (I.innerFormal_analytic k).mono
          (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl)
      innerFormal_bound := fun k z w hz hw =>
        I.innerFormal_bound k z w (lt_of_lt_of_le hz (min_le_left _ _)) hw }
  refine ⟨I', ?_, ?_, ?_⟩
  · intro R q z w hv hw
    have hinner : I'.inner = I.inner := rfl
    rw [hinner, hI]
    exact hFeq R q z w hv hw
  · intro z w hz hw
    have hform : I'.innerFormal = I.innerFormal := rfl
    rw [hform]
    exact horder z w hz hw
  · obtain ⟨T, decay, constant, hdec, hconst, hlink⟩ := hG
    obtain ⟨T₀, hh⟩ := hh
    refine ⟨max T T₀, decay, (4 / 3) * constant, hdec, mul_pos (by norm_num) hconst, ?_⟩
    intro q Q hqQ hTQ w hw R hQR hRQ hqR
    have hT : T < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hTQ
    have hT₀ : T₀ < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hTQ
    have hθ : (1 : ℝ) ≤ θ₀ := by linarith
    have hwide := Hilbert16.AdditiveA.chargeArguments_wide hd hθ upper hqQ hRQ
    have hrad_pos : 0 < 2 * Hilbert16.AdditiveA.additiveAChargeRadius d := by
      unfold Hilbert16.AdditiveA.additiveAChargeRadius
      positivity
    have hargs : ‖chargeArguments d q Q‖ < 2 * Hilbert16.AdditiveA.additiveAChargeRadius d := by
      rw [Metric.mem_ball, dist_zero_right] at hwide
      exact hwide.1
    let ζ : ℂ := chargeArguments d q Q 0
    have hζ0 : ‖ζ‖ < 2 * Hilbert16.AdditiveA.additiveAChargeRadius d :=
      (pi_norm_lt_iff hrad_pos).1 hargs 0
    have hζnorm : ‖ζ‖ < 2 * r :=
      lt_of_lt_of_le hζ0 (mul_le_mul_of_nonneg_left hr (by norm_num))
    have hqroom : q ∈ additiveInnerRoom θ₀ α₀ upper := by
      simp only [additiveWideClockRoom, Set.mem_ofPred_eq] at hqQ
      simpa only [additiveInnerRoom, Set.mem_ofPred_eq] using And.intro hqQ.1 hqQ.2.2.2.1
    have hv : InnerValid θ₀ α₀ upper d r R q ζ := ⟨hqroom, hqR, hζnorm, hwide.2⟩
    have hFs := hFeq R q ζ w hv hw
    have hh' := hh q Q hqQ hT₀ w hw R hQR hRQ hqR
    have hlip := inner_quarter_lip G hsmall hv hw
    have hdist := dist_quarter (f := fun u => G.inner R q ζ w u)
      (g := fun u => g R q Q w u) hlip hFs.1 hh'.1 hFs.2 hh'.2
    have hball : h R q Q w ∈ Metric.ball G.center G.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hh'.1, G.radius_pos]
    have herr := hlink q Q hqQ hT w hw R hQR hRQ hqR (h R q Q w) hball
    have hflip : ‖G.inner R q ζ w (h R q Q w) - g R q Q w (h R q Q w)‖ =
        ‖g R q Q w (h R q Q w) - G.inner R q ζ w (h R q Q w)‖ :=
      norm_sub_rev (G.inner R q ζ w (h R q Q w)) (g R q Q w (h R q Q w))
    have hinner : I'.inner = I.inner := rfl
    rw [hinner, hI]
    have hrev : ‖h R q Q w - F R q ζ w‖ = ‖F R q ζ w - h R q Q w‖ :=
      norm_sub_rev (h R q Q w) (F R q ζ w)
    rw [hrev]
    calc ‖F R q ζ w - h R q Q w‖
        ≤ (4 / 3) * ‖G.inner R q ζ w (h R q Q w) - g R q Q w (h R q Q w)‖ := hdist
      _ = (4 / 3) * ‖g R q Q w (h R q Q w) - G.inner R q ζ w (h R q Q w)‖ := by rw [hflip]
      _ ≤ (4 / 3) * (constant * Real.exp (-(decay * ‖Q‖))) :=
          mul_le_mul_of_nonneg_left herr (by norm_num)
      _ = ((4 / 3) * constant) * Real.exp (-(decay * ‖Q‖)) := by ring

end Hilbert16.AdditiveB
