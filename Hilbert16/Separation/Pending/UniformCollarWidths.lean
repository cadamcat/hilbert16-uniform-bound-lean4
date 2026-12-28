import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# One family of smooth widths inside the good collars

Every good collar of every member contains the smooth width `ε_j / (K · Λ_j²)` with one constant
`K` for the family; its derivative and reciprocal are at most `exp (c · referenceLog)` with one
constant, at every point ready for one gated threshold of the family.
Source: 02-flags.tex:581–597; 03-separation.tex:280–290.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One family of smooth widths inside the good collars, with one derivative bound along
`readyFilter`. Source: 02-flags.tex:581–597; 03-separation.tex:280–290. -/
private theorem readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of _ (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

private lemma pow_mul_le_exp (A : ℝ) (hA : 0 < A) (M : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    A * y ^ M ≤ Real.exp ((max 0 (Real.log A) + M) * y) := by
  have hy_pos : 0 < y := by linarith
  have hlog_y : Real.log y ≤ y := by
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hpos : 0 < A * y ^ M := mul_pos hA (pow_pos hy_pos _)
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hA.ne' (pow_pos hy_pos _).ne', Real.log_pow]
  have h1 : Real.log A ≤ max 0 (Real.log A) * y := by
    have hle : Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
    have h0 : 0 ≤ max 0 (Real.log A) := le_max_left _ _
    calc Real.log A ≤ max 0 (Real.log A) := hle
      _ = max 0 (Real.log A) * 1 := by ring
      _ ≤ max 0 (Real.log A) * y := mul_le_mul_of_nonneg_left hy h0
  have h2 : (M : ℝ) * Real.log y ≤ (M : ℝ) * y := by
    exact mul_le_mul_of_nonneg_left hlog_y (Nat.cast_nonneg M)
  calc Real.log A + (M : ℝ) * Real.log y ≤ max 0 (Real.log A) * y + (M : ℝ) * y := add_le_add h1 h2
    _ = (max 0 (Real.log A) + M) * y := by ring

private lemma deriv_collar_width (ε K : ℝ) {r : ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (u : ℝ) (hru : 0 < r u) (hK : 0 < K) :
    deriv (fun v => ε / (K * (r v) ^ 2)) u = - 2 * ε * deriv r u / (K * (r u) ^ 3) := by
  have hr_diff : DifferentiableAt ℝ r u := (hr.differentiable (by simp)).differentiableAt
  have hr_deriv : HasDerivAt r (deriv r u) u := hr_diff.hasDerivAt
  have h_sq : HasDerivAt (fun v => (r v) ^ 2) (2 * r u * deriv r u) u := by
    have hmul := hr_deriv.mul hr_deriv
    have heq : (fun v => (r v) ^ 2) = r * r := by
      ext v
      exact sq (r v)
    rw [heq]
    convert hmul using 1
    ring
  have h_g : HasDerivAt (fun v => K * (r v) ^ 2) (2 * K * r u * deriv r u) u := by
    have hmul := h_sq.const_mul K
    convert hmul using 1
    ring
  have hg_ne : K * (r u) ^ 2 ≠ 0 := by positivity
  have h_inv : HasDerivAt (fun v => (K * (r v) ^ 2)⁻¹) (- (2 * K * r u * deriv r u) / (K * (r u) ^ 2) ^ 2) u :=
    h_g.inv hg_ne
  have h_mul : HasDerivAt (fun v => ε * (K * (r v) ^ 2)⁻¹) (ε * (- (2 * K * r u * deriv r u) / (K * (r u) ^ 2) ^ 2)) u :=
    h_inv.const_mul ε
  have h_eq : (fun v => ε / (K * (r v) ^ 2)) = (fun v => ε * (K * (r v) ^ 2)⁻¹) := by
    ext v
    exact div_eq_mul_inv ε (K * (r v) ^ 2)
  rw [h_eq, h_mul.deriv]
  have h_num : ε * - (2 * K * r u * deriv r u) = (K * r u) * (- 2 * ε * deriv r u) := by ring
  have h_den : (K * (r u) ^ 2) ^ 2 = (K * r u) * (K * (r u) ^ 3) := by ring
  have h_div : ε * (- (2 * K * r u * deriv r u) / (K * (r u) ^ 2) ^ 2) =
      (ε * - (2 * K * r u * deriv r u)) / (K * (r u) ^ 2) ^ 2 := by ring
  rw [h_div, h_num, h_den]
  exact mul_div_mul_left (- 2 * ε * deriv r u) (K * (r u) ^ 3) (mul_ne_zero hK.ne' hru.ne')

private lemma abs_deriv_collar_width_le (ε K : ℝ) {r : ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (u : ℝ) (hru : 0 < r u) (hK : 0 < K) (hε : 0 < ε)
    (hderiv_r : |deriv r u| ≤ (r u) ^ 2) (hr_lower : 1 ≤ K * r u) :
    |deriv (fun v => ε / (K * (r v) ^ 2)) u| ≤ 2 * ε := by
  rw [deriv_collar_width ε K hr u hru hK]
  rw [abs_div, abs_mul, abs_mul, abs_neg]
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have heps : |ε| = ε := abs_of_pos hε
  have hden : |K * (r u) ^ 3| = K * (r u) ^ 3 := by
    apply abs_of_pos
    positivity
  rw [h2, heps, hden]
  have h3 : 2 * ε * |deriv r u| / (K * (r u) ^ 3) ≤ 2 * ε * (r u) ^ 2 / (K * (r u) ^ 3) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hderiv_r (by positivity)
  have h_cancel : 2 * ε * (r u) ^ 2 / (K * (r u) ^ 3) = (2 * ε) / (K * r u) := by
    have hnum : 2 * ε * (r u) ^ 2 = (2 * ε) * (r u) ^ 2 := by ring
    have hden' : K * (r u) ^ 3 = (K * r u) * (r u) ^ 2 := by ring
    rw [hnum, hden']
    exact mul_div_mul_right (2 * ε) (K * r u) (pow_ne_zero 2 hru.ne')
  rw [h_cancel] at h3
  have h4 : 2 * ε / (K * r u) ≤ 2 * ε / 1 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_lower
  rw [div_one] at h4
  exact h3.trans h4

private lemma recip_collar_width_le (ε K : ℝ) {r : ℝ → ℝ} (u : ℝ)
    (hε : 0 < ε) (hK : 0 < K) (hru : 0 < r u)
    {L : ℝ} (hL : 1 ≤ L) {N : ℕ}
    (hr_upper : r u ≤ K * L * L ^ N) :
    1 / (ε / (K * (r u) ^ 2)) ≤
      (K ^ 3 / ε) * L ^ (2 * N + 2) := by
  have h1 : 1 / (ε / (K * (r u) ^ 2)) = (K * (r u) ^ 2) / ε := by
    rw [one_div, inv_div]
  rw [h1]
  have hposL : 0 ≤ L := by linarith
  have hposK : 0 ≤ K := hK.le
  have hr_le : r u ≤ K * L ^ (N + 1) := by
    have hpow : L ^ N * L = L ^ (N + 1) := by rw [pow_succ]
    calc r u ≤ K * L * L ^ N := hr_upper
      _ = K * (L ^ N * L) := by ring
      _ = K * L ^ (N + 1) := by rw [hpow]
  have h_sq : (r u) ^ 2 ≤ (K * L ^ (N + 1)) ^ 2 := by
    nlinarith [hr_le, hru]
  have h_sq' : (K * L ^ (N + 1)) ^ 2 = K ^ 2 * L ^ (2 * N + 2) := by
    have : (K * L ^ (N + 1)) ^ 2 = K ^ 2 * (L ^ (N + 1)) ^ 2 := by ring
    rw [this, ← pow_mul]
    have : (N + 1) * 2 = 2 * N + 2 := by omega
    rw [this]
  rw [h_sq'] at h_sq
  have h_mul : K * (r u) ^ 2 ≤ K * (K ^ 2 * L ^ (2 * N + 2)) :=
    mul_le_mul_of_nonneg_left h_sq hposK
  have h_mul' : K * (K ^ 2 * L ^ (2 * N + 2)) = K ^ 3 * L ^ (2 * N + 2) := by ring
  rw [h_mul'] at h_mul
  have h_div : (K * (r u) ^ 2) / ε ≤ (K ^ 3 * L ^ (2 * N + 2)) / ε :=
    div_le_div_of_nonneg_right h_mul hε.le
  have h_div' : (K ^ 3 * L ^ (2 * N + 2)) / ε = (K ^ 3 / ε) * L ^ (2 * N + 2) := by ring
  rw [h_div'] at h_div
  exact h_div

private lemma path_rate_contDiff {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
  have h := ContDiff.iterate_deriv 1 (P.referenceLog_smooth j)
  rw [Function.iterate_one] at h
  exact h

theorem exists_uniform_collar_widths {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) :
    ∃ (c : ℝ) (w : ℕ → Bool → Fin m → ℝ → ℝ),
      (∀ q sign j, ContDiffOn ℝ (⊤ : ℕ∞) (w q sign j)
          (Set.Ioi ((S.family.test q).geometry.room sign j).start) ∧
        ∀ u, ((S.family.test q).geometry.room sign j).start < u →
          0 < w q sign j u ∧
            w q sign j u ≤ ((S.family.test q).geometry.room sign j).collarWidth u) ∧
      ∀ᶠ x in readyFilter S.family, ∀ sign (j : Fin m),
        ((S.family.test x.1).geometry.room sign j).start < x.2 →
        |deriv (w x.1 sign j) x.2| ≤
            Real.exp (c * (S.family.test x.1).path.referenceLog j x.2) ∧
          1 / w x.1 sign j x.2 ≤ Real.exp (c * (S.family.test x.1).path.referenceLog j x.2) := by
  let K : ℝ := max 1 S.family.commonBound
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hK_bound : ∀ q, (S.family.test q).geometry.constant ≤ K := fun q =>
    (S.family.geometry_bound q).trans (le_max_right 1 _)
  let w : ℕ → Bool → Fin m → ℝ → ℝ := fun q _ j u =>
    S.geometry.epsilon j / (K * (S.family.test q).path.rate j u ^ 2)
  let M : ℕ := 2 * S.geometry.polylogPower + 2
  let c_j (j : Fin m) : ℝ :=
    max 0 (Real.log (2 * S.geometry.epsilon j)) +
    max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) +
    (M : ℝ)
  let c : ℝ := 1 + ∑ j : Fin m, c_j j
  have hc_deriv : ∀ j : Fin m, max 0 (Real.log (2 * S.geometry.epsilon j)) ≤ c := fun j => by
    have hterm : ∀ i : Fin m, 0 ≤ c_j i := fun i => by
      dsimp [c_j]
      have : 0 < S.geometry.epsilon i := S.geometry.epsilon_positive i
      positivity
    have h_le_sum := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)
    have h1 : max 0 (Real.log (2 * S.geometry.epsilon j)) ≤ c_j j := by
      dsimp [c_j]
      have : 0 < S.geometry.epsilon j := S.geometry.epsilon_positive j
      have : 0 ≤ max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) + (M : ℝ) := by positivity
      linarith
    linarith
  have hc_recip : ∀ j : Fin m,
      max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) + (M : ℝ) ≤ c := fun j => by
    have hterm : ∀ i : Fin m, 0 ≤ c_j i := fun i => by
      dsimp [c_j]
      have : 0 < S.geometry.epsilon i := S.geometry.epsilon_positive i
      positivity
    have h_le_sum := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)
    have h1 : max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) + (M : ℝ) ≤ c_j j := by
      dsimp [c_j]
      have : 0 ≤ max 0 (Real.log (2 * S.geometry.epsilon j)) := le_max_left _ _
      linarith
    linarith
  refine ⟨c, w, ?_, ?_⟩
  · intro q sign j
    let P := (S.family.test q).path
    let G := (S.family.test q).geometry
    have hrate_smooth : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := path_rate_contDiff P j
    have hden_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun u => K * P.rate j u ^ 2) :=
      contDiff_const.mul (hrate_smooth.pow 2)
    refine ⟨?_, ?_⟩
    · exact ContDiffOn.div contDiffOn_const hden_smooth.contDiffOn (fun u hu =>
        (mul_pos hK_pos (pow_pos (G.rates_positive sign j u hu) 2)).ne')
    · intro u hu
      have hpos : 0 < P.rate j u := G.rates_positive sign j u hu
      have heps_pos : 0 < S.geometry.epsilon j := S.geometry.epsilon_positive j
      have hG_pos : 0 < G.constant := G.constant_positive
      refine ⟨by positivity, ?_⟩
      have hcol := G.collar_width_lower sign j u hu
      have heq_eps : G.epsilon j = S.geometry.epsilon j := S.geometry.epsilon_fixed q j
      rw [heq_eps] at hcol
      have hK_geom : G.constant ≤ K := hK_bound q
      have h_denom : G.constant * P.rate j u ^ 2 ≤ K * P.rate j u ^ 2 :=
        mul_le_mul_of_nonneg_right hK_geom (by positivity)
      have hdiv : S.geometry.epsilon j / (K * P.rate j u ^ 2) ≤
          S.geometry.epsilon j / (G.constant * P.rate j u ^ 2) := by
        apply div_le_div_of_nonneg_left heps_pos.le (mul_pos hG_pos (pow_pos hpos 2)) h_denom
      exact hdiv.trans hcol
  · have h_err_ev : ∀ᶠ u in atTop, S.family.geometry_error.value u ≤ 1 := by
      have hlt := (tendsto_order.mp S.family.geometry_error.tends_zero).2 1 zero_lt_one
      exact hlt.mono fun u hu => hu.le
    have h_rf := readyFilter_of_atTop S.family h_err_ev
    filter_upwards [h_rf] with x hx sign j hu
    let q := x.1
    let u := x.2
    let P := (S.family.test q).path
    let G := (S.family.test q).geometry
    have hu_path : P.start < u := by
      have h1 : P.start ≤ G.commonStart := G.path_start
      have h2 : (G.room sign j).start = G.commonStart := G.common_start sign j
      linarith
    have herr_le1 : G.error.value u ≤ 1 := by
      have h1 : S.family.geometry_error.value u ≤ 1 := hx hu_path
      have h2 : G.error.value u ≤ S.family.geometry_error.value u :=
        S.family.geometry_error_bound q u ((S.family.test q).cut_lt_of_commonStart_lt
          (by rw [← G.common_start sign j]; exact hu)).le
      exact h2.trans h1
    have hru_pos : 0 < P.rate j u := G.rates_positive sign j u hu
    have hrate_smooth : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := path_rate_contDiff P j
    have hderiv_r : |deriv (P.rate j) u| ≤ (P.rate j u) ^ 2 := by
      have hsec := G.second_rate_small sign j j u hu
      have : G.error.value u * P.rate j u ^ 2 ≤ 1 * P.rate j u ^ 2 :=
        mul_le_mul_of_nonneg_right herr_le1 (by positivity)
      rw [one_mul] at this
      exact hsec.trans this
    have hr_lower : 1 ≤ K * P.rate j u := by
      have hrb := (G.real_rate_bounds sign j j u hu).1
      have href_pos := G.reference_positive sign j j u hu
      have hconst_pos := G.constant_positive
      have hK_geom := hK_bound q
      have hrb1 : P.referenceLog j u ≤ P.rate j u * G.constant :=
        (div_le_iff₀ hconst_pos).mp hrb
      have : 1 ≤ K * P.rate j u := by
        nlinarith [hrb1, href_pos, hK_geom, hru_pos]
      exact this
    refine ⟨?_, ?_⟩
    · have heps_pos : 0 < S.geometry.epsilon j := S.geometry.epsilon_positive j
      have habs := abs_deriv_collar_width_le (S.geometry.epsilon j) K hrate_smooth u
        hru_pos hK_pos heps_pos hderiv_r hr_lower
      have href_pos := G.reference_positive sign j j u hu
      have hL1 : 1 ≤ P.referenceLog j u := href_pos.le
      have hpow := pow_mul_le_exp (2 * S.geometry.epsilon j) (by positivity) 0 hL1
      rw [pow_zero, mul_one, Nat.cast_zero, add_zero] at hpow
      have h1 : max 0 (Real.log (2 * S.geometry.epsilon j)) * P.referenceLog j u ≤
          c * P.referenceLog j u := by
        exact mul_le_mul_of_nonneg_right (hc_deriv j) (by linarith)
      have h2 : Real.exp (max 0 (Real.log (2 * S.geometry.epsilon j)) * P.referenceLog j u) ≤
          Real.exp (c * P.referenceLog j u) :=
        Real.exp_le_exp.mpr h1
      exact habs.trans (hpow.trans h2)
    · have heps_pos : 0 < S.geometry.epsilon j := S.geometry.epsilon_positive j
      have href_pos := G.reference_positive sign j j u hu
      have hL1 : 1 ≤ P.referenceLog j u := href_pos.le
      have hlogL : Real.log (P.referenceLog j u) ≤ P.referenceLog j u - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hlog_le_L : 1 + Real.log (P.referenceLog j u) ≤ P.referenceLog j u := by linarith
      have hlog_nonneg : 1 ≤ 1 + Real.log (P.referenceLog j u) := by
        have : 0 ≤ Real.log (P.referenceLog j u) := Real.log_nonneg hL1
        linarith
      have hpoly_le : G.polylogPower ≤ S.geometry.polylogPower := S.geometry.polylog_bound q
      have hpow1 : (1 + Real.log (P.referenceLog j u)) ^ G.polylogPower ≤
          (1 + Real.log (P.referenceLog j u)) ^ S.geometry.polylogPower :=
        pow_le_pow_right₀ hlog_nonneg hpoly_le
      have hpow2 : (1 + Real.log (P.referenceLog j u)) ^ S.geometry.polylogPower ≤
          (P.referenceLog j u) ^ S.geometry.polylogPower :=
        pow_le_pow_left₀ (by linarith) hlog_le_L S.geometry.polylogPower
      have hpow_tot : (1 + Real.log (P.referenceLog j u)) ^ G.polylogPower ≤
          (P.referenceLog j u) ^ S.geometry.polylogPower :=
        hpow1.trans hpow2
      have hrb := (G.real_rate_bounds sign j j u hu).2
      have hK_geom := hK_bound q
      have hr_bound : P.rate j u ≤ K * P.referenceLog j u * (P.referenceLog j u) ^ S.geometry.polylogPower := by
        have h1 : G.constant * P.referenceLog j u * (1 + Real.log (P.referenceLog j u)) ^ G.polylogPower ≤
            K * P.referenceLog j u * (P.referenceLog j u) ^ S.geometry.polylogPower := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hK_geom (by linarith)
          · exact hpow_tot
          · positivity
          · positivity
        exact hrb.trans h1
      have hrecip := recip_collar_width_le (S.geometry.epsilon j) K u
        heps_pos hK_pos hru_pos hL1 hr_bound
      have hpow := pow_mul_le_exp (K ^ 3 / S.geometry.epsilon j) (by positivity) M hL1
      have h1 : (max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) + (M : ℝ)) * P.referenceLog j u ≤
          c * P.referenceLog j u := by
        exact mul_le_mul_of_nonneg_right (hc_recip j) (by linarith)
      have h2 : Real.exp ((max 0 (Real.log (K ^ 3 / S.geometry.epsilon j)) + (M : ℝ)) * P.referenceLog j u) ≤
          Real.exp (c * P.referenceLog j u) :=
        Real.exp_le_exp.mpr h1
      exact hrecip.trans (hpow.trans h2)

end Hilbert16.Separation
