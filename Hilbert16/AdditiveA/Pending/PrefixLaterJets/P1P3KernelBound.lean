import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixBallInfiniteInner
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The replacement of the finite-anchor kernels by infinite-anchor jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private lemma profile_norm_chargeSeries_formal_le (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G₂ : ℝ) (hG₂ : 0 ≤ G₂)
    (hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ jq : ℕ) (α : Fin 2 → ℕ) (w : ComplexSpace a) (hw : w ∈ X.room)
    (ζ : Fin 3 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * X.radius) :
    ‖chargeSeries (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ‖ ≤
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
        ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
  have hr : 0 < X.radius := X.radius_positive
  have hr' : X.radius ≠ 0 := hr.ne'
  have h2r : 0 < 2 * X.radius := by linarith
  have hsum_idx : ∀ κ' : Fin 3 → ℕ,
      (∑ i, (![α 0, α 1, κ' 0, κ' 1, κ' 2] : Fin 5 → ℕ) i) = α 0 + α 1 + ∑ i, κ' i := by
    intro κ'
    simp [Fin.sum_univ_five, Fin.sum_univ_three]
    ring
  have hK0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG₂ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hC0 : 0 ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
      (2 * X.radius) ^ (α 0 + α 1) := div_nonneg hK0 (pow_nonneg h2r.le _)
  have hterm : ∀ κ' : Fin 3 → ℕ,
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) := by
    intro κ'
    have h1 := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w hw
    rw [hsum_idx κ'] at h1
    have h2 : ‖chargeMonomial ζ κ'‖ ≤ (3 / 4 * X.radius) ^ (∑ i, κ' i) := by
      unfold chargeMonomial
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun idx _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ idx).trans hζ) _
    have hs : (3 / 4 * X.radius) ^ (∑ i, κ' i) =
        (3 / 8 : ℝ) ^ (∑ i, κ' i) * (2 * X.radius) ^ (∑ i, κ' i) := by
      rw [← mul_pow]
      congr 1
      ring
    have hden : 0 ≤ (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) := pow_nonneg h2r.le _
    rw [norm_mul]
    calc ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w‖ * ‖chargeMonomial ζ κ'‖
        ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1 + ∑ i, κ' i) * (3 / 4 * X.radius) ^ (∑ i, κ' i) :=
          mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hK0 hden)
      _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (3 / 8 : ℝ) ^ (∑ i, κ' i) := by
          rw [pow_add (2 * X.radius) (α 0 + α 1) (∑ i, κ' i), hs]
          field_simp
      _ ≤ G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hC0
  have hsum : Summable (fun κ' : Fin 3 → ℕ =>
      G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
        (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i)) :=
    (summable_half_pow_sum 3).mul_left _
  have hnorm : Summable (fun κ' : Fin 3 → ℕ =>
      ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w * chargeMonomial ζ κ'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  unfold chargeSeries
  calc ‖∑' κ' : Fin 3 → ℕ, X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖
      ≤ ∑' κ' : Fin 3 → ℕ, ‖X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w *
          chargeMonomial ζ κ'‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' κ' : Fin 3 → ℕ, G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          Summable.tsum_le_tsum hterm hnorm hsum
    _ = G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
          tsum_mul_left


private lemma profile_norm_formalSum_le (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (G₂ : ℝ) (hG₂ : 0 < G₂)
    (hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i))
    (jQ : ℕ) (α : Fin 2 → ℕ) (w : ComplexSpace a) (hw : w ∈ X.room)
    (ζ : Fin 3 → ℂ) (hζ : ‖ζ‖ ≤ 3 / 4 * X.radius)
    (p : ℝ) (hp : 0 < p) (hGp : G₂ * p ≤ 1 / 2)
    (q : ℂ) (hq : 0 < ‖q‖) (J : ℕ) (hJ : (J : ℝ) ≤ p * ‖q‖) :
    ‖∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq‖ ≤
      2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
        ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) := by
  have hr : 0 < X.radius := X.radius_positive
  have hS0 : 0 ≤ ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
    tsum_nonneg fun _ => by positivity
  have hP0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) := by
    exact div_nonneg (mul_nonneg (pow_nonneg hG₂.le _) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith) _)
  have hPS0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
      ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) := mul_nonneg hP0 hS0
  -- elementary bound: `G₂^jq jq! ‖q‖^{-jq} ≤ (G₂ p)^jq ≤ 2^{-jq}` for `jq < J`
  have hkey : ∀ jq ∈ Finset.range J,
      G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq ≤ (1 / 2 : ℝ) ^ jq := by
    intro jq hjq
    have hlt : jq < J := Finset.mem_range.mp hjq
    have hjq' : (jq : ℝ) ≤ p * ‖q‖ := le_trans (Nat.cast_le.mpr hlt.le) hJ
    have hratio : (jq : ℝ) * ‖q‖⁻¹ ≤ p := by
      rw [← div_eq_mul_inv, div_le_iff₀ hq]
      exact hjq'
    have hfac : (jq.factorial : ℝ) ≤ (jq : ℝ) ^ jq := by
      exact_mod_cast Nat.factorial_le_pow jq
    have hGjq : 0 ≤ G₂ ^ jq := pow_nonneg hG₂.le _
    have hinv : 0 ≤ (‖q‖⁻¹) ^ jq := by positivity
    calc G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq
        ≤ G₂ ^ jq * ((jq : ℝ) ^ jq) * (‖q‖⁻¹) ^ jq :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hGjq) hinv
      _ = G₂ ^ jq * ((jq : ℝ) * ‖q‖⁻¹) ^ jq := by rw [mul_pow]; ring
      _ ≤ G₂ ^ jq * p ^ jq :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio jq) hGjq
      _ = (G₂ * p) ^ jq := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ jq := pow_le_pow_left₀ (mul_nonneg hG₂.le hp.le) hGp jq
  have hterm : ∀ jq ∈ Finset.range J,
      ‖chargeSeries (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ *
          q⁻¹ ^ jq‖ ≤
        G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
          (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) * (1 / 2 : ℝ) ^ jq := by
    intro jq hjq
    have hc := profile_norm_chargeSeries_formal_le X word sign n' π G₂ hG₂.le hfb jQ jq α w hw ζ hζ
    have hpow : G₂ ^ (jQ + jq + 1) = G₂ ^ (jQ + 1) * G₂ ^ jq := by
      rw [← pow_add]
      congr 1
      ring
    rw [norm_mul, norm_pow, norm_inv]
    have hinv : 0 ≤ (‖q‖⁻¹) ^ jq := by positivity
    calc _ ≤ (G₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) *
          (‖q‖⁻¹) ^ jq := mul_le_mul_of_nonneg_right hc hinv
      _ = (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) *
          (G₂ ^ jq * (jq.factorial : ℝ) * (‖q‖⁻¹) ^ jq) := by
          rw [hpow]
          ring
      _ ≤ (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * (1 / 2 : ℝ) ^ jq :=
          mul_le_mul_of_nonneg_left (hkey jq hjq) (mul_nonneg hP0 hS0)
  have hgeom : ∑ jq ∈ Finset.range J, (1 / 2 : ℝ) ^ jq ≤ 2 := by
    have h := Summable.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
      summable_geometric_two
    rw [tsum_geometric_two] at h
    exact h
  calc ‖∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq‖
      ≤ ∑ jq ∈ Finset.range J, ‖chargeSeries
          (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ *
            q⁻¹ ^ jq‖ := norm_sum_le _ _
    _ ≤ ∑ jq ∈ Finset.range J, (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * (1 / 2 : ℝ) ^ jq :=
          Finset.sum_le_sum hterm
    _ = (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) *
          ∑ jq ∈ Finset.range J, (1 / 2 : ℝ) ^ jq := by rw [Finset.mul_sum]
    _ ≤ (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) * 2 :=
          mul_le_mul_of_nonneg_left hgeom hPS0
    _ = 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) *
            (∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i))) := mul_comm _ _


private lemma exists_profile_infinite_index_bound (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ : ℕ) (α : Fin 2 → ℕ)
    (W : Set (ComplexSpace a)) (hWc : IsCompact W) (hWr : W ⊆ X.room) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℂ, q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
      ∀ ζ ∈ Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius), ∀ w ∈ W,
        ‖X.infinite word sign n' π jQ α q ζ w‖ ≤ M := by
  have hr : 0 < X.radius := X.radius_positive
  have hth : 1 < X.threshold := X.threshold_large
  have hang : 0 < X.angle := X.angle_positive
  have h2r : 0 < 2 * X.radius := by linarith
  obtain ⟨G₁, p₀, hG₁, hp₀, hpf⟩ := X.infinite_formal word sign n' π α
  obtain ⟨G₂, hG₂, hfb⟩ := X.formal_bound word sign n' π
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = min p₀ (1 / (2 * G₂)) := ⟨_, rfl⟩
  have hG₂inv : 0 < 1 / (2 * G₂) := div_pos one_pos (by linarith)
  have hp : 0 < p := by rw [hp_def]; exact lt_min hp₀ hG₂inv
  have hpp₀ : p ≤ p₀ := by rw [hp_def]; exact min_le_left _ _
  have hpG : G₂ * p ≤ 1 / 2 := by
    have h : p ≤ 1 / (2 * G₂) := by rw [hp_def]; exact min_le_right _ _
    calc G₂ * p ≤ G₂ * (1 / (2 * G₂)) := mul_le_mul_of_nonneg_left h hG₂.le
      _ = 1 / 2 := by field_simp
  obtain ⟨decay, constant, hdec, hcon, hbd⟩ := hpf p hp hpp₀
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : ℝ, Q1 = 2 / p := ⟨_, rfl⟩
  have hQ1pos : 0 < Q1 := by rw [hQ1]; exact div_pos two_pos hp
  have hQ1p : p * Q1 = 2 := by rw [hQ1]; field_simp
  -- the reduced inner room lies in the inner room
  have hred : ∀ q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign,
      q ∈ additiveInnerRoom X.threshold X.angle sign := by
    rintro q ⟨h1, h2⟩
    have hre : 0 < q.re := by linarith
    have hpos : 0 < X.angle * q.re := mul_pos hang hre
    exact ⟨by linarith, by linarith⟩
  -- the compact set of the bounded part of the reduced room
  obtain ⟨Kc, hKc_def⟩ : ∃ Kc : Set ℂ, Kc = Metric.closedBall (0 : ℂ) Q1 ∩
      {q : ℂ | X.threshold + 1 / 2 ≤ q.re ∧
        -(3 / 4 * X.angle * q.re) ≤ (if sign then q.im else -q.im)} := ⟨_, rfl⟩
  have hKc_c : IsCompact Kc := by
    rw [hKc_def]
    refine (isCompact_closedBall (0 : ℂ) Q1).inter_right ?_
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_le continuous_const Complex.continuous_re) ?_
    refine isClosed_le (continuous_const.mul Complex.continuous_re).neg ?_
    cases sign <;> first
      | exact Complex.continuous_im.neg
      | exact Complex.continuous_im
  have hKsub : ∀ q ∈ Kc, q ∈ additiveInnerRoom X.threshold X.angle sign := by
    intro q hq
    rw [hKc_def] at hq
    obtain ⟨_, hB⟩ := hq
    obtain ⟨h1, h2⟩ := hB
    have hre : 0 < q.re := by linarith
    have hpos : 0 < X.angle * q.re := mul_pos hang hre
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Set (ℂ × (Fin 3 → ℂ) × ComplexSpace a),
      S = Kc ×ˢ (Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius) ×ˢ W) := ⟨_, rfl⟩
  have hS_c : IsCompact S := by
    rw [hS_def]
    exact hKc_c.prod ((isCompact_closedBall _ _).prod hWc)
  have hS_sub : S ⊆ additiveInnerRoom X.threshold X.angle sign ×ˢ
      Metric.ball (0 : Fin 3 → ℂ) X.radius ×ˢ X.room := by
    rw [hS_def]
    rintro ⟨q, ζ, w⟩ ⟨hq, hζ, hw⟩
    refine ⟨hKsub q hq, ?_, hWr hw⟩
    have hζn : ‖ζ‖ ≤ 3 / 4 * X.radius := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hf_cont : ContinuousOn (fun z : ℂ × (Fin 3 → ℂ) × ComplexSpace a =>
      X.infinite word sign n' π jQ α z.1 z.2.1 z.2.2) S :=
    (X.infinite_analytic word sign n' π jQ α).continuousOn.mono hS_sub
  obtain ⟨Cb, hCb⟩ := hS_c.exists_bound_of_continuousOn hf_cont
  -- the constant of the large-`‖q‖` expansion
  obtain ⟨Ml, hMl⟩ : ∃ Ml : ℝ, Ml = 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) /
      (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) +
      constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := ⟨_, rfl⟩
  have hMl0 : 0 ≤ Ml := by
    rw [hMl]
    have hS0 : 0 ≤ ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i) :=
      tsum_nonneg fun _ => by positivity
    have hP0 : 0 ≤ G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) / (2 * X.radius) ^ (α 0 + α 1) :=
      div_nonneg (mul_nonneg (pow_nonneg hG₂.le _) (Nat.cast_nonneg _)) (pow_nonneg h2r.le _)
    have hE : 0 ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hcon.le (pow_nonneg hG₁.le _)) (Nat.cast_nonneg _)
    linarith [mul_nonneg hP0 hS0]
  refine ⟨max Cb Ml, le_max_of_le_right hMl0, fun q hq ζ hζ w hw => ?_⟩
  have hζn : ‖ζ‖ ≤ 3 / 4 * X.radius := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  rcases lt_or_ge ‖q‖ Q1 with hsmall | hlarge
  · -- bounded part: compactness
    obtain ⟨hq1, hq2⟩ := hq
    have hmem : (q, ζ, w) ∈ S := by
      rw [hS_def]
      refine ⟨?_, hζ, hw⟩
      rw [hKc_def]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hsmall.le
      · exact ⟨hq1.le, hq2.le⟩
    exact (hCb (q, ζ, w) hmem).trans (le_max_left _ _)
  · -- large part: finite expansion in `q⁻¹`
    have hq0 : 0 < ‖q‖ := lt_of_lt_of_le hQ1pos hlarge
    have hx2 : 2 ≤ p * ‖q‖ := by
      calc (2 : ℝ) = p * Q1 := hQ1p.symm
        _ ≤ p * ‖q‖ := mul_le_mul_of_nonneg_left hlarge hp.le
    obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊p * ‖q‖⌋₊ := ⟨_, rfl⟩
    have hJx : (J : ℝ) ≤ p * ‖q‖ := by
      rw [hJdef]
      exact Nat.floor_le (by linarith)
    have hJ1 : (1 : ℝ) ≤ J := by
      have h1 : 1 ≤ J := by
        rw [hJdef]
        exact Nat.le_floor (by push_cast; linarith)
      exact_mod_cast h1
    have hxJ : p * ‖q‖ ≤ 2 * (J : ℝ) := by
      have h := Nat.lt_floor_add_one (p * ‖q‖)
      rw [← hJdef] at h
      linarith
    have hq_full := hred q hq
    have hζball : ζ ∈ Metric.ball (0 : Fin 3 → ℂ) X.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hbd_q := hbd jQ q ζ w hq_full hζball (hWr hw) J hxJ hJx
    have hsum := profile_norm_formalSum_le X word sign n' π G₂ hG₂ hfb jQ α w (hWr hw) ζ hζn p hp hpG q
      hq0 J hJx
    obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ jq ∈ Finset.range J, chargeSeries
        (fun κ' => X.formal word sign n' π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w) ζ * q⁻¹ ^ jq :=
      ⟨_, rfl⟩
    have hT_bd : ‖T‖ ≤ 2 * (G₂ ^ (jQ + 1) * (jQ.factorial : ℝ) /
        (2 * X.radius) ^ (α 0 + α 1) * ∑' κ' : Fin 3 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ' i)) := by
      rw [hT]
      exact hsum
    have hdiff : ‖X.infinite word sign n' π jQ α q ζ w - T‖ ≤
        constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
      rw [hT]
      exact hbd_q
    have hexp : Real.exp (-(decay * ‖q‖)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdec.le (norm_nonneg q)))
    have hE0 : 0 ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hcon.le (pow_nonneg hG₁.le _)) (Nat.cast_nonneg _)
    have hdiff' : ‖X.infinite word sign n' π jQ α q ζ w - T‖ ≤
        constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := by
      refine hdiff.trans ?_
      calc constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
          ≤ constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hexp hE0
        _ = constant * G₁ ^ (jQ + 1) * (jQ.factorial : ℝ) := mul_one _
    have hsplit : ‖X.infinite word sign n' π jQ α q ζ w‖ ≤
        ‖X.infinite word sign n' π jQ α q ζ w - T‖ + ‖T‖ := by
      have h := norm_add_le (X.infinite word sign n' π jQ α q ζ w - T) T
      rwa [sub_add_cancel] at h
    have hfin : ‖X.infinite word sign n' π jQ α q ζ w‖ ≤ Ml := by
      rw [hMl]
      linarith
    exact hfin.trans (le_max_right _ _)

/-- The finite-anchor kernel of a primary inner clock in the outer bin `p` and the infinite-anchor kernel of order `N` differ
by `C (1 + ‖y.1‖)^κc (max ‖ζ₀‖ ‖ζ₁‖ ^ N + (binAnchor p)^{-N})` at the points of the fringe room of `p` in the middle room with
inner clock in the reduced inner room, small arguments in the ball of radius `X.radius / 2`, inverse outer clock at most
`4 / binAnchor p` and `N` at most the outer optimal order of `p`.

Proof sketch: write `ζ := additiveSmallArgs hmodel X G (y.1, y.2.2)`, `q := y.2.1`, `w := chartBoundedOrd G y.2.2`,
`R := binAnchor p`, `U := largePrefactorUnit`. The difference is `U` times
(i) `Σ_{jQ < N} invClockQ^jQ (X.fringe … jQ R q ζ w − chargeProfileSum N (X.infinite … jQ) q ζ w)`, bounded termwise by
`X.infinite_anchor word sign n' π` (`ζ ∈ ball 0 (X.radius/2)`, the room's inner room, anchor and ratio conditions) by
`constant G^(jQ+1) jQ! (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)`;
(ii) minus `Σ_{jQ < N} invClockQ^jQ Σ_{κ0, κ1 < N, κ0 + κ1 ≥ N} X.infinite … jQ ![κ0, κ1] q (chargeTail ζ) w ζ₀^κ0 ζ₁^κ1`
(the square `[0, N)²` of `additiveInfiniteInner` against the triangle of `chargeProfileSum`), each term at most
`C_{jQ,κ} max ‖ζ 0‖ ‖ζ 1‖ ^ N` (`‖ζ₀^κ0 ζ₁^κ1‖ ≤ max ^ (κ0+κ1)`, `max ≤ 1`; the bound of `X.infinite` on the reduced inner room,
`‖chargeTail ζ‖ ≤ 3/4 X.radius` and `w` in a compact subset of `X.room`, as in the proof of `exists_additiveInfiniteInner_bound`,
`Pending/PrefixBallInfiniteInner.lean:424`);
(iii) plus the outer tail `Σ_{N ≤ jQ < binOrderOuter p} X.fringe … jQ R q ζ w invClockQ^jQ`, at most `2 G^(N+1) N! 4^N R^{-N}` by
`X.fringe_gevrey` with consecutive ratio `≤ 1/2` (`propOuter ≤ 1/(8 max 1 G)`, as in `norm_frozenOuterFringeSum_le`).
`U` is bounded on the middle room and `‖invClockQ‖^jQ ≤ 1` once `binAnchor p ≥ 4` (or keep `(1 + ‖y.1‖)^{d N}` as in
`exists_additiveInfiniteInner_bound`). Source: `06-additive.tex:1385–1400`. -/
private lemma profile_outer_gevrey_tail_le_twice_first {G : ℝ} (hG : 0 ≤ G) (c : ℕ → ℂ) (z : ℂ) {J₁ J₂ : ℕ}
    (hc : ∀ j ∈ Finset.Ico J₁ J₂, ‖c j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖ ≤
      2 * (G ^ (J₁ + 1) * (J₁.factorial : ℝ) * ‖z‖ ^ J₁) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ j, t j = G ^ (j + 1) * (j.factorial : ℝ) * ‖z‖ ^ j :=
    ⟨fun j => G ^ (j + 1) * (j.factorial : ℝ) * ‖z‖ ^ j, fun j => rfl⟩
  have ht_nonneg : ∀ j, 0 ≤ t j := fun j => by
    rw [ht]
    exact mul_nonneg (mul_nonneg (pow_nonneg hG _) (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg z) _)
  have hstep : ∀ j, t (j + 1) = t j * (G * ((j + 1 : ℕ) : ℝ) * ‖z‖) := by
    intro j
    rw [ht, ht, Nat.factorial_succ]
    push_cast
    ring
  have hratio : ∀ j, j + 1 ≤ J₂ → t (j + 1) ≤ t j * (1 / 2) := by
    intro j hj
    rw [hstep j]
    refine mul_le_mul_of_nonneg_left ?_ (ht_nonneg j)
    have hcast : ((j + 1 : ℕ) : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hj
    calc G * ((j + 1 : ℕ) : ℝ) * ‖z‖ ≤ G * (J₂ : ℝ) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hG) (norm_nonneg z)
      _ ≤ 1 / 2 := hsmall
  have hgeo : ∀ i, J₁ + i ≤ J₂ → t (J₁ + i) ≤ t J₁ * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hratio (J₁ + i) (by omega)
        rw [show J₁ + (i + 1) = J₁ + i + 1 by omega, pow_succ]
        calc t (J₁ + i + 1) ≤ t (J₁ + i) * (1 / 2) := h2
          _ ≤ (t J₁ * (1 / 2) ^ i) * (1 / 2) := mul_le_mul_of_nonneg_right h1 (by norm_num)
          _ = t J₁ * ((1 / 2) ^ i * (1 / 2)) := by ring
  have hterm : ∀ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ ≤ t J₁ * (1 / 2) ^ (j - J₁) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h1 : ‖c j * z ^ j‖ ≤ t j := by
      rw [ht, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_Ico.mpr hj)) (pow_nonneg (norm_nonneg z) j)
    have h2 := hgeo (j - J₁) (by omega)
    rw [show J₁ + (j - J₁) = j by omega] at h2
    exact h1.trans h2
  have hgsum : ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ (j - J₁) ≤ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_geometric_two_le _
  calc ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖
      ≤ ∑ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico J₁ J₂, t J₁ * (1 / 2) ^ (j - J₁) := Finset.sum_le_sum hterm
    _ = t J₁ * ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ (j - J₁) := by rw [Finset.mul_sum]
    _ ≤ t J₁ * 2 := mul_le_mul_of_nonneg_left hgsum (ht_nonneg J₁)
    _ = 2 * (G ^ (J₁ + 1) * (J₁.factorial : ℝ) * ‖z‖ ^ J₁) := by rw [ht]; ring


private theorem exists_additiveLargePrefactorUnit_bound_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ additiveGeomMidRoom hmodel X G,
        ‖largePrefactorUnit hmodel X G r₀ π uExp vExp y‖ ≤ M := by
  have hRpos : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  -- The chart backgrounds are analytic on the chart domain, which contains the ordinary
  -- domain `additiveGeomOrdDomain X G`, a ball of radius twice the ordinary radius.
  have hsub : additiveGeomOrdDomain X G ⊆ (additiveChartExtension G).domain :=
    fun w hw => (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  -- The parameter set: the two corrections in `closedBall 0 (3/32)` and the ordinary point
  -- in the closed ball of radius `3/2` times the ordinary radius. It is compact.
  let K : Set (ℂ × ℂ × ComplexSpace n) :=
    Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
      (Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
        Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKdom : ∀ p ∈ K, p.2.2 ∈ (additiveChartExtension G).domain := by
    intro p hp
    apply hsub
    exact Metric.closedBall_subset_ball (by linarith) hp.2.2
  have hbg : ∀ u : Fin m, ContinuousOn
      (fun p : ℂ × ℂ × ComplexSpace n => (additiveChartExtension G).background p.2.2 u) K :=
    fun u => ((additiveChartExtension G).background_analytic u).continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun p hp => hKdom p hp
  -- `1 + θ` lies in the slit plane because `‖θ‖ ≤ 3/32 < 1/2` on `K`.
  have hlogT : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.1) (by norm_num))
  have hlogS : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.2.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2.1) (by norm_num))
  have hA : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.1))) K :=
    (continuousOn_const.mul hlogT).cexp
  have hB : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.2.1))) K :=
    (continuousOn_const.mul hlogS).cexp
  have hI : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))) : ℂ) +
        (additiveChartExtension G).background p.2.2 (primaryLead (G.primary r₀)) +
        Complex.log (1 + p.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogT
  have hQ : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.2.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogS
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (((hA.mul hB).mul (hI.pow uExp)).mul (hQ.pow vExp))
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hmem : (additiveThetaInner G y, additiveThetaQ hmodel G y, y.2) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr hy.2.2.1, mem_closedBall_zero_iff.mpr hy.2.1,
      Metric.ball_subset_closedBall hy.1⟩
  have hbound := hC _ hmem
  simp only [Pi.mul_apply, Pi.pow_apply] at hbound
  unfold largePrefactorUnit unitPower unitLogFactorInner unitLogFactorQ
  exact le_trans hbound (le_max_left _ _)

private lemma profile_norm_inv_one_add_le {θ : ℂ} (hθ : ‖θ‖ ≤ 3 / 32) :
    ‖(1 + θ)⁻¹‖ ≤ 32 / 29 := by
  have h : ‖(1 + θ) - θ‖ ≤ ‖1 + θ‖ + ‖θ‖ := norm_sub_le _ _
  rw [add_sub_cancel_right, norm_one] at h
  have hlow : 29 / 32 ≤ ‖1 + θ‖ := by linarith
  rw [norm_inv]
  calc ‖1 + θ‖⁻¹ ≤ (29 / 32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ = 32 / 29 := by norm_num

private lemma profile_norm_invClockQ_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (Y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n)
    (hθ : ‖additiveThetaQ hmodel G Y‖ ≤ 3 / 32) :
    ‖invClockQ hmodel X G Y‖ ≤ (1 + ‖Y.1‖) ^ X.denominator * (32 / 29) := by
  unfold invClockQ
  rw [norm_mul, norm_pow]
  have h1 : ‖Y.1 (slotHQ m)‖ ≤ 1 + ‖Y.1‖ := by
    have := norm_le_pi_norm Y.1 (slotHQ m)
    linarith [norm_nonneg Y.1]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) (profile_norm_inv_one_add_le hθ)
    (norm_nonneg _) (by positivity)

private lemma profile_norm_chargeTail_le {ζ : Fin 5 → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hζ : ‖ζ‖ ≤ c) : ‖chargeTail ζ‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  fin_cases i <;> exact (norm_le_pi_norm ζ _).trans hζ

private lemma profile_square_sub_triangle_eq {N : ℕ} (c : (Fin 2 → ℕ) → ℂ)
    (x₀ x₁ : ℂ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        c ![i, j] * x₀ ^ i * x₁ ^ j) -
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
        c ![i, j] * x₀ ^ i * x₁ ^ j =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N,
        c ![i, j] * x₀ ^ i * x₁ ^ j := by
  let f := fun i j => c ![i, j] * x₀ ^ i * x₁ ^ j
  have hrow : ∀ i, (∑ j ∈ Finset.range N, f i j) =
      (∑ j ∈ Finset.range (N - i), f i j) +
        ∑ j ∈ Finset.Ico (N - i) N, f i j := by
    intro i
    exact (Finset.sum_range_add_sum_Ico (f i) (Nat.sub_le N i)).symm
  have hsum : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), f i j) +
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, f i j := by
    calc
      _ = ∑ i ∈ Finset.range N,
          ((∑ j ∈ Finset.range (N - i), f i j) +
            ∑ j ∈ Finset.Ico (N - i) N, f i j) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hrow i
      _ = _ := by rw [Finset.sum_add_distrib]
  rw [hsum]
  abel

private lemma profile_square_tail_norm_le {N : ℕ} (c : (Fin 2 → ℕ) → ℂ)
    (x₀ x₁ : ℂ) (E : ℕ → ℕ → ℝ) (s v : ℝ)
    (hE : ∀ i < N, ∀ j < N, 0 ≤ E i j ∧ ‖c ![i, j]‖ ≤ E i j)
    (hs₀ : ‖x₀‖ ≤ s) (hs₁ : ‖x₁‖ ≤ s) (hs : s ≤ v) (hv : 1 ≤ v) :
    ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          c ![i, j] * x₀ ^ i * x₁ ^ j) -
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
          c ![i, j] * x₀ ^ i * x₁ ^ j‖ ≤
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, E i j) * s ^ N * v ^ N := by
  rw [profile_square_sub_triangle_eq]
  have hterm : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.Ico (N - i) N,
      ‖c ![i, j] * x₀ ^ i * x₁ ^ j‖ ≤ E i j * s ^ N * v ^ N := by
    intro i hi j hj
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := (Finset.mem_Ico.mp hj).2
    have hdeg : N ≤ i + j := by
      have := (Finset.mem_Ico.mp hj).1
      omega
    have hdeg' : i + j - N ≤ N := by omega
    have hs0 : 0 ≤ s := le_trans (norm_nonneg x₀) hs₀
    have hs1 : 0 ≤ ‖x₀‖ := norm_nonneg _
    have hp0 : ‖x₀‖ ^ i ≤ s ^ i := pow_le_pow_left₀ hs1 hs₀ _
    have hp1 : ‖x₁‖ ^ j ≤ s ^ j := pow_le_pow_left₀ (norm_nonneg _) hs₁ _
    have hpow : s ^ (i + j) ≤ s ^ N * v ^ N := by
      rw [show i + j = N + (i + j - N) by omega, pow_add]
      have hrem : s ^ (i + j - N) ≤ v ^ N := by
        calc s ^ (i + j - N) ≤ v ^ (i + j - N) :=
              pow_le_pow_left₀ hs0 hs (i + j - N)
          _ ≤ v ^ N := pow_le_pow_right₀ hv hdeg'
      exact mul_le_mul_of_nonneg_left hrem (pow_nonneg hs0 N)
    have hmono : ‖x₀‖ ^ i * ‖x₁‖ ^ j ≤ s ^ N * v ^ N := by
      calc ‖x₀‖ ^ i * ‖x₁‖ ^ j ≤ s ^ i * s ^ j :=
            mul_le_mul hp0 hp1 (pow_nonneg (norm_nonneg x₁) _) (pow_nonneg hs0 _)
        _ = s ^ (i + j) := by rw [← pow_add]
        _ ≤ s ^ N * v ^ N := hpow
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖c ![i, j]‖ * ‖x₀‖ ^ i * ‖x₁‖ ^ j
        ≤ E i j * ‖x₀‖ ^ i * ‖x₁‖ ^ j := by
          have hcoef := (hE i hiN j hjN).2
          have hfirst := mul_le_mul_of_nonneg_right hcoef
            (pow_nonneg (norm_nonneg x₀) i)
          exact mul_le_mul_of_nonneg_right hfirst (pow_nonneg (norm_nonneg x₁) j)
        _ = E i j * (‖x₀‖ ^ i * ‖x₁‖ ^ j) := by ring
        _ ≤ E i j * (s ^ N * v ^ N) :=
            mul_le_mul_of_nonneg_left hmono (hE i hiN j hjN).1
        _ = E i j * s ^ N * v ^ N := by ring
  have hEsum : 0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, E i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => (hE i (Finset.mem_range.mp hi)
      j (Finset.mem_Ico.mp hj).2).1
  calc ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N,
        c ![i, j] * x₀ ^ i * x₁ ^ j‖
      ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N,
          ‖c ![i, j] * x₀ ^ i * x₁ ^ j‖ := by
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => norm_sum_le _ _)
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N,
          E i j * s ^ N * v ^ N := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro j hj
            exact hterm i hi j hj
    _ = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, E i j) * s ^ N * v ^ N := by
          calc
            _ = ∑ i ∈ Finset.range N,
                ((∑ j ∈ Finset.Ico (N - i) N, E i j) * s ^ N) * v ^ N := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [Finset.sum_mul, Finset.sum_mul]
            _ = ((∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (N - i) N, E i j) * s ^ N) * v ^ N := by
                  rw [Finset.sum_mul, Finset.sum_mul]
            _ = _ := by ring


set_option maxHeartbeats 20000000 in
theorem additiveFringe_infiniteInner_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp N : ℕ) :
    ∃ C κc : ℝ, 0 ≤ C ∧ 0 ≤ κc ∧
      ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p : ℤ),
        (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
        y ∈ additiveFringeRoomPrim hmodel X G sign p →
        y.2.1 ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
        ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius / 2 →
        ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p →
        N ≤ binOrderOuter X G word sign n' p →
        ‖additivePrefix_largeFringeKernel hmodel X G word sign n' π r0 uExp vExp p y -
            additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp N y‖ ≤
          C * (1 + ‖y.1‖) ^ κc *
            (max ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖
                ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 1‖ ^ N + (binAnchor p)⁻¹ ^ N) := by
  classical
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  let W : Set (ComplexSpace a) := chartBoundedOrd G '' Metric.closedBall (complexify b)
    (3 / 2 * additiveOrdRadius X G)
  have hsub_ball : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
      additiveGeomOrdDomain X G := by
    intro w hw
    rw [Metric.mem_closedBall] at hw
    unfold additiveGeomOrdDomain
    rw [Metric.mem_ball]
    linarith
  have hcont : ContinuousOn (chartBoundedOrd G)
      (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := by
    intro w hw
    have htarget := additiveGeomOrdDomain_subset_target X G (hsub_ball hw)
    exact (analyticAt_chartBoundedOrd G (fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)).continuousAt.continuousWithinAt
  have hWc : IsCompact W := by
    dsimp [W]
    exact (isCompact_closedBall _ _).image_of_continuousOn hcont
  have hWr : W ⊆ X.room := by
    dsimp [W]
    rintro _ ⟨w, hw, rfl⟩
    exact (additiveGeomOrdDomain_subset_target X G (hsub_ball hw)).1.2
  have hidx : ∀ (jQ κ0 κ1 : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ q : ℂ, q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign →
      ∀ ζ' ∈ Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius), ∀ w ∈ W,
        ‖X.infinite word sign n' π jQ ![κ0, κ1] q ζ' w‖ ≤ M := by
    intro jQ κ0 κ1
    exact exists_profile_infinite_index_bound X word sign n' π jQ ![κ0, κ1] W hWc hWr
  choose Mb hMb0 hMb using hidx
  obtain ⟨Ginf, hGinf, hinf⟩ := X.infinite_anchor word sign n' π
  obtain ⟨Cinf, hCinf, happrox⟩ := hinf N
  let Gfr : ℝ := (X.fringe_gevrey word sign n' π).choose
  have hGfr : 0 < Gfr := (X.fringe_gevrey word sign n' π).choose_spec.1
  have hgev := (X.fringe_gevrey word sign n' π).choose_spec.2
  obtain ⟨Ubd, hUbd0, hUbd⟩ :=
    exists_additiveLargePrefactorUnit_bound_local hmodel X G r0 π uExp vExp
  let V : ℝ := max 1 (3 / 4 * X.radius)
  let HeadConst : ℝ := ∑ j ∈ Finset.range N,
    Cinf * Ginf ^ (j + 1) * (j.factorial : ℝ)
  let ProfileRow : ℕ → ℝ := fun jQ =>
    ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.Ico (N - κ0) N, Mb jQ κ0 κ1
  let ProfileConst : ℝ := ∑ jQ ∈ Finset.range N, ProfileRow jQ
  let TailConst : ℝ := 2 * Gfr ^ (N + 1) * (N.factorial : ℝ) * 4 ^ N
  let κc : ℝ := ((X.denominator * N : ℕ) : ℝ)
  let C : ℝ := Ubd * ((HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N + TailConst)
  have hV1 : 1 ≤ V := le_max_left _ _
  have hV0 : 0 ≤ V := le_trans (by norm_num) hV1
  have hHead0 : 0 ≤ HeadConst := by
    dsimp [HeadConst]
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg hCinf.le (pow_nonneg hGinf.le _))
      (Nat.cast_nonneg _)
  have hProfileRow0 : ∀ jQ, 0 ≤ ProfileRow jQ := by
    intro jQ
    dsimp [ProfileRow]
    apply Finset.sum_nonneg
    intro κ0 hκ0
    apply Finset.sum_nonneg
    intro κ1 hκ1
    exact hMb0 jQ κ0 κ1
  have hProfile0 : 0 ≤ ProfileConst := by
    dsimp [ProfileConst]
    exact Finset.sum_nonneg fun jQ hjQ => hProfileRow0 jQ
  have hTail0 : 0 ≤ TailConst := by
    dsimp [TailConst]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hκc : 0 ≤ κc := by positivity
  refine ⟨C, κc, hC, hκc, ?_⟩
  intro y p hmid hroom hqin hsmall hzinv hN
  obtain ⟨hball, hθQ, hθinner, hsa⟩ := hmid
  obtain ⟨hwide, hqroom, hqR, hratio⟩ := hroom
  let q : ℂ := y.2.1
  let ζ : Fin 5 → ℂ := additiveSmallArgs hmodel X G (y.1, y.2.2)
  let w : ComplexSpace a := chartBoundedOrd G y.2.2
  let z : ℂ := invClockQ hmodel X G (y.1, y.2.2)
  let R : ℝ := binAnchor p
  let J : ℕ := binOrderOuter X G word sign n' p
  let s : ℝ := max ‖ζ 0‖ ‖ζ 1‖
  let Z : ℝ := (1 + ‖y.1‖) ^ X.denominator * (32 / 29 : ℝ)
  let U : ℂ := largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2)
  let profileCoeff (jQ : ℕ) (α : Fin 2 → ℕ) : ℂ :=
    z ^ jQ * X.infinite word sign n' π jQ α q (chargeTail ζ) w
  let squareProfile (jQ : ℕ) : ℂ :=
    ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.range N,
      profileCoeff jQ ![κ0, κ1] * ζ 0 ^ κ0 * ζ 1 ^ κ1
  let triangleProfile (jQ : ℕ) : ℂ :=
    ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.range (N - κ0),
      profileCoeff jQ ![κ0, κ1] * ζ 0 ^ κ0 * ζ 1 ^ κ1
  let fringeTerm (jQ : ℕ) : ℂ :=
    X.fringe word sign n' π jQ R q ζ w * z ^ jQ
  let anchorProfileTerm (jQ : ℕ) : ℂ :=
    chargeProfileSum N (X.infinite word sign n' π jQ) q ζ w * z ^ jQ
  let headTerm (jQ : ℕ) : ℂ := (fringeTerm jQ - anchorProfileTerm jQ)
  have hR : 0 < R := by dsimp [R]; exact binAnchor_pos p
  have hZbd : ‖z‖ ≤ Z := by
    dsimp [z, Z]
    exact profile_norm_invClockQ_le hmodel X G (y.1, y.2.2) hθQ
  have hY : 1 ≤ 1 + ‖y.1‖ := by nlinarith [norm_nonneg y.1]
  have hZ1 : 1 ≤ Z := by
    dsimp [Z]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY) (by norm_num)
  have hZ0 : 0 ≤ Z := le_trans (by norm_num) hZ1
  have hZpow : ∀ jQ < N, ‖z‖ ^ jQ ≤ Z ^ N := by
    intro jQ hjQ
    calc ‖z‖ ^ jQ ≤ Z ^ jQ := pow_le_pow_left₀ (norm_nonneg z) hZbd _
      _ ≤ Z ^ N := pow_le_pow_right₀ hZ1 (Nat.cast_le.mpr hjQ.le)
  have hζsmall : ζ ∈ Metric.ball 0 (X.radius / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hsmall
  have hζroom : ζ ∈ Metric.ball 0 X.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [X.radius_positive]
  have hord : y.2.2 ∈ additiveGeomOrdDomain X G := hwide.1
  have hw : w ∈ X.room := by
    dsimp [w]
    exact (additiveGeomOrdDomain_subset_target X G hord).1.2
  have hwW : w ∈ W := by
    dsimp [W, w]
    exact ⟨y.2.2, Metric.ball_subset_closedBall hball, rfl⟩
  have htailnorm : ‖chargeTail ζ‖ ≤ 3 / 4 * X.radius :=
    profile_norm_chargeTail_le (mul_nonneg (by norm_num) X.radius_positive.le) hsa
  have htailmem : chargeTail ζ ∈ Metric.closedBall (0 : Fin 3 → ℂ) (3 / 4 * X.radius) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact htailnorm
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hsV : s ≤ V := by
    dsimp [s, V]
    apply max_le
    · exact (norm_le_pi_norm ζ 0).trans (le_trans hsa (le_max_right _ _))
    · exact (norm_le_pi_norm ζ 1).trans (le_trans hsa (le_max_right _ _))
  have hqred : q ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) sign := by
    simpa [q] using hqin
  have hidx_bound : ∀ (jQ κ0 κ1 : ℕ), ‖X.infinite word sign n' π jQ ![κ0, κ1] q
      (chargeTail ζ) w‖ ≤ Mb jQ κ0 κ1 := by
    intro jQ κ0 κ1
    exact hMb jQ κ0 κ1 q hqred (chargeTail ζ) htailmem w hwW
  have hcoeff_bound : ∀ jQ < N, ∀ κ0 < N, ∀ κ1 < N,
      0 ≤ Mb jQ κ0 κ1 * Z ^ N ∧
        ‖profileCoeff jQ ![κ0, κ1]‖ ≤ Mb jQ κ0 κ1 * Z ^ N := by
    intro jQ hjQ κ0 hκ0 κ1 hκ1
    have hM0 := hMb0 jQ κ0 κ1
    have hinf := hidx_bound jQ κ0 κ1
    have hz := hZpow jQ hjQ
    constructor
    · exact mul_nonneg hM0 (pow_nonneg hZ0 N)
    · dsimp [profileCoeff]
      rw [norm_mul, norm_pow]
      calc ‖z‖ ^ jQ * ‖X.infinite word sign n' π jQ ![κ0, κ1] q (chargeTail ζ) w‖
          ≤ Z ^ N * Mb jQ κ0 κ1 :=
            mul_le_mul hz hinf (norm_nonneg _) (pow_nonneg hZ0 N)
        _ = Mb jQ κ0 κ1 * Z ^ N := by ring
  have hProfileRowFactor (jQ : ℕ) :
      (∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.Ico (N - κ0) N,
          Mb jQ κ0 κ1 * Z ^ N) = ProfileRow jQ * Z ^ N := by
    dsimp [ProfileRow]
    calc
      _ = ∑ κ0 ∈ Finset.range N,
          (∑ κ1 ∈ Finset.Ico (N - κ0) N, Mb jQ κ0 κ1) * Z ^ N := by
            apply Finset.sum_congr rfl
            intro κ0 _
            rw [← Finset.sum_mul]
      _ = _ := by
            change (∑ κ0 ∈ Finset.range N,
              (∑ κ1 ∈ Finset.Ico (N - κ0) N, Mb jQ κ0 κ1) * Z ^ N) =
                (∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.Ico (N - κ0) N,
                  Mb jQ κ0 κ1) * Z ^ N
            simp only [Finset.sum_mul]
  have hprofileRow (jQ : ℕ) (hjQ : jQ < N) :
      ‖squareProfile jQ - triangleProfile jQ‖ ≤
        (ProfileRow jQ * Z ^ N) * s ^ N * V ^ N := by
    have hE : ∀ κ0 < N, ∀ κ1 < N,
        0 ≤ Mb jQ κ0 κ1 * Z ^ N ∧
          ‖profileCoeff jQ ![κ0, κ1]‖ ≤ Mb jQ κ0 κ1 * Z ^ N := by
      intro κ0 hκ0 κ1 hκ1
      exact hcoeff_bound jQ hjQ κ0 hκ0 κ1 hκ1
    have hbase := profile_square_tail_norm_le (N := N)
      (fun α => profileCoeff jQ α) (ζ 0) (ζ 1)
      (fun κ0 κ1 => Mb jQ κ0 κ1 * Z ^ N) s V hE
      (le_max_left _ _) (le_max_right _ _) hsV hV1
    simpa [squareProfile, triangleProfile, hProfileRowFactor jQ] using hbase
  have hProfileConst0 : 0 ≤ ProfileConst := hProfile0
  have hprofile :
      ‖(∑ jQ ∈ Finset.range N, squareProfile jQ) -
          ∑ jQ ∈ Finset.range N, triangleProfile jQ‖ ≤
        ProfileConst * Z ^ N * s ^ N * V ^ N := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ)‖
        ≤ ∑ jQ ∈ Finset.range N, ‖squareProfile jQ - triangleProfile jQ‖ := norm_sum_le _ _
      _ ≤ ∑ jQ ∈ Finset.range N, (ProfileRow jQ * Z ^ N) * s ^ N * V ^ N :=
          Finset.sum_le_sum fun jQ hjQ => hprofileRow jQ (Finset.mem_range.mp hjQ)
      _ = ProfileConst * Z ^ N * s ^ N * V ^ N := by
          calc
            _ = ∑ jQ ∈ Finset.range N,
                ProfileRow jQ * (Z ^ N * s ^ N * V ^ N) := by
                  apply Finset.sum_congr rfl
                  intro jQ _
                  ring
            _ = (∑ jQ ∈ Finset.range N, ProfileRow jQ) *
                  (Z ^ N * s ^ N * V ^ N) := by
                    rw [← Finset.sum_mul]
            _ = ProfileConst * Z ^ N * s ^ N * V ^ N := by dsimp [ProfileConst]; ring
  have hInfR : ∀ jQ : ℕ,
      ‖X.fringe word sign n' π jQ R q ζ w -
          chargeProfileSum N (X.infinite word sign n' π jQ) q ζ w‖ ≤
        Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ) * (s ^ N + R⁻¹ ^ N) := by
    intro jQ
    have h := happrox jQ R q ζ w hqroom hqR hζsmall hw hratio
    simpa [s] using h
  have hhead : ‖∑ jQ ∈ Finset.range N, headTerm jQ‖ ≤
      HeadConst * Z ^ N * (s ^ N + R⁻¹ ^ N) := by
    have hterm : ∀ jQ ∈ Finset.range N,
        ‖headTerm jQ‖ ≤
          (Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ)) *
            (Z ^ N * (s ^ N + R⁻¹ ^ N)) := by
      intro jQ hjQ
      have h := hInfR jQ
      have hz := hZpow jQ (Finset.mem_range.mp hjQ)
      dsimp [headTerm, fringeTerm, anchorProfileTerm]
      rw [show X.fringe word sign n' π jQ R q ζ w * z ^ jQ -
            chargeProfileSum N (X.infinite word sign n' π jQ) q ζ w * z ^ jQ =
              (X.fringe word sign n' π jQ R q ζ w -
                chargeProfileSum N (X.infinite word sign n' π jQ) q ζ w) * z ^ jQ by ring,
        norm_mul, norm_pow]
      calc ‖X.fringe word sign n' π jQ R q ζ w -
            chargeProfileSum N (X.infinite word sign n' π jQ) q ζ w‖ * ‖z‖ ^ jQ
          ≤ (Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ) *
              (s ^ N + R⁻¹ ^ N)) * Z ^ N :=
              mul_le_mul h hz (pow_nonneg (norm_nonneg z) jQ)
                (mul_nonneg (mul_nonneg (mul_nonneg hCinf.le (pow_nonneg hGinf.le _))
                  (Nat.cast_nonneg _)) (add_nonneg (pow_nonneg hs0 _) (pow_nonneg (inv_nonneg.mpr hR.le) _)))
        _ = (Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ)) *
              (Z ^ N * (s ^ N + R⁻¹ ^ N)) := by ring
    calc ‖∑ jQ ∈ Finset.range N, headTerm jQ‖
        ≤ ∑ jQ ∈ Finset.range N, ‖headTerm jQ‖ := norm_sum_le _ _
      _ ≤ ∑ jQ ∈ Finset.range N,
          (Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ)) *
            (Z ^ N * (s ^ N + R⁻¹ ^ N)) := Finset.sum_le_sum hterm
      _ = HeadConst * Z ^ N * (s ^ N + R⁻¹ ^ N) := by
          calc
            _ = ∑ jQ ∈ Finset.range N,
                (Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ) * Z ^ N) *
                  (s ^ N + R⁻¹ ^ N) := by
                    apply Finset.sum_congr rfl
                    intro jQ _
                    ring
            _ = (∑ jQ ∈ Finset.range N,
                Cinf * Ginf ^ (jQ + 1) * (jQ.factorial : ℝ) * Z ^ N) *
                  (s ^ N + R⁻¹ ^ N) := by
                    simp only [Finset.sum_mul]
            _ = HeadConst * Z ^ N * (s ^ N + R⁻¹ ^ N) := by
                  dsimp [HeadConst]
                  simp only [Finset.sum_mul]
  have hprop : propOuter X G word sign n' ≤ 1 / (8 * max 1 Gfr) := by
    unfold propOuter
    dsimp only
    refine (min_le_left _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
    have hmem : 1 / (8 * max 1 Gfr) ∈ (X.prefactors word sign n').image
        (fun π => 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) := by
      apply Finset.mem_image.mpr
      exact ⟨π, hπ, by simp [Gfr]⟩
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_rfl⟩)
  have hprop_nonneg : 0 ≤ propOuter X G word sign n' := (propOuter_pos X G word sign n').le
  have hJle : (J : ℝ) ≤ (3 / 4) * propOuter X G word sign n' * R := by
    dsimp [J, binOrderOuter, R]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hprop_nonneg)
      (binAnchor_pos p).le)
  have hAz : R * ‖z‖ ≤ 4 := by
    calc R * ‖z‖ ≤ R * (4 / R) := mul_le_mul_of_nonneg_left hzinv hR.le
      _ = 4 := by field_simp [ne_of_gt hR]
  have hGprop : Gfr * propOuter X G word sign n' ≤ 1 / 8 := by
    calc Gfr * propOuter X G word sign n' ≤ Gfr * (1 / (8 * max 1 Gfr)) :=
          mul_le_mul_of_nonneg_left hprop hGfr.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) (by positivity))]
          nlinarith [le_max_right (1 : ℝ) Gfr]
  have hsmallOuter : Gfr * (J : ℝ) * ‖z‖ ≤ 1 / 2 := by
    calc Gfr * (J : ℝ) * ‖z‖ ≤
          Gfr * ((3 / 4) * propOuter X G word sign n' * R) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJle hGfr.le) (norm_nonneg z)
      _ = (3 / 4) * (Gfr * propOuter X G word sign n') * (R * ‖z‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGprop (by norm_num)) hAz
            (mul_nonneg hR.le (norm_nonneg z)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hfringeCoeff : ∀ jQ ∈ Finset.Ico N J,
      ‖X.fringe word sign n' π jQ R q ζ w‖ ≤ Gfr ^ (jQ + 1) * (jQ.factorial : ℝ) := by
    intro jQ hjQ
    exact hgev jQ R q ζ w hqroom hqR hζroom hw hratio
  have houter : ‖∑ jQ ∈ Finset.Ico N J, fringeTerm jQ‖ ≤ TailConst * R⁻¹ ^ N := by
    have htail := profile_outer_gevrey_tail_le_twice_first hGfr.le
      (fun jQ => X.fringe word sign n' π jQ R q ζ w) z hfringeCoeff hsmallOuter
    calc ‖∑ jQ ∈ Finset.Ico N J,
          X.fringe word sign n' π jQ R q ζ w * z ^ jQ‖
        ≤ 2 * (Gfr ^ (N + 1) * (N.factorial : ℝ) * ‖z‖ ^ N) := htail
      _ ≤ 2 * (Gfr ^ (N + 1) * (N.factorial : ℝ) * (4 / R) ^ N) := by
          have hzpow' : ‖z‖ ^ N ≤ (4 / R) ^ N := pow_le_pow_left₀ (norm_nonneg z) hzinv N
          have hcoeff0 : 0 ≤ Gfr ^ (N + 1) * (N.factorial : ℝ) :=
            mul_nonneg (pow_nonneg hGfr.le _) (Nat.cast_nonneg _)
          calc
            _ = 2 * (Gfr ^ (N + 1) * (N.factorial : ℝ) * ‖z‖ ^ N) := rfl
            _ ≤ 2 * (Gfr ^ (N + 1) * (N.factorial : ℝ) * (4 / R) ^ N) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hzpow' hcoeff0) (by norm_num)
      _ = TailConst * R⁻¹ ^ N := by
          dsimp [TailConst]
          rw [show (4 / R) ^ N = 4 ^ N * R⁻¹ ^ N by
            rw [div_eq_mul_inv, mul_pow, inv_pow]]
          ring
  let fringeSum : ℂ := ∑ jQ ∈ Finset.range J, fringeTerm jQ
  let squareSum : ℂ := ∑ jQ ∈ Finset.range N, squareProfile jQ
  let triangleSum : ℂ := ∑ jQ ∈ Finset.range N, triangleProfile jQ
  let outerSum : ℂ := ∑ jQ ∈ Finset.Ico N J, fringeTerm jQ
  have htriangle (jQ : ℕ) : triangleProfile jQ = anchorProfileTerm jQ := by
    dsimp [triangleProfile, anchorProfileTerm, profileCoeff]
    unfold chargeProfileSum
    symm
    calc
      _ = ∑ κ0 ∈ Finset.range N,
          (∑ κ1 ∈ Finset.range (N - κ0),
            X.infinite word sign n' π jQ ![κ0, κ1] q (chargeTail ζ) w *
              ζ 0 ^ κ0 * ζ 1 ^ κ1) * z ^ jQ := by
              rw [Finset.sum_mul]
      _ = ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.range (N - κ0),
          (X.infinite word sign n' π jQ ![κ0, κ1] q (chargeTail ζ) w *
            ζ 0 ^ κ0 * ζ 1 ^ κ1) * z ^ jQ := by
              apply Finset.sum_congr rfl
              intro κ0 _
              rw [Finset.sum_mul]
      _ = ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.range (N - κ0),
          z ^ jQ * X.infinite word sign n' π jQ ![κ0, κ1] q (chargeTail ζ) w *
            ζ 0 ^ κ0 * ζ 1 ^ κ1 := by
              apply Finset.sum_congr rfl
              intro κ0 _
              apply Finset.sum_congr rfl
              intro κ1 _
              ring
  have hsquareCore :
      (∑ jQ ∈ Finset.range N, ∑ κ0 ∈ Finset.range N, ∑ κ1 ∈ Finset.range N,
        X.infinite word sign n' π jQ ![κ0, κ1] q (chargeTail ζ) w *
          ζ 0 ^ κ0 * ζ 1 ^ κ1 * z ^ jQ) = squareSum := by
    dsimp [squareSum]
    apply Finset.sum_congr rfl
    intro jQ _
    apply Finset.sum_congr rfl
    intro κ0 _
    apply Finset.sum_congr rfl
    intro κ1 _
    dsimp [squareProfile, profileCoeff]
    ring
  have hbase :
      (∑ jQ ∈ Finset.range N, fringeTerm jQ) - squareSum =
        (∑ jQ ∈ Finset.range N, headTerm jQ) -
          ∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ) := by
    calc
      _ = ∑ jQ ∈ Finset.range N, (fringeTerm jQ - squareProfile jQ) :=
        (Finset.sum_sub_distrib _ _).symm
      _ = ∑ jQ ∈ Finset.range N,
          ((fringeTerm jQ - anchorProfileTerm jQ) -
            (squareProfile jQ - triangleProfile jQ)) := by
              apply Finset.sum_congr rfl
              intro jQ _
              rw [htriangle jQ]
              ring
      _ = _ := Finset.sum_sub_distrib _ _
  have hdecomp : fringeSum - squareSum =
      (∑ jQ ∈ Finset.range N, headTerm jQ) -
        ∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ) + outerSum := by
    have hout : fringeSum =
        (∑ jQ ∈ Finset.range N, fringeTerm jQ) + outerSum := by
      dsimp [fringeSum, outerSum]
      exact (Finset.sum_range_add_sum_Ico fringeTerm hN).symm
    calc
      _ = ((∑ jQ ∈ Finset.range N, fringeTerm jQ) + outerSum) - squareSum := by rw [hout]
      _ = ((∑ jQ ∈ Finset.range N, fringeTerm jQ) - squareSum) + outerSum := by abel
      _ = _ := by rw [hbase]
  have hkey :
      additivePrefix_largeFringeKernel hmodel X G word sign n' π r0 uExp vExp p y -
          additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp N y =
        U * (fringeSum - squareSum) := by
    simp only [additivePrefix_largeFringeKernel, additiveInfiniteInner]
    rw [hsquareCore]
    dsimp [U, fringeSum, fringeTerm, q, ζ, w, z, R, J]
    ring
  have hκpoly : (1 + ‖y.1‖) ^ κc = (1 + ‖y.1‖) ^ (X.denominator * N : ℕ) := by
    dsimp [κc]
    rw [Real.rpow_natCast]
  have hZfactor : Z ^ N = (32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc := by
    dsimp [Z]
    rw [mul_pow, ← pow_mul, hκpoly]
    ring
  have hpoly1 : 1 ≤ (1 + ‖y.1‖) ^ κc := by
    rw [hκpoly]
    exact one_le_pow₀ hY
  have hsumNonneg : 0 ≤ s ^ N + R⁻¹ ^ N :=
    add_nonneg (pow_nonneg hs0 _) (pow_nonneg (inv_nonneg.mpr hR.le) _)
  have hraw : ‖fringeSum - squareSum‖ ≤
      ((HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N + TailConst) *
        (1 + ‖y.1‖) ^ κc * (s ^ N + R⁻¹ ^ N) := by
    rw [hdecomp]
    have h := norm_add_le
      ((∑ jQ ∈ Finset.range N, headTerm jQ) -
        ∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ)) outerSum
    have hsub := norm_sub_le (∑ jQ ∈ Finset.range N, headTerm jQ)
      (∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ))
    have hprofile' := hprofile
    rw [← Finset.sum_sub_distrib] at hprofile'
    calc ‖(∑ jQ ∈ Finset.range N, headTerm jQ) -
          ∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ) + outerSum‖
        ≤ ‖(∑ jQ ∈ Finset.range N, headTerm jQ) -
            ∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ)‖ + ‖outerSum‖ := h
      _ ≤ (‖∑ jQ ∈ Finset.range N, headTerm jQ‖ +
            ‖∑ jQ ∈ Finset.range N, (squareProfile jQ - triangleProfile jQ)‖) + ‖outerSum‖ := by
          exact add_le_add hsub (le_refl _)
      _ ≤ (HeadConst * Z ^ N * (s ^ N + R⁻¹ ^ N) +
            ProfileConst * Z ^ N * s ^ N * V ^ N) + TailConst * R⁻¹ ^ N := by
          exact add_le_add (add_le_add hhead hprofile') houter
      _ ≤ ((HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N + TailConst) *
            (1 + ‖y.1‖) ^ κc * (s ^ N + R⁻¹ ^ N) := by
          rw [hZfactor]
          have hTail : TailConst * R⁻¹ ^ N ≤
              TailConst * ((1 + ‖y.1‖) ^ κc) * (s ^ N + R⁻¹ ^ N) := by
            calc TailConst * R⁻¹ ^ N ≤ TailConst * (s ^ N + R⁻¹ ^ N) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hs0 _)) hTail0
              _ = (TailConst * 1) * (s ^ N + R⁻¹ ^ N) := by ring
              _ ≤ (TailConst * ((1 + ‖y.1‖) ^ κc)) * (s ^ N + R⁻¹ ^ N) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpoly1 hTail0) hsumNonneg
              _ = TailConst * ((1 + ‖y.1‖) ^ κc) * (s ^ N + R⁻¹ ^ N) := by ring
          have hMain :
              HeadConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                  (s ^ N + R⁻¹ ^ N) +
                ProfileConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                  s ^ N * V ^ N ≤
              (HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N *
                (1 + ‖y.1‖) ^ κc * (s ^ N + R⁻¹ ^ N) := by
            have hSle : s ^ N ≤ s ^ N + R⁻¹ ^ N := le_add_of_nonneg_right
              (pow_nonneg (inv_nonneg.mpr hR.le) N)
            have hHead0' : 0 ≤ HeadConst := hHead0
            have hProf0' : 0 ≤ ProfileConst := hProfileConst0
            have hFact0 : 0 ≤ (32 / 29 : ℝ) ^ N := by positivity
            have hPol0 : 0 ≤ (1 + ‖y.1‖) ^ κc := by linarith [hpoly1]
            have hVpow0 : 0 ≤ V ^ N := pow_nonneg hV0 N
            have htermProf :
                ProfileConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                    s ^ N * V ^ N ≤
                  ProfileConst * V ^ N * ((32 / 29 : ℝ) ^ N *
                    (1 + ‖y.1‖) ^ κc) * (s ^ N + R⁻¹ ^ N) := by
              calc _ = (ProfileConst * ((32 / 29 : ℝ) ^ N *
                    (1 + ‖y.1‖) ^ κc) * V ^ N) * s ^ N := by ring
                _ ≤ (ProfileConst * ((32 / 29 : ℝ) ^ N *
                    (1 + ‖y.1‖) ^ κc) * V ^ N) * (s ^ N + R⁻¹ ^ N) :=
                      mul_le_mul_of_nonneg_left hSle
                        (mul_nonneg (mul_nonneg hProf0' (mul_nonneg hFact0 hPol0)) hVpow0)
                _ = _ := by ring
            calc
              _ ≤ HeadConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                    (s ^ N + R⁻¹ ^ N) +
                  ProfileConst * V ^ N * ((32 / 29 : ℝ) ^ N *
                    (1 + ‖y.1‖) ^ κc) * (s ^ N + R⁻¹ ^ N) :=
                    add_le_add (le_refl _) htermProf
              _ = _ := by ring
          calc
            _ =
                (HeadConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                    (s ^ N + R⁻¹ ^ N) +
                  ProfileConst * ((32 / 29 : ℝ) ^ N * (1 + ‖y.1‖) ^ κc) *
                    s ^ N * V ^ N) + TailConst * R⁻¹ ^ N := by ring
            _ ≤
                (HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N *
                    (1 + ‖y.1‖) ^ κc * (s ^ N + R⁻¹ ^ N) +
                  TailConst * ((1 + ‖y.1‖) ^ κc) * (s ^ N + R⁻¹ ^ N) :=
                    add_le_add hMain hTail
            _ = _ := by ring
  have hmid' : (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G :=
    ⟨hball, hθQ, hθinner, hsa⟩
  have hkernel :
      ‖additivePrefix_largeFringeKernel hmodel X G word sign n' π r0 uExp vExp p y -
          additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp N y‖ ≤
        Ubd * (((HeadConst + ProfileConst * V ^ N) * (32 / 29 : ℝ) ^ N + TailConst) *
          (1 + ‖y.1‖) ^ κc * (s ^ N + R⁻¹ ^ N)) := by
    rw [hkey, norm_mul]
    exact mul_le_mul (hUbd (y.1, y.2.2) hmid') hraw (norm_nonneg _) hUbd0
  simpa [C, s, R, κc, mul_assoc, mul_left_comm, mul_comm] using hkernel

end Hilbert16.AdditiveA
