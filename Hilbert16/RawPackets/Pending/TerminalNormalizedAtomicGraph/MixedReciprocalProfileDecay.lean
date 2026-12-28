import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # Reciprocal cuts make all normalized mixed profiles small -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem mixed_rate_growth_of_limit_cases (R : MixedRateList) (r : ℝ) (hr : 0 ≤ r)
    (positive : 0 < r → ∀ j, 0 < R.rate r j)
    (zero : r = 0 → ∀ j, 0 ≤ R.intercept j ∧ (R.intercept j = 0 → 0 < R.slope j)) :
    ∀ j, 0 < R.rate r j ∨ (r = 0 ∧ R.intercept j = 0 ∧ 0 < R.slope j) := by
  intro j
  by_cases hz : r = 0
  · have hj := zero hz j
    rcases eq_or_lt_of_le hj.1 with h | h
    · exact Or.inr ⟨hz,h.symm,hj.2 h.symm⟩
    · apply Or.inl
      simpa only [hz,MixedRateList.rate,mul_zero,add_zero] using (Rat.cast_pos.mpr h : (0 : ℝ) < (R.intercept j : ℝ))
  · exact Or.inl (positive (lt_of_le_of_ne hr (Ne.symm hz)) j)

/-- A layer is paid either by elapsed L-action or elapsed W-action. -/
theorem mixed_profile_coordinate_elapsed_bound (R : MixedRateList) (j : Fin R.count)
    (L W t A k : ℝ) (e : Space R.count) (hL : 0 < L) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hl : A ≤ L*t) (hw : A ≤ W*t)
    (rate : k ≤ R.rate (W/L) j ∨ k*(W/L) ≤ R.rate (W/L) j) :
    |mixedProfiles R L W t e j| ≤ ‖e‖*Real.exp (-k*A) := by
  have haction : k*A ≤ R.rate (W/L) j*(L*t) := by
    rcases rate with h | h
    · exact mul_le_mul h hl hA (hk.trans h)
    · have hh := mul_le_mul_of_nonneg_right h hL.le
      have he : (k*(W/L))*L = k*W := by field_simp
      rw [he] at hh
      calc
        k*A ≤ k*(W*t) := mul_le_mul_of_nonneg_left hw hk
        _ = (k*W)*t := by ring
        _ ≤ (R.rate (W/L) j*L)*t := mul_le_mul_of_nonneg_right hh ht
        _ = R.rate (W/L) j*(L*t) := by ring
  have he : Real.exp (-R.rate (W/L) j*L*t) ≤ Real.exp (-k*A) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [haction]
  simp only [mixedProfiles,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm e j)
      (Real.exp_nonneg _))

/-- One fixed sufficiently large cut controls the whole finite profile
list. Zero-intercept layers are controlled by the second elapsed action;
their rate in the first clock need not have a positive limit.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_reciprocal_profiles_eventually_small (R : MixedRateList) (r amp ε : ℝ)
    (hε : 0 < ε) (L W : ℕ → ℝ) (e : ℕ → Space R.count)
    (positive : ∀ n, 0 < L n ∧ 0 < W n) (bounded : ∀ n, ‖e n‖ ≤ amp)
    (ratio : Tendsto (fun n => W n/L n) atTop (𝓝 r))
    (growth : ∀ j, 0 < R.rate r j ∨ (r = 0 ∧ R.intercept j = 0 ∧ 0 < R.slope j)) :
    ∃ B : ℝ, 0 < B ∧ ∀ A : ℝ, B ≤ A → ∀ᶠ n in atTop,
      ‖mixedProfiles R (L n) (W n) (mixedReciprocalCut A (L n) (W n)) (e n)‖ < ε := by
  classical
  have per (j : Fin R.count) : ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop,
      k ≤ R.rate (W n/L n) j ∨ k*(W n/L n) ≤ R.rate (W n/L n) j := by
    rcases growth j with h | ⟨_,hz,hp⟩
    · have ht : Tendsto (fun n => R.rate (W n/L n) j) atTop (𝓝 (R.rate r j)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul ratio)
      exact ⟨R.rate r j/2,half_pos h,(ht.eventually (lt_mem_nhds (half_lt_self h))).mono
        (fun _ hn => Or.inl hn.le)⟩
    · refine ⟨(R.slope j : ℝ),Rat.cast_pos.mpr hp,Eventually.of_forall fun n => Or.inr ?_⟩
      simp only [MixedRateList.rate,hz,Rat.cast_zero,zero_add,le_refl]
  choose k hk hguard using per
  have small (j : Fin R.count) : ∃ b : ℝ, ∀ A ≥ b, amp*Real.exp (-k j*A) < ε := by
    have ht : Tendsto (fun A : ℝ => amp*Real.exp (-k j*A)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,neg_mul,id_eq] using
        (tendsto_const_nhds (x := amp)).mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hk j)))
    exact eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  choose b hb using small
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro A hA
  have hA₀ : 0 ≤ A := (zero_le_one.trans (le_max_left _ _)).trans hA
  filter_upwards [eventually_all.mpr hguard] with n hn
  apply (pi_norm_lt_iff hε).mpr
  intro j
  have hc := mixedReciprocalCut_bounds A (L n) (W n) hA₀ (positive n).1 (positive n).2
  have he := mixed_profile_coordinate_elapsed_bound R j (L n) (W n)
    (mixedReciprocalCut A (L n) (W n)) A (k j) (e n)
    (positive n).1 hc.1 hA₀ (hk j).le hc.2.1 hc.2.2 (hn j)
  rw [Real.norm_eq_abs]
  exact (he.trans (mul_le_mul_of_nonneg_right (bounded n) (Real.exp_nonneg _))).trans_lt
    (hb j A ((hM (mem_range_self j)).trans ((le_max_right _ _).trans hA)))

end Hilbert16.RawPackets
