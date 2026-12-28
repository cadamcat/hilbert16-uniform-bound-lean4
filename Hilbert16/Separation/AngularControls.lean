import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.OuterPhase
/-!
Angular estimates are preserved when their positive constant, buffer power
and vanishing error modulus increase. Rooms, contours, raw determinations
and side parameters remain fixed. Source: §2, lines 581–774; §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

private theorem scaled_upper_mono {x c d t : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hx : 0 ≤ x) (h : x ≤ c * t) : x ≤ d * t := by
  have ht : 0 ≤ t := by
    by_contra hneg
    have hct := mul_neg_of_pos_of_neg hc (lt_of_not_ge hneg)
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right hcd ht)

private theorem enteringExceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · unfold FreePath.exceptional
    split <;> rename_i hanchor
    · norm_num
    · exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ hanchor])
  · exact le_rfl

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Enlarge numerical controls without changing any angular or analytic
data. Every estimate, including the lower width and retained-buffer
bounds and the exceptional-speed clauses, is preserved. -/
noncomputable def enlargeAngularControls (geometry : AngularGeometry P)
    (constant : ℝ) (hconstant : geometry.constant ≤ constant)
    (bufferPower : ℕ) (hbuffer : geometry.bufferPower ≤ bufferPower)
    (error : VanishingModulus) (herror : ∀ u, geometry.error.value u ≤ error.value u) :
    AngularGeometry P := by
  have hpositive : 0 < constant := geometry.constant_positive.trans_le hconstant
  have hbufferTerm (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ (geometry.room sign j).domain) :
      P.scale j z.re / (constant * Real.rpow (P.referenceLog j z.re) (geometry.sidePower + 1)) ≤
        P.scale j z.re /
          (geometry.constant * Real.rpow (P.referenceLog j z.re) (geometry.sidePower + 1)) := by
    have hf := geometry.reference_positive sign j j z.re hz.1
    have hp : 0 < Real.rpow (P.referenceLog j z.re) (geometry.sidePower + 1) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans hf) _
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos geometry.constant_positive hp) (mul_le_mul_of_nonneg_right hconstant hp.le)
  exact { geometry with
    constant := constant
    constant_positive := hpositive
    bufferPower := bufferPower
    error := error
    real_rate_bounds := by
      intro sign j i u hu
      obtain ⟨hlower, hupper⟩ := geometry.real_rate_bounds sign j i u hu
      have hf := geometry.reference_positive sign j i u hu
      refine ⟨(div_le_div_of_nonneg_left (by linarith) geometry.constant_positive hconstant).trans
        hlower, ?_⟩
      simpa only [mul_assoc] using scaled_upper_mono geometry.constant_positive hconstant
        (geometry.rates_positive sign i u (by rwa [geometry.common_start] at hu ⊢)).le
        (by simpa only [mul_assoc] using hupper)
    real_gap_bounds := by
      intro sign j i l u hu hil
      obtain ⟨hlower, hupper⟩ := geometry.real_gap_bounds sign j i l u hu hil
      have hspeed := sub_pos.mpr (geometry.real_rate_order sign j i l u hu hil)
      refine ⟨?_, ?_⟩
      · by_cases hgap : 0 ≤ P.referenceLog i u - P.referenceLog l u
        · exact (div_le_div_of_nonneg_left hgap geometry.constant_positive hconstant).trans hlower
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hgap) hpositive.le).trans hspeed.le
      · simpa only [mul_assoc] using scaled_upper_mono geometry.constant_positive hconstant
          hspeed.le (by simpa only [mul_assoc] using hupper)
    relative_gap_speed := by
      intro sign j i hi u hu
      exact (geometry.relative_gap_speed sign j i hi u hu).trans
        (mul_le_mul_of_nonneg_right hconstant
          (geometry.rates_positive sign _ u (by rwa [geometry.common_start] at hu ⊢)).le)
    reference_jet_bounds := by
      intro sign j i r u hr horder hu
      simpa only [mul_assoc] using scaled_upper_mono geometry.constant_positive hconstant
        (norm_nonneg _) (by simpa only [mul_assoc] using
          geometry.reference_jet_bounds sign j i r u hr horder hu)
    gap_jet_bounds := by
      intro sign j i l r u hil hr horder hu
      simpa only [mul_assoc] using scaled_upper_mono geometry.constant_positive hconstant
        (norm_nonneg _) (by simpa only [mul_assoc] using
          geometry.gap_jet_bounds sign j i l r u hil hr horder hu)
    second_rate_small := by
      intro sign j i u hu
      exact (geometry.second_rate_small sign j i u hu).trans
        (mul_le_mul_of_nonneg_right (herror u) (sq_nonneg _))
    angular_width := by
      intro sign j z hz
      exact (geometry.angular_width sign j z hz).trans
        (div_le_div_of_nonneg_right hconstant (geometry.rates_positive sign j z.re hz.1).le)
    angular_real := fun sign j i z hji hz => (geometry.angular_real sign j i z hji hz).trans
      (herror z.re)
    angular_imaginary := by
      intro sign j i z hji hz
      exact (geometry.angular_imaginary sign j i z hji hz).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (herror z.re) (abs_nonneg _))
          (geometry.rates_positive sign i z.re (by
            have h := hz.1
            rwa [geometry.common_start] at h ⊢)).le)
    angular_gap := by
      intro sign j i l z hji hil hz
      exact (geometry.angular_gap sign j i l z hji hil hz).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (herror z.re) (abs_nonneg _))
          (sub_nonneg.mpr (geometry.real_rate_order sign j i l z.re hz.1 hil).le))
    angular_speed := by
      intro sign j i z hji hz
      exact (geometry.angular_speed sign j i z hji hz).trans
        (mul_le_mul_of_nonneg_right (herror z.re)
          (geometry.rates_positive sign i z.re (by
            have h := hz.1
            rwa [geometry.common_start] at h ⊢)).le)
    vertical_real_speed := by
      intro sign j i z hji hz
      exact (geometry.vertical_real_speed sign j i z hji hz).trans
        (mul_le_mul_of_nonneg_right (herror z.re)
          (geometry.rates_positive sign i z.re (by
            have h := hz.1
            rwa [geometry.common_start] at h ⊢)).le)
    free_path_jets := by
      intro sign j l r z hji hr hz
      exact (geometry.free_path_jets sign j l r z hji hr hz).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hconstant
          (zero_lt_one.trans (geometry.reference_positive sign j _ z.re hz.1)).le))
    collar_width_lower := by
      intro sign j u hu
      exact (div_le_div_of_nonneg_left (geometry.epsilon_positive j).le
        (mul_pos geometry.constant_positive (pow_pos (geometry.rates_positive sign j u hu) 2))
        (mul_le_mul_of_nonneg_right hconstant (sq_nonneg _))).trans
          (geometry.collar_width_lower sign j u hu)
    collar_width_upper := by
      intro sign j u hu
      exact (geometry.collar_width_upper sign j u hu).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hconstant (geometry.epsilon_positive j).le) (sq_nonneg _))
    side_width_lower := by
      intro sign j u hu
      have hr := geometry.rates_positive sign j u hu
      have hf := geometry.reference_positive sign j j u hu
      have hcp := geometry.constant_positive
      have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + P.referenceLog j u by linarith) hbuffer
      exact (div_le_div_of_nonneg_left (by norm_num)
        (by positivity : 0 < geometry.constant * P.rate j u *
          (1 + P.referenceLog j u) ^ geometry.bufferPower)
        (mul_le_mul (mul_le_mul_of_nonneg_right hconstant hr.le) hpow
          (by positivity) (by positivity))).trans (geometry.side_width_lower sign j u hu)
    side_approximation := fun sign j z hz => (geometry.side_approximation sign j z hz).trans
      (herror z.re)
    good_cost := by
      intro sign j z hz
      simpa only [mul_assoc] using scaled_upper_mono geometry.constant_positive hconstant
        (scale_re_pos_on_band geometry le_rfl hz.1).le
        (by simpa only [mul_assoc] using geometry.good_cost sign j z hz)
    retained_buffer := by
      intro sign j i z hji hz
      have hf := geometry.reference_positive sign j i z.re hz.1
      exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (pow_le_pow_right₀ (show 1 ≤ 1 + P.referenceLog i z.re by linarith) hbuffer)).trans
          (geometry.retained_buffer sign j i z hji hz)
    side_buffer := fun sign j z hz =>
      (add_le_add_right (hbufferTerm sign j z hz.1) _).trans (geometry.side_buffer sign j z hz)
    later_ratio := by
      intro sign j i l z hji hil hz
      exact (geometry.later_ratio sign j i l z hji hil hz).trans
        (mul_le_mul_of_nonneg_right (herror z.re) (scale_re_pos_on_band geometry hji.le hz.1).le)
    later_join_cost := by
      intro sign j i z hji hz
      have hcost : 0 ≤ P.joinCost j z.re := div_nonneg (Real.exp_pos _).le
        (geometry.rates_positive sign j z.re hz.1.1).le
      exact (geometry.later_join_cost sign j i z hji hz).trans
        (mul_le_mul_of_nonneg_right (herror z.re) hcost)
    exceptional_speed_bound := by
      intro sign j hj z hz
      exact (geometry.exceptional_speed_bound sign j hj z hz).trans (add_le_add
        (mul_le_mul_of_nonneg_right hconstant (enteringExceptional_nonnegative P j))
        (mul_le_mul_of_nonneg_right (herror z.re) (scale_re_pos_on_band geometry le_rfl hz).le))
    exceptional_large_speed := by
      intro sign j hj u hu hlarge
      exact (div_le_div_of_nonneg_left (by positivity) geometry.constant_positive hconstant).trans
        (geometry.exceptional_large_speed sign j hj u hu (hconstant.trans_lt hlarge))
    inward_buffer := fun sign j z hz hside =>
      (add_le_add_right (hbufferTerm sign j z hz) _).trans (geometry.inward_buffer sign j z hz hside) }

/-- Numerical enlargement is itself an angular narrowing with identical
domains and all inner determinations and joins retained exactly. -/
noncomputable def enlargeAngularNarrowing (geometry : AngularGeometry P) (p : Fin m)
    (constant : ℝ) (hconstant : geometry.constant ≤ constant)
    (bufferPower : ℕ) (hbuffer : geometry.bufferPower ≤ bufferPower)
    (error : VanishingModulus) (herror : ∀ u, geometry.error.value u ≤ error.value u) :
    AngularNarrowing geometry p where
  geometry := enlargeAngularControls geometry constant hconstant bufferPower hbuffer error herror
  domains := fun _ _ => subset_rfl
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  coupled_subset := fun _ => subset_rfl

end Hilbert16.Separation

#print axioms Hilbert16.Separation.enlargeAngularControls
#print axioms Hilbert16.Separation.enlargeAngularNarrowing
