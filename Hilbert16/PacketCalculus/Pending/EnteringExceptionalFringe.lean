import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform control of entering exceptional constants on an owning fringe -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.CleanRoom

/- Source: 02-flags.tex:793–805,824–834; 03-separation.tex:132–155;
04-calculus.tex:299–304.
Use enteringExceptional_le_log_speed_anchor at j+1, common_start and
A.start_floor, then real_rate_bounds and A.polylog_bound. This bounds D by
max c (log(c^2) + (polylogBound+1)*f + startFloor), for c=max 1 commonBound.
The side buffer bounds the current phase below by exp(f)/(c*f^5).
Choose a common onset where their ratio is below eta using exponential
versus polynomial decay. Request that lower bound for every logarithm;
A.logarithm_comparisons supplies the required expression provenance.
-/

/-- A fixed positive multiple of `x ^ 5` is below the exponential once `x` is
large enough. -/
private theorem mul_pow_five_le_exp {K x : ℝ} (hK : 0 ≤ K) (hx : 720 * K ≤ x) :
    K * x ^ 5 ≤ Real.exp x := by
  have hx0 : 0 ≤ x := by linarith
  have h5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have hstep : K * x ^ 5 ≤ x ^ 6 / 720 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 720)]
    have hmul : 720 * K * x ^ 5 ≤ x * x ^ 5 :=
      mul_le_mul_of_nonneg_right hx h5
    calc (K * x ^ 5) * 720 = 720 * K * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := hmul
      _ = x ^ 6 := by ring
  have h := Real.pow_div_factorial_le_exp x hx0 6
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h
  exact hstep.trans h

/-- The logarithm of a product of a square, a power and a polylogarithmic
factor grows at most affinely. -/
private theorem log_mul_pow_le {c f : ℝ} {N : ℕ} (hc : 0 < c) (hf : 1 ≤ f) :
    Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) ≤
      2 * Real.log c + ((N : ℝ) + 1) * f := by
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have hlogf0 : 0 ≤ Real.log f := Real.log_nonneg hf
  have h1 : 0 < 1 + Real.log f := by linarith
  have hlogf : Real.log f ≤ f := by
    have := Real.log_le_sub_one_of_pos hf0
    linarith
  have hlogle : Real.log (1 + Real.log f) ≤ f := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 hc.ne') hf0.ne') (pow_ne_zero N h1.ne'),
    Real.log_mul (pow_ne_zero 2 hc.ne') hf0.ne', Real.log_pow, Real.log_pow]
  push_cast
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- Above an explicit floor the maximum of a constant and an affine function
of the logarithm is below the prescribed fraction of the exponential decay
of the scale. -/
private theorem max_affine_le_exp_div {c f C0 eta : ℝ} {N : ℕ}
    (hc : 1 ≤ c) (heta : 0 < eta) (hC0 : 0 ≤ C0) (hf : 1 ≤ f)
    (hK1 : 720 * (c ^ 2 / eta) ≤ f)
    (hK2 : 5040 * c * (C0 + ((N : ℝ) + 1)) / eta ≤ f) :
    max c (C0 + ((N : ℝ) + 1) * f) ≤ eta * (Real.exp f / (c * f ^ 5)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have hdf : 0 < c * f ^ 5 := by positivity
  have hK2' : C0 + ((N : ℝ) + 1) ≤ eta / (5040 * c) * f := by
    have hpos : 0 < eta / (5040 * c) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hK2 hpos.le
    have heq : 5040 * c * (C0 + ((N : ℝ) + 1)) / eta * (eta / (5040 * c)) =
        C0 + ((N : ℝ) + 1) := by
      field_simp
    rw [heq] at hmul
    calc C0 + ((N : ℝ) + 1) ≤ f * (eta / (5040 * c)) := hmul
      _ = eta / (5040 * c) * f := by ring
  have hpart2 : C0 + ((N : ℝ) + 1) * f ≤ eta * (Real.exp f / (c * f ^ 5)) := by
    have hexp7 : f ^ 7 / 5040 ≤ Real.exp f := by
      have h := Real.pow_div_factorial_le_exp f hf0.le 7
      have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
      rwa [hfac] at h
    have hlow : eta * (f ^ 2 / (5040 * c)) ≤ eta * (Real.exp f / (c * f ^ 5)) := by
      apply mul_le_mul_of_nonneg_left _ heta.le
      have heq : f ^ 7 / 5040 / (c * f ^ 5) = f ^ 2 / (5040 * c) := by
        field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right hexp7 hdf.le
    have hkey : C0 + ((N : ℝ) + 1) * f ≤ eta * (f ^ 2 / (5040 * c)) := by
      have h1 : C0 ≤ C0 * f := by
        calc C0 = C0 * 1 := by ring
          _ ≤ C0 * f := mul_le_mul_of_nonneg_left hf hC0
      calc C0 + ((N : ℝ) + 1) * f = C0 + ((N : ℝ) + 1) * f := rfl
        _ ≤ C0 * f + ((N : ℝ) + 1) * f := by linarith
        _ = (C0 + ((N : ℝ) + 1)) * f := by ring
        _ ≤ (eta / (5040 * c) * f) * f := mul_le_mul_of_nonneg_right hK2' hf0.le
        _ = eta * (f ^ 2 / (5040 * c)) := by
          field_simp
    exact hkey.trans hlow
  have hpart1 : c ≤ eta * (Real.exp f / (c * f ^ 5)) := by
    have hK1' : c ^ 2 / eta * f ^ 5 ≤ Real.exp f :=
      mul_pow_five_le_exp (by positivity : (0 : ℝ) ≤ c ^ 2 / eta) hK1
    have hgoal : c * (c * f ^ 5) ≤ eta * Real.exp f := by
      have hmul := mul_le_mul_of_nonneg_left hK1' heta.le
      have heq : eta * (c ^ 2 / eta * f ^ 5) = c ^ 2 * f ^ 5 := by field_simp
      rw [heq] at hmul
      calc c * (c * f ^ 5) = c ^ 2 * f ^ 5 := by ring
        _ ≤ eta * Real.exp f := hmul
    calc c = c * (c * f ^ 5) / (c * f ^ 5) := by field_simp
      _ ≤ eta * Real.exp f / (c * f ^ 5) := (div_le_div_iff_of_pos_right hdf).mpr hgoal
      _ = eta * (Real.exp f / (c * f ^ 5)) := by ring
  exact max_le hpart1 hpart2

/-- The entering exceptional constant of the next band is bounded by the
anchored rate expression of the current band. -/
private theorem enteringExceptional_succ_le_anchor {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ)
    (hu : (G.room sign j).start < u) {c : ℝ} (hc : G.constant ≤ c) :
    P.enteringExceptional ⟨j.val + 1, h⟩ ≤
      max c (Real.log (c * P.rate j u) + P.anchor - u) := by
  have hstart : (G.room sign ⟨j.val + 1, h⟩).start < u := by
    simpa only [G.common_start] using hu
  have hpos : 0 < (⟨j.val + 1, h⟩ : Fin m).val := by simp
  have hmain := enteringExceptional_le_log_speed_anchor G sign ⟨j.val + 1, h⟩ hpos u hstart
    (c := c) hc
  have hpred : (⟨(⟨j.val + 1, h⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j :=
    Fin.ext (by simp)
  rwa [hpred] at hmain

/-- Entering exceptional constants are uniformly negligible on the preceding
fringe, at a fixed backward allowance and common logarithmic exponent.
Source: 02-flags.tex:793–805,824–834; 03-separation.tex:132–155;
04-calculus.tex:299–304. -/
theorem enteringExceptional_on_fringe_small_numerical {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (eta : ℝ) (positive : 0 < eta) :
    ∃ H : RateThreshold m,
      CommonFar A H ∧
      ∀ i sign (j : Fin m) (h : j.val + 1 < m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe →
        H.Ready (A.test i).path z.re →
        (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ ≤
          eta * (((A.test i).geometry.determination sign j).scale j z).re := by
  classical
  let c : ℝ := max 1 A.commonBound
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  let N : ℕ := A.polylogBound
  refine ⟨⟨(List.finRange m).map fun j =>
      (RateExpression.logarithm j,
        max 1 (max (720 * (c ^ 2 / eta))
          (5040 * c * ((|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1)) / eta)))⟩,
    ?_, ?_⟩
  · intro e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨j, rfl⟩
  · intro i sign j h z hz hReady
    have hconst : (A.test i).geometry.constant ≤ c :=
      (A.geometry_bound i).trans (le_max_right _ _)
    have hstart : ((A.test i).geometry.room sign j).start < z.re := hz.1.1
    have hf1 : 1 ≤ (A.test i).path.referenceLog j z.re :=
      le_of_lt ((A.test i).geometry.reference_positive sign j j z.re hstart)
    have hf0 : 0 < (A.test i).path.referenceLog j z.re :=
      lt_of_lt_of_le zero_lt_one hf1
    have hC0 : 0 ≤ |2 * Real.log c| + |A.startFloor| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    -- readiness gives the common logarithm floor
    have hKle : max 1 (max (720 * (c ^ 2 / eta))
        (5040 * c * ((|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1)) / eta)) ≤
        (A.test i).path.referenceLog j z.re := by
      have hm := hReady (RateExpression.logarithm j,
        max 1 (max (720 * (c ^ 2 / eta))
          (5040 * c * ((|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1)) / eta)))
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      simpa [RateExpression.eval] using hm
    have hK1 : 720 * (c ^ 2 / eta) ≤ (A.test i).path.referenceLog j z.re :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hKle)
    have hK2 : 5040 * c * ((|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1)) / eta ≤
        (A.test i).path.referenceLog j z.re :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hKle)
    -- the rate is bounded by a logarithm times a polylogarithm
    have h1f : (0 : ℝ) < 1 + Real.log ((A.test i).path.referenceLog j z.re) := by
      have := Real.log_nonneg hf1
      linarith
    have hpoly : (A.test i).geometry.polylogPower ≤ N := A.polylog_bound i
    have hrate : (A.test i).path.rate j z.re ≤
        c * (A.test i).path.referenceLog j z.re *
          (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N := by
      calc (A.test i).path.rate j z.re
          ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j z.re *
              (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^
                (A.test i).geometry.polylogPower :=
            ((A.test i).geometry.real_rate_bounds sign j j z.re hstart).2
        _ ≤ c * (A.test i).path.referenceLog j z.re *
              (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^
                (A.test i).geometry.polylogPower := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg h1f.le _)
            exact mul_le_mul_of_nonneg_right hconst hf0.le
        _ ≤ c * (A.test i).path.referenceLog j z.re *
              (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by linarith [Real.log_nonneg hf1] : (1 : ℝ) ≤
              1 + Real.log ((A.test i).path.referenceLog j z.re)) hpoly
    -- the anchored logarithm is bounded affinely
    have hlogstep : Real.log (c * (A.test i).path.rate j z.re) +
        (A.test i).path.anchor - z.re ≤
        (|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1) *
          (A.test i).path.referenceLog j z.re := by
      have hcle : c * (A.test i).path.rate j z.re ≤
          c ^ 2 * (A.test i).path.referenceLog j z.re *
            (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N := by
        calc c * (A.test i).path.rate j z.re
            ≤ c * (c * (A.test i).path.referenceLog j z.re *
                (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N) :=
              mul_le_mul_of_nonneg_left hrate hc0.le
          _ = c ^ 2 * (A.test i).path.referenceLog j z.re *
                (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N := by ring
      have hpos1 : 0 < c * (A.test i).path.rate j z.re :=
        mul_pos hc0 ((A.test i).geometry.rates_positive sign j z.re hstart)
      have hlog1 : Real.log (c * (A.test i).path.rate j z.re) ≤
          Real.log (c ^ 2 * (A.test i).path.referenceLog j z.re *
            (1 + Real.log ((A.test i).path.referenceLog j z.re)) ^ N) :=
        Real.log_le_log hpos1 hcle
      have hlog2 := log_mul_pow_le (c := c) (f := (A.test i).path.referenceLog j z.re)
        (N := N) hc0 hf1
      have hanch : (A.test i).path.anchor - z.re ≤ A.startFloor := by
        have hs := A.start_floor i sign ⟨j.val + 1, h⟩ (by simp)
        have hst : ((A.test i).geometry.room sign ⟨j.val + 1, h⟩).start < z.re := by
          simpa only [(A.test i).geometry.common_start] using hstart
        linarith
      have h1 : 2 * Real.log c ≤ |2 * Real.log c| := le_abs_self _
      have h2 : A.startFloor ≤ |A.startFloor| := le_abs_self _
      linarith
    -- the side buffer bounds the scale below
    have hsum : 0 ≤ ∑ i' ∈ Finset.univ.filter (j < ·),
        (((A.test i).geometry.determination sign j).scale i' z).re := by
      apply Finset.sum_nonneg
      intro i' hi'
      have hji : j ≤ i' := le_of_lt (Finset.mem_filter.mp hi').2
      have hret := (A.test i).geometry.retained_buffer sign j i' z hji hz.1
      have hnum : 0 < (A.test i).path.scale i' z.re := by
        simpa only [FreePath.scale] using Real.exp_pos ((A.test i).path.referenceLog i' z.re)
      have hden : 0 < (1 + (A.test i).path.referenceLog i' z.re) ^
          (A.test i).geometry.bufferPower := by
        apply pow_pos
        have := (A.test i).geometry.reference_positive sign j i' z.re hstart
        linarith
      have := div_pos hnum hden
      linarith
    have hterm : (A.test i).path.scale j z.re /
        ((A.test i).geometry.constant * Real.rpow ((A.test i).path.referenceLog j z.re)
          ((A.test i).geometry.sidePower + 1)) ≤
        (((A.test i).geometry.determination sign j).scale j z).re := by
      have hmul := mul_nonneg (le_of_lt (A.test i).geometry.sideWeight_positive) hsum
      have := (A.test i).geometry.side_buffer sign j z hz
      linarith
    have hscale : (A.test i).path.scale j z.re = Real.exp ((A.test i).path.referenceLog j z.re) :=
      rfl
    have hrpow : Real.rpow ((A.test i).path.referenceLog j z.re)
        ((A.test i).geometry.sidePower + 1) ≤
        ((A.test i).path.referenceLog j z.re) ^ 5 := by
      have hupper : (A.test i).geometry.sidePower + 1 ≤ 5 := by
        have := (A.test i).geometry.sidePower_upper
        linarith
      have := Real.rpow_le_rpow_of_exponent_le hf1 hupper
      simpa [Real.rpow_natCast] using this
    have hdenpos : 0 < (A.test i).geometry.constant *
        Real.rpow ((A.test i).path.referenceLog j z.re)
          ((A.test i).geometry.sidePower + 1) :=
      mul_pos (A.test i).geometry.constant_positive (Real.rpow_pos_of_pos hf0 _)
    have hdenle : (A.test i).geometry.constant *
        Real.rpow ((A.test i).path.referenceLog j z.re) ((A.test i).geometry.sidePower + 1) ≤
        c * ((A.test i).path.referenceLog j z.re) ^ 5 := by
      calc (A.test i).geometry.constant *
            Real.rpow ((A.test i).path.referenceLog j z.re)
              ((A.test i).geometry.sidePower + 1)
          ≤ c * Real.rpow ((A.test i).path.referenceLog j z.re)
              ((A.test i).geometry.sidePower + 1) :=
            mul_le_mul_of_nonneg_right hconst (Real.rpow_pos_of_pos hf0 _).le
        _ ≤ c * ((A.test i).path.referenceLog j z.re) ^ 5 :=
            mul_le_mul_of_nonneg_left hrpow hc0.le
    have hSlow : Real.exp ((A.test i).path.referenceLog j z.re) /
        (c * ((A.test i).path.referenceLog j z.re) ^ 5) ≤
        (((A.test i).geometry.determination sign j).scale j z).re := by
      calc Real.exp ((A.test i).path.referenceLog j z.re) /
            (c * ((A.test i).path.referenceLog j z.re) ^ 5)
          ≤ Real.exp ((A.test i).path.referenceLog j z.re) /
              ((A.test i).geometry.constant *
                Real.rpow ((A.test i).path.referenceLog j z.re)
                  ((A.test i).geometry.sidePower + 1)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hdenpos hdenle
        _ = (A.test i).path.scale j z.re /
              ((A.test i).geometry.constant *
                Real.rpow ((A.test i).path.referenceLog j z.re)
                  ((A.test i).geometry.sidePower + 1)) := by rw [hscale]
        _ ≤ _ := hterm
    -- assemble
    have hmax := max_affine_le_exp_div (c := c) (f := (A.test i).path.referenceLog j z.re)
      (C0 := |2 * Real.log c| + |A.startFloor|) (eta := eta) (N := N) hc1 positive hC0 hf1 hK1 hK2
    have hanchor := enteringExceptional_succ_le_anchor (A.test i).geometry sign j h z.re
      hstart (c := c) hconst
    refine hanchor.trans ?_
    calc max c (Real.log (c * (A.test i).path.rate j z.re) + (A.test i).path.anchor - z.re)
        ≤ max c ((|2 * Real.log c| + |A.startFloor|) + ((N : ℝ) + 1) *
            (A.test i).path.referenceLog j z.re) := max_le_max le_rfl hlogstep
      _ ≤ eta * (Real.exp ((A.test i).path.referenceLog j z.re) /
            (c * ((A.test i).path.referenceLog j z.re) ^ 5)) := hmax
      _ ≤ eta * (((A.test i).geometry.determination sign j).scale j z).re :=
          mul_le_mul_of_nonneg_left hSlow positive.le

/-- The selected numerical comparisons come from the family expressions. -/
theorem enteringExceptional_on_fringe_small {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (eta : ℝ) (positive : 0 < eta) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (h : j.val + 1 < m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe →
        H.Ready (A.test i).path z.re →
        (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ ≤
          eta * (((A.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨H, numerical, estimate⟩ := enteringExceptional_on_fringe_small_numerical A eta positive
  exact ⟨H, numerical.expressions, estimate⟩

#print axioms enteringExceptional_on_fringe_small_numerical

end Hilbert16.PacketCalculus.SourceAlgebra
