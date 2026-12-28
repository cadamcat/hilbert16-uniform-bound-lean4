import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Band scales are large below the side beyond a numerical threshold
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

private lemma rpow_le_pow_five {f K : ℝ} (hf : 1 ≤ f) (hK : K ≤ 4) :
    Real.rpow f (K + 1) ≤ (1 + f) ^ 5 := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  calc
    Real.rpow f (K + 1) ≤ Real.rpow f (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hf (by linarith)
    _ = f ^ 5 := by norm_num
    _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ hf0.le (by linarith) _

private lemma exp_div_le_exp_div {f C D K : ℝ}
    (hf : 1 ≤ f) (hC : 0 < C) (hD : 0 < D) (hCD : C ≤ D) (hK : K ≤ 4) :
    Real.exp f / (D * (1 + f) ^ 5) ≤ Real.exp f / (C * Real.rpow f (K + 1)) := by
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hpower := rpow_le_pow_five hf hK
  have hden : C * Real.rpow f (K + 1) ≤ D * (1 + f) ^ 5 :=
    mul_le_mul hCD hpower (Real.rpow_pos_of_pos hf0 _).le hD.le
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos hC (Real.rpow_pos_of_pos hf0 _)) hden

private lemma le_exp_div {K D f : ℝ} (hD : 0 < D) (hf : 1 ≤ f)
    (h : (K * D) * (1 + f) ^ 5 ≤ Real.exp f) :
    K ≤ Real.exp f / (D * (1 + f) ^ 5) := by
  have hpos : 0 < D * (1 + f) ^ 5 := by
    have : 0 < 1 + f := by linarith
    positivity
  have heq : K = (K * D * (1 + f) ^ 5) / (D * (1 + f) ^ 5) := by
    rw [mul_assoc, mul_div_cancel_right₀ K (ne_of_gt hpos)]
  rw [heq]
  exact (div_le_div_iff_of_pos_right hpos).mpr h

private theorem eventually_poly_le_exp (C : ℝ) (P : ℕ) :
    ∀ᶠ y in atTop, C * (1 + y) ^ P ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ P * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0] with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ P := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have : (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y ≤
        1 * Real.exp y := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * (Real.exp (-1) * (Real.exp y)⁻¹)) *
        Real.exp y = (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) by
      field_simp] at this
    linarith
  have h4 : C * (1 + y) ^ P ≤ |C| * (1 + y) ^ P := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have h5 : |C| * (1 + y) ^ P = (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ P * Real.exp (-1)) =
      |C| * (1 + y) ^ P * (Real.exp 1 * Real.exp (-1)) by ring, ← Real.exp_add]; simp
  have h6 : (|C| * Real.exp 1) * ((1 + y) ^ P * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ P * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem entering_collar_subset_belowSide
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (hj : 0 < j.val)
    {z : ℂ} (hzprev : z ∈ (G.room sign ⟨j.val - 1, by omega⟩).collar)
    (hz : z ∈ (G.room sign j).domain) :
    z ∈ (G.room sign j).belowSide := by
  let j' : Fin m := ⟨j.val - 1, by omega⟩
  have hzprev' : z ∈ (G.room sign j').collar := by simpa [j'] using hzprev
  have hprevdom : z ∈ (G.room sign j').domain := hzprev'.1
  have hcommon : G.commonStart < z.re := by
    calc
      G.commonStart = (G.room sign j).start := (G.common_start sign j).symm
      _ < z.re := hz.1
  have hprevStart : (G.room sign j').start < z.re := by
    rw [G.common_start sign j']
    exact hcommon
  have hcurStart : (G.room sign j).start < z.re := hz.1
  have hprevOrd := (G.room sign j').ordered z.re hprevStart
  have hcurOrd := (G.room sign j).ordered z.re hcurStart
  have hj'next : j'.val + 1 < m := by dsimp [j']; omega
  have hidx : (⟨j'.val + 1, hj'next⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp [j']
    omega
  have hnest0 := G.contours_nested sign j' hj'next z.re hcommon
  have hnest : (G.room sign j').side z.re + (G.room sign j').sideWidth z.re <
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := by
    simpa only [hidx] using hnest0
  have hprevWidth : 0 < (G.room sign j').sideWidth z.re :=
    (G.room sign j').side_positive z.re hprevStart
  have hcurCollar : 0 < (G.room sign j).collarWidth z.re :=
    (G.room sign j).collar_positive z.re hcurStart
  have hcurSideWidth : 0 < (G.room sign j).sideWidth z.re :=
    (G.room sign j).side_positive z.re hcurStart
  have hheight : signedHeight sign z <
      (G.room sign j').good z.re + (G.room sign j').collarWidth z.re := by
    have hnear := (abs_lt.mp hzprev'.2).2
    linarith
  have hsep : (G.room sign j').good z.re + (G.room sign j').collarWidth z.re <
      (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := by
    calc
      _ < (G.room sign j').side z.re - (G.room sign j').sideWidth z.re := hprevOrd.2.1
      _ < (G.room sign j').side z.re + (G.room sign j').sideWidth z.re := by linarith
      _ < (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := hnest
  have hgood : (G.room sign j).good z.re < (G.room sign j).side z.re := by
    linarith [hcurOrd.2.1, hcurCollar, hcurSideWidth]
  have hheight' : signedHeight sign z < (G.room sign j).side z.re := by
    calc
      signedHeight sign z < (G.room sign j').good z.re + (G.room sign j').collarWidth z.re := hheight
      _ < (G.room sign j).good z.re - (G.room sign j).collarWidth z.re := hsep
      _ < (G.room sign j).good z.re := by linarith
      _ < (G.room sign j).side z.re := hgood
  exact ⟨hz, hheight'.le⟩

/- Proof sketch. Take `H₀ := ⟨List.ofFn (fun j => (.logarithm j, c))⟩` with expressions from
`T.logarithm_comparisons`, `c` large. On the fringe, `geometry.side_buffer` gives
`Re Z_j ≥ P.scale j u / (constant * L^(sidePower + 1))` with `L = P.referenceLog j u ≥ c`,
`constant ≤ T.commonBound` (`T.geometry_bound`), `sidePower ≤ 4`, and `P.scale j u = exp L`
(`FreePath` scale identity), so `Re Z_j ≥ e^c / (commonBound * c^5) ≥ 1` for `c` large uniformly in the
family. Below the fringe (heights between `lower` and `good - collarWidth`), `Re Z_j = |Z_j| cos (Im L_j)`
with `Re L_j = L + o(1)` (`angular_real`), `|Im L_j|` at most its value at the good height up to
`(1 + error)` factors (`angular_imaginary`, `angular_speed`; good phase `< π/2`, `good_phase`), and
`cos (Im L_j) ≥ epsilon_j / P.rate j u` at the good height (`good_equation`); `|Z_j| ≥ e^{L - 1}` beats the
polynomial `rate ≤ constant L (1 + log L)^polylog` (`real_rate_bounds`); since `epsilon_j` and the
geometry constants are not uniform, use instead `geometry.retained_buffer` together with the fringe bound
and monotonicity of `Re Z_j` in the height on the band (`vertical_real_speed`, `angular_speed`). On the
entering collar of band `j - 1` (good height of band `j - 1`, the lower edge of band `j`,
`entering_boundary`) the phase of `L_j` is smaller than on band `j`'s fringe (`angular_gap`), so the same
bound holds. -/
/-- The band scales are large below the side and on the entering collar at the selected threshold. -/
def ScaleLargeAt {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  (∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re) ∧
      ∀ i sign (j : Fin m) (h : 0 < j.val) z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re

/-- A common threshold on the band logarithms suffices for the scale bounds.
Source: `02-flags.tex:581–774`; `03-separation.tex:84–89,149–172`. -/
theorem logarithmic_scale_large {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H.comparisons, ∃ j, e.1 = .logarithm j) ∧
      ∀ H', (∀ e ∈ H.comparisons, e ∈ H'.comparisons) → ScaleLargeAt T H' := by
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (1 * T.commonBound) 5)
  let L : ℝ := max y₀ 1
  let H₀ : RateThreshold m := ⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j, L)⟩
  refine ⟨H₀, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, eq⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, eq.symm⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨j, rfl⟩
  · intro H hsub
    have hbelow : ∀ i sign (j : Fin m) z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        H.Ready (T.test i).path z.re →
          1 ≤ (((T.test i).geometry.determination sign j).scale j z).re := by
      intro i sign j z hz hready
      have he_in_H₀ : (RateExpression.logarithm j, L) ∈ H₀.comparisons :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      have hL : L ≤ (T.test i).path.referenceLog j z.re := hready _ (hsub _ he_in_H₀)
      have hy0_le : y₀ ≤ (T.test i).path.referenceLog j z.re := (le_max_left _ _).trans hL
      have h1_le : 1 ≤ (T.test i).path.referenceLog j z.re := (le_max_right _ _).trans hL
      set f := (T.test i).path.referenceLog j z.re
      have hpoly : (1 * T.commonBound) * (1 + f) ^ 5 ≤ Real.exp f := hy₀ f hy0_le
      have h1_bound : 1 ≤ Real.exp f / (T.commonBound * (1 + f) ^ 5) :=
        le_exp_div T.commonBound_positive h1_le hpoly
      have hexp_le : Real.exp f / (T.commonBound * (1 + f) ^ 5) ≤
          Real.exp f / ((T.test i).geometry.constant * Real.rpow f ((T.test i).geometry.sidePower + 1)) :=
        exp_div_le_exp_div h1_le (T.test i).geometry.constant_positive T.commonBound_positive
          (T.geometry_bound i) (T.test i).geometry.sidePower_upper
      have hlater : 0 ≤ ((T.test i).geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (j < ·), (((T.test i).geometry.determination sign j).scale l z).re) := by
        apply mul_nonneg (T.test i).geometry.sideWeight_positive.le
        apply Finset.sum_nonneg
        intro l hl
        have hjl : j < l := Finset.mem_filter.mp hl |>.2
        have hbuf := (T.test i).geometry.retained_buffer sign j l z hjl.le hz.1
        have hpos_den : 0 < (1 + (T.test i).path.referenceLog l z.re) ^ (T.test i).geometry.bufferPower := by
          have h1 : 1 < (T.test i).path.referenceLog l z.re :=
            (T.test i).geometry.reference_positive sign j l z.re hz.1.1
          have : 0 < 1 + (T.test i).path.referenceLog l z.re := by linarith
          positivity
        have hscale_nonneg : 0 ≤ (T.test i).path.scale l z.re /
            (1 + (T.test i).path.referenceLog l z.re) ^ (T.test i).geometry.bufferPower :=
          div_nonneg (Real.exp_pos _).le hpos_den.le
        exact hscale_nonneg.trans hbuf
      have hinw := (T.test i).geometry.inward_buffer sign j z hz.1 hz.2
      have hfloor : (T.test i).path.scale j z.re /
          ((T.test i).geometry.constant * Real.rpow ((T.test i).path.referenceLog j z.re) ((T.test i).geometry.sidePower + 1)) ≤
            (((T.test i).geometry.determination sign j).scale j z).re := by
        linarith
      have hscale_eq : (T.test i).path.scale j z.re = Real.exp f := rfl
      rw [hscale_eq] at hfloor
      exact h1_bound.trans (hexp_le.trans hfloor)
    refine ⟨hbelow, ?_⟩
    intro i sign j hj z hzprev hz hready
    exact hbelow i sign j z (entering_collar_subset_belowSide (T.test i).geometry sign j hj hzprev hz) hready

theorem eventually_scale_large {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι) :
    EventuallyInThreshold T fun _ H => ScaleLargeAt T H := by
  obtain ⟨H, shapes, _, large⟩ := logarithmic_scale_large T
  exact ⟨0, H, shapes, fun _ H' _ contains => large H' contains⟩

end Hilbert16.OneRateLayers
