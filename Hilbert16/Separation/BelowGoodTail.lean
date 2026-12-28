import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodRatio
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.JoinEnvelope
/-!
Uniform exponential absorption of gap-speed losses and a common numerical
threshold for later real-part tails below good, as used in §3,
lines 379–411 and 765–794.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- An exponential gap absorbs the fixed polylogarithmic gap-speed bound
with any prescribed positive common tolerance. -/
theorem exists_exp_gap_polynomial_small (D K : ℝ) (N : ℕ) {δ : ℝ}
    (hD : 0 < D) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ g r : ℝ, T ≤ g →
      r ≤ D * g * (1 + Real.log g) ^ N →
      Real.exp (-g + 2) * (1 + K * r) ≤ δ := by
  let M := Real.exp 2 * (1 + K * D)
  have hM : 0 < M := mul_pos (Real.exp_pos _) (by nlinarith)
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 by norm_num)).const_mul_left M).bound hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro g r hg hrate
  have hg1 : 1 ≤ g := (le_max_left _ _).trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog0 := Real.log_nonneg hg1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hg1)
  have hpow : (1 + Real.log g) ^ N ≤ g ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hrate' : r ≤ D * g ^ (N + 1) := by
    calc
      _ ≤ D * g * (1 + Real.log g) ^ N := hrate
      _ ≤ D * g * g ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hg0)
      _ = _ := by rw [pow_succ]; ring
  have hpower : 1 ≤ g ^ (N + 1) := one_le_pow₀ hg1
  have hinside : 1 + K * r ≤ (1 + K * D) * g ^ (N + 1) := by
    have hpay := mul_le_mul_of_nonneg_left hrate' hK
    nlinarith
  have hnum : Real.exp 2 * (1 + K * r) ≤ M * g ^ (N + 1) := by
    simpa only [M, mul_assoc] using
      mul_le_mul_of_nonneg_left hinside (Real.exp_pos 2).le
  have hb := hT g ((le_max_right _ _).trans hg)
  rw [Real.norm_of_nonneg (mul_nonneg hM.le (pow_nonneg hg0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  calc
    Real.exp (-g + 2) * (1 + K * r) = (Real.exp 2 * (1 + K * r)) / Real.exp g := by
      rw [show -g + 2 = 2 - g by ring, Real.exp_sub]
      ring
    _ ≤ (M * g ^ (N + 1)) / Real.exp g := div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ ≤ δ := (div_le_iff₀ (Real.exp_pos _)).mpr hb

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Fixed positive contour parameters have a positive common lower bound,
independent of every member of the controlled family. -/
theorem exists_common_epsilon_lower (Q : CoupledQuantitativeControl G) :
    ∃ e : ℝ, 0 < e ∧ ∀ i j, e ≤ (A.test i).geometry.epsilon j := by
  classical
  let S := ∑ j, (Q.epsilon j)⁻¹
  have hterm (j : Fin m) : (Q.epsilon j)⁻¹ ≤ S :=
    Finset.single_le_sum (fun l _ => (inv_pos.mpr (Q.epsilon_positive l)).le) (Finset.mem_univ j)
  have hS : 0 < S := (inv_pos.mpr (Q.epsilon_positive p)).trans_le (hterm p)
  refine ⟨S⁻¹, inv_pos.mpr hS, ?_⟩
  intro i j
  rw [Q.epsilon_fixed]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Q.epsilon_positive j)) (hterm j)

/-- Every prescribed later real-part tail tolerance holds below good on
one permitted common threshold, retaining the error and height controls. -/
theorem exists_belowGood_tail_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        j ≤ child → child < l → 0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K Q.polylogPower A.commonBound_positive hK hδ
  obtain ⟨base, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height Q.far
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, (fun i u h => hbase i u (raiseComparisonThreshold_ready_base h)),
    (fun i u h hstart => hcontrol i u (raiseComparisonThreshold_ready_base h) hstart), ?_⟩
  intro i sign j child l z hz hready hjchild hchildl hheight hgood
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  obtain ⟨t, ht, hexpr⟩ := A.gap_comparisons child l hchildl
  have hgap := raiseComparisonThreshold_level hready ht
  rw [hexpr] at hgap
  change T ≤ P.referenceLog child z.re + -1 * P.referenceLog l z.re at hgap
  have hg : T ≤ g := by dsimp only [g]; linarith
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  obtain ⟨herror, _⟩ := hcontrol i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_exp_gap_polynomial_small
#print axioms Hilbert16.Separation.exists_common_epsilon_lower
#print axioms Hilbert16.Separation.exists_belowGood_tail_threshold
