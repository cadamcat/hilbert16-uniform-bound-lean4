import Mathlib.Analysis.SpecialFunctions.Exp
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Uniform decay from a common buffered current scale

The original finite logarithm comparisons and common angular buffer absorb
fixed reference-logarithm losses on all full forward band domains.
Source: 03-separation.tex:1316–1326,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint Set Filter
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

private theorem shifted_exp_div_pow_tendsto (N : ℕ) :
    Tendsto (fun x : ℝ => Real.exp x / (1 + x) ^ N) atTop atTop := by
  have hplus : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hshift := (Real.tendsto_exp_div_pow_atTop N).comp hplus
  have h := hshift.const_mul_atTop (Real.exp_pos (-1))
  convert h using 1
  funext x
  change Real.exp x / (1 + x) ^ N = Real.exp (-1) * (Real.exp (x + 1) / (x + 1) ^ N)
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

private theorem common_buffer_lower (i : ι) (sign : Bool) (p : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
    Real.exp ((A.test i).path.referenceLog p z.re) /
      (1 + (A.test i).path.referenceLog p z.re) ^ A.bufferBound ≤
        (((A.test i).geometry.determination sign p).scale p z).re := by
  have href := (A.test i).geometry.reference_positive sign p p z.re hz.1
  have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + (A.test i).path.referenceLog p z.re)
    (A.buffer_bound i)
  have hpos : 0 < (1 + (A.test i).path.referenceLog p z.re) ^
      (A.test i).geometry.bufferPower := pow_pos (by linarith) _
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hpos hpow).trans
    ((A.test i).geometry.retained_buffer sign p p z le_rfl hz)

/-- Each positive exponential in the actual current real scale decays
uniformly throughout the original band domains. Only the existing finite
logarithm comparisons and common buffer bound determine its threshold. -/
theorem leaf_current_scale_exponential_decay (A : ControlledPacketTests F b R ι)
    (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 ≤ K) (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re →
        K * Real.exp (-c * (((A.test i).geometry.determination sign p).scale p z).re) ≤ η := by
  classical
  have hdiv := (shifted_exp_div_pow_tendsto A.bufferBound).const_mul_atTop hc
  have hdecay := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul K
  have hsmall : ∀ᶠ x : ℝ in atTop,
      K * Real.exp (-(c * (Real.exp x / (1 + x) ^ A.bufferBound))) < η :=
    (tendsto_order.mp hdecay).2 η (by simpa using hη)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hsmall
  let H : RateThreshold m := ⟨List.ofFn (fun p : Fin m => (RateExpression.logarithm p, L))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp⟩ := List.mem_ofFn.mp he
    rcases A.logarithm_comparisons p with ⟨t, ht, heq⟩
    exact ⟨t, ht, by rw [← hp, heq]⟩
  · intro i sign p z hz hready
    have hlog : L ≤ (A.test i).path.referenceLog p z.re :=
      hready (.logarithm p, L) (List.mem_ofFn.mpr ⟨p, rfl⟩)
    have hlower := common_buffer_lower i sign p z hz
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hlower (neg_nonpos.mpr hc.le))
    exact (mul_le_mul_of_nonneg_left hexp hK).trans
      (by simpa only [neg_mul] using (hL _ hlog).le)

/-- A fixed exponential loss in the reference logarithm is absorbed by
half of every positive current-scale precision on one common threshold.
Source: 03-separation.tex:1316–1326. -/
theorem leaf_current_scale_weighted_exponential_decay
    (A : ControlledPacketTests F b R ι) (c : ℝ) (hc : 0 < c)
    (D : ℝ) (hD : 0 ≤ D) (K : ℝ) (hK : 0 ≤ K) (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re →
        K * Real.exp (D * (A.test i).path.referenceLog p z.re -
          c * (((A.test i).geometry.determination sign p).scale p z).re) ≤ η := by
  classical
  have hc2 : 0 < c / 2 := by positivity
  obtain ⟨H₀, hH₀, hdecay⟩ := leaf_current_scale_exponential_decay A
    (c / 2) hc2 K hK η hη
  have hquot := (shifted_exp_div_pow_tendsto (A.bufferBound + 1)).const_mul_atTop hc2
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hquot.eventually_ge_atTop D)
  let H : RateThreshold m := ⟨H₀.comparisons ++ List.ofFn
    (fun p : Fin m => (RateExpression.logarithm p, max L 0))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · obtain ⟨p, hp⟩ := List.mem_ofFn.mp he
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, by rw [← hp, heq]⟩
  · intro i sign p z hz hready
    let f := (A.test i).path.referenceLog p z.re
    have hf : max L 0 ≤ f := hready _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨p, rfl⟩))
    have hf0 : 0 ≤ f := (le_max_right _ _).trans hf
    have hq := hL f ((le_max_left _ _).trans hf)
    have hmul := mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ 1 + f)
    have hcancel : (c / 2 * (Real.exp f / (1 + f) ^ (A.bufferBound + 1))) * (1 + f) =
        c / 2 * (Real.exp f / (1 + f) ^ A.bufferBound) := by
      rw [pow_succ]
      field_simp
    rw [hcancel] at hmul
    have hdf : D * f ≤ c / 2 * (Real.exp f / (1 + f) ^ A.bufferBound) := by
      nlinarith
    have hlower := common_buffer_lower i sign p z hz
    have habsorb := hdf.trans (mul_le_mul_of_nonneg_left hlower hc2.le)
    have hexponent : D * f - c * (((A.test i).geometry.determination sign p).scale p z).re ≤
        -(c / 2) * (((A.test i).geometry.determination sign p).scale p z).re := by
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hK).trans
      (hdecay i sign p z hz (fun e he => hready e (List.mem_append_left _ he)))


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
