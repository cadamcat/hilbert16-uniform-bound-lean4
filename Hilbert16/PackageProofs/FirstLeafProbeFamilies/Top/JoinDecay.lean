import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AdjacentRates
/-!
# Uniform decay of fixed losses at selected joins

The real speed bound gives a common polynomial denominator for the join
cost. Its exponential numerator absorbs every fixed exponential loss in
the reference logarithm, uniformly on the original controlled family.
Source: 03-separation.tex:187–204,291–294,1300–1326,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The common real speed bounds give an explicit common lower envelope
for the actual join cost, throughout all original band domains. -/
theorem probe_join_cost_lower (A : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (p : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
    Real.exp ((A.test i).path.referenceLog p z.re) /
      (A.commonBound * (1 + (A.test i).path.referenceLog p z.re) ^ (A.polylogBound + 1)) ≤
      (A.test i).path.joinCost p z.re := by
  let f := (A.test i).path.referenceLog p z.re
  have hf : 1 < f := (A.test i).geometry.reference_positive sign p p z.re hz.1
  have hlog : 0 ≤ Real.log f := Real.log_nonneg hf.le
  have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : (1 + Real.log f) ^ (A.test i).geometry.polylogPower ≤
      (1 + f) ^ A.polylogBound :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (A.polylog_bound i))
  have hrate := ((A.test i).geometry.real_rate_bounds sign p p z.re hz.1).2
  have hconstant : (A.test i).geometry.constant * f ≤ A.commonBound * (1 + f) := by
    calc
      _ ≤ A.commonBound * f := mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) A.commonBound_positive.le
  have hupper : (A.test i).path.rate p z.re ≤ A.commonBound * (1 + f) ^ (A.polylogBound + 1) := by
    calc
      _ ≤ (A.test i).geometry.constant * f *
          (1 + Real.log f) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ (A.commonBound * (1 + f)) * (1 + f) ^ A.polylogBound :=
        mul_le_mul hconstant hpow (pow_nonneg (by linarith) _)
          (mul_nonneg A.commonBound_positive.le (by linarith))
      _ = _ := by rw [pow_succ]; ring
  exact div_le_div_of_nonneg_left (Real.exp_pos f).le
    ((A.test i).geometry.rates_positive sign p z.re hz.1) hupper

private theorem shifted_exp_div_power_tendsto (N : ℕ) :
    Tendsto (fun x : ℝ => Real.exp x / (1 + x) ^ N) atTop atTop := by
  have hplus : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have h := ((Real.tendsto_exp_div_pow_atTop N).comp hplus).const_mul_atTop
    (Real.exp_pos (-1))
  convert h using 1
  funext x
  change Real.exp x / (1 + x) ^ N = Real.exp (-1) * (Real.exp (x + 1) / (x + 1) ^ N)
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

private theorem weighted_join_scalar_decay (C c D : ℝ) (N : ℕ)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 ≤ D) :
    Tendsto (fun x : ℝ => c * (Real.exp x / (C * (1 + x) ^ N)) - D * x) atTop atTop := by
  have hquot := (shifted_exp_div_power_tendsto (N + 1)).const_mul_atTop
    (div_pos hc hC)
  have hlarge := hquot.eventually_ge_atTop (D + 1)
  apply tendsto_atTop_mono' atTop ?_
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hlarge] with x hx0 hx
  have hmul := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ 1 + x)
  have hcancel : (c / C * (Real.exp x / (1 + x) ^ (N + 1))) * (1 + x) =
      c * (Real.exp x / (C * (1 + x) ^ N)) := by
    rw [pow_succ]
    field_simp [ne_of_gt hC, ne_of_gt (show 0 < 1 + x by linarith)]
    <;> ring
  rw [hcancel] at hmul
  nlinarith

/-- The actual join cost absorbs every fixed exponential reference loss
at one numerical threshold common to all members and bands. -/
theorem probe_join_weighted_exponential_decay (A : ControlledPacketTests F b R ι)
    (c : ℝ) (hc : 0 < c) (D : ℝ) (hD : 0 ≤ D)
    (K : ℝ) (hK : 0 ≤ K) (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re →
        K * Real.exp (D * (A.test i).path.referenceLog p z.re -
          c * (A.test i).path.joinCost p z.re) ≤ η := by
  have hdiv := weighted_join_scalar_decay A.commonBound c D (A.polylogBound + 1)
    A.commonBound_positive hc hD
  have hdecay := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv).const_mul K
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((tendsto_order.mp hdecay).2 η (by simpa using hη))
  let H : RateThreshold m := ⟨List.ofFn
    (fun p : Fin m => (RateExpression.logarithm p, L))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
    exact ⟨t, ht, by rw [← hp, heq]⟩
  · intro i sign p z hz hready
    have hlog : L ≤ (A.test i).path.referenceLog p z.re :=
      hready _ (List.mem_ofFn.mpr ⟨p, rfl⟩)
    have hlower := probe_join_cost_lower A i sign p z hz
    have hsmall := hL _ hlog
    have hexp := Real.exp_le_exp.mpr
      (show D * (A.test i).path.referenceLog p z.re - c * (A.test i).path.joinCost p z.re ≤
        -(c * (Real.exp ((A.test i).path.referenceLog p z.re) /
          (A.commonBound * (1 + (A.test i).path.referenceLog p z.re) ^ (A.polylogBound + 1))) -
          D * (A.test i).path.referenceLog p z.re) by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp hK).trans hsmall.le

/-- The same precision retains an absolute `exp(-Re z)` factor. This
uses the smallest logarithm's exact clock, without individual return times. -/
theorem probe_join_reference_decay (A : ControlledPacketTests F b R ι)
    (c : ℝ) (hc : 0 < c) (D : ℝ) (hD : 0 ≤ D)
    (K : ℝ) (hK : 0 ≤ K) (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re →
        K * Real.exp (D * (A.test i).path.referenceLog p z.re -
          c * (A.test i).path.joinCost p z.re) ≤ η * Real.exp (-z.re) := by
  obtain ⟨H₀, hH₀, hgeometry⟩ := probe_geometry_threshold A
  obtain ⟨H₁, hH₁, hdecay⟩ := probe_join_weighted_exponential_decay A
    c hc (D + 1) (by linarith) K hK η hη
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hH₁ e he
  · intro i sign p z hz hready
    have horder := (hgeometry i sign p z hz
      (fun e he => hready e (List.mem_append_left _ he))).1
    have hsmall := hdecay i sign p z hz
      (fun e he => hready e (List.mem_append_right _ he))
    have hstart : (A.test i).path.start < z.re :=
      (A.test i).geometry.path_start.trans_lt (by
        simpa only [(A.test i).geometry.common_start] using hz.1)
    have hps : p ≤ (A.test i).path.smallestNode := by
      have := (A.test i).path.smallest_last
      change p.val ≤ (A.test i).path.smallestNode.val
      have := p.isLt
      omega
    have hu : z.re ≤ (A.test i).path.referenceLog p z.re := by
      have h := horder hps
      change (A.test i).path.referenceLog (A.test i).path.smallestNode z.re ≤
        (A.test i).path.referenceLog p z.re at h
      rw [(A.test i).path.smallest_log z.re hstart] at h
      linarith [Real.add_one_le_exp z.re]
    have hbound : K * Real.exp (D * (A.test i).path.referenceLog p z.re -
        c * (A.test i).path.joinCost p z.re + z.re) ≤ η := by
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK).trans hsmall
    have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-z.re)).le
    have heq : K * Real.exp (D * (A.test i).path.referenceLog p z.re -
        c * (A.test i).path.joinCost p z.re + z.re) * Real.exp (-z.re) =
        K * Real.exp (D * (A.test i).path.referenceLog p z.re -
          c * (A.test i).path.joinCost p z.re) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring
    rwa [heq] at hmul

/-- An absolute time bound can be imposed with existing logarithm
comparisons, using the smallest logarithm's exact exponential clock. -/
theorem probe_absolute_time_threshold (A : ControlledPacketTests F b R ι) (U : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain →
        H.Ready (A.test i).path z.re → U ≤ z.re := by
  let H : RateThreshold m := ⟨List.ofFn
    (fun p : Fin m => (RateExpression.logarithm p, Real.exp U))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
    exact ⟨t, ht, by rw [← hp, heq]⟩
  · intro i sign p z hz hready
    have hstart : (A.test i).path.start < z.re :=
      (A.test i).geometry.path_start.trans_lt (by
        simpa only [(A.test i).geometry.common_start] using hz.1)
    have hsmall : Real.exp U ≤
        (A.test i).path.referenceLog (A.test i).path.smallestNode z.re :=
      hready _ (List.mem_ofFn.mpr ⟨(A.test i).path.smallestNode, rfl⟩)
    rw [(A.test i).path.smallest_log z.re hstart] at hsmall
    exact Real.exp_le_exp.mp hsmall

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
