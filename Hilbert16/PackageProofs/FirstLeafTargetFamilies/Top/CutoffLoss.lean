import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AdjacentRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
/-!
# One vanishing relative loss for all original collars

The common join-cost lower envelope absorbs the square of the reference
logarithm. The smallest logarithm's exponential clock then supplies one
vanishing loss in real time, before any family member or band is chosen.
Source: 03-separation.tex:187–204,270–294,1335–1365.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem exp_over_shifted_power (N : ℕ) :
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

private theorem square_loss_threshold (C D : ℝ) (N : ℕ) (hC : 0 < C) (hD : 0 ≤ D) :
    ∃ L : ℝ, ∀ x : ℝ, L ≤ x → 1 ≤ x →
      D * x * x ≤ Real.exp x / (C * (1 + x) ^ N) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((exp_over_shifted_power (N + 2)).eventually_ge_atTop (D * C))
  refine ⟨L, ?_⟩
  intro x hx hpos
  have hp : 0 < 1 + x := by linarith
  have hlarge := (le_div_iff₀ (pow_pos hp _)).mp (hL x hx)
  have hsq : x * x ≤ (1 + x) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hD hC.le)
  have hfinal : (D * x * x) * (C * (1 + x) ^ N) ≤ Real.exp x := by
    calc
      _ = ((D * C) * (x * x)) * (1 + x) ^ N := by ring
      _ ≤ ((D * C) * (1 + x) ^ 2) * (1 + x) ^ N :=
        mul_le_mul_of_nonneg_right hmul (pow_nonneg hp.le _)
      _ = D * C * (1 + x) ^ (N + 2) := by rw [pow_add]; ring
      _ ≤ _ := hlarge
  exact (le_div_iff₀ (mul_pos hC (pow_pos hp _))).mpr hfinal

/-- A single finite comparison threshold makes every fixed reference loss
at most `exp(-Re z)` times the actual join cost, on every original domain. -/
theorem leaf_join_cutoff_loss_modulus {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (D : ℝ) (hD : 0 ≤ D) :
    ∃ (loss : VanishingModulus) (H : RateThreshold m),
      loss.value = (fun u => Real.exp (-u)) ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re →
        D * (A.test i).path.referenceLog j z.re ≤
          loss.value z.re * (A.test i).path.joinCost j z.re := by
  obtain ⟨L, hL⟩ := square_loss_threshold A.commonBound D (A.polylogBound + 1)
    A.commonBound_positive hD
  obtain ⟨HG, hHG, hgeometry⟩ := leaf_geometry_threshold A
  let HL : RateThreshold m := ⟨List.ofFn (fun j : Fin m => (RateExpression.logarithm j, L))⟩
  let H : RateThreshold m := ⟨HG.comparisons ++ HL.comparisons⟩
  let loss : VanishingModulus := {
    value := fun u => Real.exp (-u)
    nonnegative := fun u => (Real.exp_pos _).le
    tends_zero := Real.tendsto_exp_neg_atTop_nhds_zero }
  refine ⟨loss, H, rfl, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHG e he
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp he
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons j
      exact ⟨t, ht, by rw [← hj, heq]⟩
  · intro i sign j z hz hu
    let f := (A.test i).path.referenceLog j z.re
    have hf : 1 ≤ f := ((A.test i).geometry.reference_positive sign j j z.re hz.1).le
    have hthreshold : L ≤ f := hu _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    have horder := (hgeometry i sign j z hz
      (fun e he => hu e (List.mem_append_left _ he))).1
    have hstart : (A.test i).path.start < z.re :=
      (A.test i).geometry.path_start.trans_lt (by
        simpa only [(A.test i).geometry.common_start] using hz.1)
    have hlast : j ≤ (A.test i).path.smallestNode := by
      have := (A.test i).path.smallest_last
      change j.val ≤ (A.test i).path.smallestNode.val
      have := j.isLt
      omega
    have hclock : Real.exp z.re ≤ f := by
      have h := horder hlast
      change (A.test i).path.referenceLog (A.test i).path.smallestNode z.re ≤ f at h
      rwa [(A.test i).path.smallest_log z.re hstart] at h
    have hpaid : D * f * Real.exp z.re ≤ (A.test i).path.joinCost j z.re :=
      (mul_le_mul_of_nonneg_left hclock (mul_nonneg hD (by linarith))).trans
        ((hL f hthreshold hf).trans (leaf_join_cost_lower A i sign j z hz))
    have h := mul_le_mul_of_nonneg_left hpaid (Real.exp_pos (-z.re)).le
    have heq : Real.exp (-z.re) * (D * f * Real.exp z.re) = D * f := by
      calc
        _ = (D * f) * (Real.exp (-z.re) * Real.exp z.re) := by ring
        _ = D * f := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [heq] at h
    exact h

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
