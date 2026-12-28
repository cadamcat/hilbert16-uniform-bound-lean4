import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
A fixed backstep multiplies every reference logarithm by a fixed factor,
uniformly over a controlled family. Source: 02-flags.tex (path lemma);
03-separation.tex:476–478.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.TerminalIsolation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
  {ι : Type}

/- Proof sketch. Fix `i` and write `f := (A.test i).path.referenceLog q`,
`c := (A.test i).geometry.constant ≤ A.commonBound` (`geometry_bound`). For
`commonStart < w`, `1 < f w` (`reference_positive`) and `f w / c ≤ deriv f w`
(`real_rate_bounds`, `FreePath.rate`), so `deriv (log ∘ f) ≥ 1 / A.commonBound`.
By the mean value theorem `log f u - log f v ≥ (u - v) / A.commonBound`; take
`s := A.commonBound * Real.log B`. -/
/-- A fixed backstep multiplies a reference logarithm by a given factor. -/
theorem exists_reference_backstep (A : ControlledPacketTests F b R ι) (q : Fin m)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ i (v u : ℝ), (A.test i).geometry.commonStart < v → v + s ≤ u →
      B * (A.test i).path.referenceLog q v ≤ (A.test i).path.referenceLog q u := by
  have hB_pos : 0 < B := by linarith
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  have hA_pos : 0 < A.commonBound := A.commonBound_positive
  refine ⟨A.commonBound * Real.log B, mul_nonneg (le_of_lt hA_pos) hlogB_nonneg, ?_⟩
  intro i v u hv hvu
  set f := (A.test i).path.referenceLog q
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := (A.test i).path.referenceLog_smooth q
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have h_ref_pos : ∀ w, (A.test i).geometry.commonStart < w → 1 < f w := by
    intro w hw
    have hroom : ((A.test i).geometry.room true q).start < w := by
      rw [(A.test i).geometry.common_start true q]
      exact hw
    exact (A.test i).geometry.reference_positive true q q w hroom
  have hvu_le : v ≤ u := by
    have hs : 0 ≤ A.commonBound * Real.log B := mul_nonneg (le_of_lt hA_pos) hlogB_nonneg
    linarith
  rcases eq_or_lt_of_le hvu_le with rfl | hvu_lt
  · have hs_nonpos : A.commonBound * Real.log B ≤ 0 := by linarith
    have hs_nonneg : 0 ≤ A.commonBound * Real.log B := mul_nonneg (le_of_lt hA_pos) hlogB_nonneg
    have hs_eq : A.commonBound * Real.log B = 0 := le_antisymm hs_nonpos hs_nonneg
    have hlogB_eq : Real.log B = 0 := by
      cases mul_eq_zero.mp hs_eq with
      | inl h => exact False.elim ((ne_of_gt hA_pos) h)
      | inr h => exact h
    have hB_eq : B = 1 := Real.eq_one_of_pos_of_log_eq_zero hB_pos hlogB_eq
    rw [hB_eq, one_mul]
  · set g := fun x => Real.log (f x)
    have hg_diffAt : ∀ x ∈ Icc v u, DifferentiableAt ℝ g x := by
      intro x hx
      have hx_gt : (A.test i).geometry.commonStart < x := lt_of_lt_of_le hv hx.1
      have h1 : 1 < f x := h_ref_pos x hx_gt
      have hpos : 0 < f x := by linarith
      exact DifferentiableAt.log (hf_diff x) (ne_of_gt hpos)
    have hg_cont : ContinuousOn g (Icc v u) := fun x hx =>
      (hg_diffAt x hx).continuousAt.continuousWithinAt
    have hg_diffOn : DifferentiableOn ℝ g (Ioo v u) := fun x hx =>
      (hg_diffAt x (Ioo_subset_Icc_self hx)).differentiableWithinAt
    obtain ⟨w, hw_ioo, hw_deriv⟩ := exists_deriv_eq_slope g hvu_lt hg_cont hg_diffOn
    have hw_gt : (A.test i).geometry.commonStart < w := lt_trans hv hw_ioo.1
    have h1_w : 1 < f w := h_ref_pos w hw_gt
    have hpos_w : 0 < f w := by linarith
    have hg_deriv_w : deriv g w = deriv f w / f w :=
      deriv.log (hf_diff w) (ne_of_gt hpos_w)
    have hc_pos : 0 < (A.test i).geometry.constant := (A.test i).geometry.constant_positive
    have hc_le_A : (A.test i).geometry.constant ≤ A.commonBound := A.geometry_bound i
    have hroom_w : ((A.test i).geometry.room true q).start < w := by
      rw [(A.test i).geometry.common_start true q]
      exact hw_gt
    have hrate_bound : f w / (A.test i).geometry.constant ≤ deriv f w := by
      have h := ((A.test i).geometry.real_rate_bounds true q q w hroom_w).1
      exact h
    have h_inv_le : 1 / (A.test i).geometry.constant ≤ deriv f w / f w := by
      rw [le_div_iff₀ hpos_w, one_div_mul_eq_div]
      exact hrate_bound
    have hA_inv_le : 1 / A.commonBound ≤ 1 / (A.test i).geometry.constant :=
      one_div_le_one_div_of_le hc_pos hc_le_A
    have hA_deriv_le : 1 / A.commonBound ≤ deriv g w := by
      rw [hg_deriv_w]
      exact le_trans hA_inv_le h_inv_le
    have h_sub_pos : 0 < u - v := sub_pos.mpr hvu_lt
    have h_slope_le : 1 / A.commonBound ≤ (g u - g v) / (u - v) := by
      rw [← hw_deriv]
      exact hA_deriv_le
    have h_mul_le : (1 / A.commonBound) * (u - v) ≤ g u - g v := by
      rwa [le_div_iff₀ h_sub_pos] at h_slope_le
    have h_div_le : (u - v) / A.commonBound ≤ g u - g v := by
      rwa [one_div_mul_eq_div] at h_mul_le
    have hlogB_le : Real.log B ≤ (u - v) / A.commonBound := by
      rw [le_div_iff₀ hA_pos]
      linarith
    have hlog_sub_le : Real.log B ≤ g u - g v := le_trans hlogB_le h_div_le
    have h_add_le : Real.log B + Real.log (f v) ≤ Real.log (f u) := by
      dsimp [g] at hlog_sub_le
      linarith
    have hpos_fv : 0 < f v := by linarith [h_ref_pos v hv]
    have hpos_fu : 0 < f u := by
      have hu_gt : (A.test i).geometry.commonStart < u := lt_of_lt_of_le hv (le_of_lt hvu_lt)
      linarith [h_ref_pos u hu_gt]
    have hlog_mul : Real.log B + Real.log (f v) = Real.log (B * f v) :=
      (Real.log_mul (ne_of_gt hB_pos) (ne_of_gt hpos_fv)).symm
    have hlog_le : Real.log (B * f v) ≤ Real.log (f u) := by
      rwa [hlog_mul] at h_add_le
    have hpos_Bfv : 0 < B * f v := mul_pos hB_pos hpos_fv
    rwa [Real.log_le_log_iff hpos_Bfv hpos_fu] at hlog_le

end Hilbert16.PackageProofs.TerminalIsolation
