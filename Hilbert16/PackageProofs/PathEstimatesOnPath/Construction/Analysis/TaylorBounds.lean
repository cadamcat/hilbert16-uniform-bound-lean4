import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
/-!
# Pointwise bounds for iterated derivatives

Leibniz-type bounds for iterated derivatives of `exp ∘ H` and `H⁻¹` at one
point, in terms of the derivatives of `H` at that point; the transfer of
derivatives of holomorphic functions to horizontal and vertical real lines;
a second-order Taylor bound along a real segment; and connectedness of the
vertical regions `{s < Re z, |Im z| < w (Re z)}`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Set Filter
open Hilbert16.Blueprint
open scoped Topology

section Taylor

/-- Second-order Taylor bounds along the real segment between `0` and `a`
for a function smooth on an open set containing it. -/
theorem taylor_two_bounds {g : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) {a : ℝ}
    (hseg : Set.uIcc 0 a ⊆ U) (hg : ContDiffOn ℝ 2 g U) {K : ℝ}
    (hK : ∀ t ∈ Set.uIcc 0 a, ‖iteratedDeriv 2 g t‖ ≤ K) :
    ‖g a - g 0 - (a : ℂ) * deriv g 0‖ ≤ K * a ^ 2 ∧ ‖deriv g a - deriv g 0‖ ≤ K * |a| := by
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le (by norm_num)
  have hgd : DifferentiableOn ℝ g U := hg1.differentiableOn_one
  have hgderiv1 : ContDiffOn ℝ 1 (deriv g) U :=
    hg.deriv_of_isOpen hU (by norm_num)
  have hgderivDiff : DifferentiableOn ℝ (deriv g) U := hgderiv1.differentiableOn_one
  have hHasDeriv2 (x : ℝ) (hxU : x ∈ U) (T : Set ℝ) :
      HasDerivWithinAt (deriv g) (iteratedDeriv 2 g x) T x := by
    have hx : DifferentiableAt ℝ (deriv g) x :=
      (hgderivDiff x hxU).differentiableAt (hU.mem_nhds hxU)
    simpa [iteratedDeriv_succ] using hx.hasDerivAt.hasDerivWithinAt
  have hMVT {f f' : ℝ → ℂ} {lo hi C : ℝ} (hle : lo ≤ hi)
      (hderiv : ∀ x ∈ Set.Icc lo hi, HasDerivWithinAt f (f' x) (Set.Icc lo hi) x)
      (hbound : ∀ x ∈ Set.Ico lo hi, ‖f' x‖ ≤ C) :
      ‖f hi - f lo‖ ≤ C * (hi - lo) := by
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound hi
      (right_mem_Icc.2 hle)
  have hFirstOrder {b : ℝ} (hbU : Set.uIcc 0 b ⊆ U)
      (hbK : ∀ x ∈ Set.uIcc 0 b, ‖iteratedDeriv 2 g x‖ ≤ K) :
      ‖deriv g b - deriv g 0‖ ≤ K * |b| := by
    by_cases hb : 0 ≤ b
    · have hIccU : Set.Icc 0 b ⊆ U := by
        simpa only [Set.uIcc_of_le hb] using hbU
      have hIccK : ∀ x ∈ Set.Icc 0 b, ‖iteratedDeriv 2 g x‖ ≤ K := by
        intro x hx
        exact hbK x ((Set.uIcc_of_le hb).symm ▸ hx)
      have hres := hMVT (f := deriv g) (f' := iteratedDeriv 2 g) (lo := 0)
        (hi := b) (C := K) hb
        (fun x hx => hHasDeriv2 x (hIccU hx) (Set.Icc 0 b))
        (fun x hx => hIccK x (Ico_subset_Icc_self hx))
      simpa [abs_of_nonneg hb] using hres
    · have hb0 : b ≤ 0 := le_of_not_ge hb
      have hIccU : Set.Icc b 0 ⊆ U := by
        simpa only [Set.uIcc_of_ge hb0] using hbU
      have hIccK : ∀ x ∈ Set.Icc b 0, ‖iteratedDeriv 2 g x‖ ≤ K := by
        intro x hx
        exact hbK x ((Set.uIcc_of_ge hb0).symm ▸ hx)
      have hres := hMVT (f := deriv g) (f' := iteratedDeriv 2 g) (lo := b)
        (hi := 0) (C := K) hb0
        (fun x hx => hHasDeriv2 x (hIccU hx) (Set.Icc b 0))
        (fun x hx => hIccK x (Ico_subset_Icc_self hx))
      simpa [norm_sub_rev, abs_of_nonpos hb0] using hres
  have hK0 : 0 ≤ K := le_trans (norm_nonneg (iteratedDeriv 2 g 0)) (hK 0 (by simp))
  have hfirstDiff : ∀ t ∈ Set.uIcc 0 a, ‖deriv g t - deriv g 0‖ ≤ K * |t| := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 a := by
      by_cases ha : 0 ≤ a
      · rw [Set.uIcc_of_le ha] at ht
        have ht0 := ht.1
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le ha]
        exact Icc_subset_Icc (by simp) ht.2
      · have ha0 : a ≤ 0 := le_of_not_ge ha
        rw [Set.uIcc_of_ge ha0] at ht
        have ht0 := ht.2
        rw [Set.uIcc_of_ge ht0, Set.uIcc_of_ge ha0]
        exact Icc_subset_Icc ht.1 (by simp)
    have hboundT : ∀ x ∈ Set.uIcc 0 t, ‖iteratedDeriv 2 g x‖ ≤ K :=
      fun x hx => hK x (hsub hx)
    have hdiff := hFirstOrder (Set.Subset.trans hsub hseg) hboundT
    exact hdiff
  have hfirstDiffA : ∀ t ∈ Set.uIcc 0 a, ‖deriv g t - deriv g 0‖ ≤ K * |a| := by
    intro t ht
    have hdiff := hfirstDiff t ht
    have htAbs : |t| ≤ |a| := by
      by_cases ha : 0 ≤ a
      · rw [Set.uIcc_of_le ha] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg ha]
        exact ht.2
      · have ha0 : a ≤ 0 := le_of_not_ge ha
        rw [Set.uIcc_of_ge ha0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos ha0]
        exact neg_le_neg ht.1
    exact le_trans hdiff (mul_le_mul_of_nonneg_left htAbs hK0)
  let q : ℝ → ℂ := fun t => g t - g 0 - (t : ℂ) * deriv g 0
  have hqAt {t : ℝ} (htU : t ∈ U) :
      HasDerivAt q (deriv g t - deriv g 0) t := by
    have hgt : HasDerivAt g (deriv g t) t :=
      (hgd t htU).differentiableAt (hU.mem_nhds htU) |>.hasDerivAt
    have hlinear : HasDerivAt (fun y : ℝ => (y : ℂ) * deriv g 0) (deriv g 0) t := by
      simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id t)).mul_const (deriv g 0)
    convert (hgt.sub (hasDerivAt_const t (g 0))).sub hlinear using 1
    · simp
  have hTaylor : ‖q a‖ ≤ K * a ^ 2 := by
    by_cases ha : 0 ≤ a
    · have hIccU : Set.Icc 0 a ⊆ U := by
        simpa only [Set.uIcc_of_le ha] using hseg
      have hres := hMVT (f := q) (f' := fun t => deriv g t - deriv g 0)
        (lo := 0) (hi := a) (C := K * |a|) ha
        (fun x hx => (hqAt (hIccU hx)).hasDerivWithinAt)
        (fun x hx => hfirstDiffA x ((Set.uIcc_of_le ha).symm ▸ Ico_subset_Icc_self hx))
      simpa [q, abs_of_nonneg ha, pow_two, mul_assoc] using hres
    · have ha0 : a ≤ 0 := le_of_not_ge ha
      have hIccU : Set.Icc a 0 ⊆ U := by
        simpa only [Set.uIcc_of_ge ha0] using hseg
      have hres := hMVT (f := q) (f' := fun t => deriv g t - deriv g 0)
        (lo := a) (hi := 0) (C := K * |a|) ha0
        (fun x hx => (hqAt (hIccU hx)).hasDerivWithinAt)
        (fun x hx => hfirstDiffA x ((Set.uIcc_of_ge ha0).symm ▸ Ico_subset_Icc_self hx))
      simpa [q, abs_of_nonpos ha0, norm_sub_rev, pow_two, mul_assoc] using hres
  refine ⟨?_, hFirstOrder hseg hK⟩
  simpa [q] using hTaylor

end Taylor


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis
