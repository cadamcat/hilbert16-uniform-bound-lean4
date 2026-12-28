import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ParamIntegral
import Hilbert16.CleanRoom.PowerDerivs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Differences of a smooth function as an integral of its derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric MeasureTheory
open scoped Topology Interval
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N s : ℕ}

/-- The iterated derivatives of a vector-valued map are bounded by a
common bound of those of its components. -/
theorem norm_iteratedFDeriv_pi_le {n : ℕ} {Φ : Space N → Space s} {x : Space N}
    (hΦ : ContDiffAt ℝ n Φ x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l, ‖iteratedFDeriv ℝ n (fun y => Φ y l) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n Φ x‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have comp := (ContinuousLinearMap.proj l : Space s →L[ℝ] ℝ).iteratedFDeriv_comp_left hΦ le_rfl
  have at_m := congrArg (fun L => L m) comp
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at at_m
  have e : ((ContinuousLinearMap.proj l : Space s →L[ℝ] ℝ) ∘ Φ) = fun y => Φ y l := rfl
  rw [e] at at_m
  rw [← at_m]
  exact ((iteratedFDeriv ℝ n (fun y => Φ y l) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h l) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- Hadamard's form of the mean value theorem: on a segment inside a
set where `g` is `C^1`, the difference is the integrated derivative
applied to the displacement. -/
theorem sub_eq_integral_fderiv {g : Space s → ℝ} {V : Set (Space s)}
    (hg : ∀ p ∈ V, ContDiffAt ℝ 1 g p) {p q : Space s}
    (seg : ∀ t ∈ Icc (0 : ℝ) 1, q + t • (p - q) ∈ V) :
    g p - g q = (∫ t in (0 : ℝ)..1, fderiv ℝ g (q + t • (p - q))) (p - q) := by
  let φ : ℝ → ℝ := fun t => g (q + t • (p - q))
  have inner : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • (p - q)) (p - q) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (p - q)).const_add q
  have deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ g (q + t • (p - q)) (p - q)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact ((hg _ (seg t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (inner t)
  have cont : ContinuousOn (fun t : ℝ => fderiv ℝ g (q + t • (p - q))) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (ContDiffAt.fderiv_right (m := 0) (hg _ (seg t ht)) (by norm_num)).continuousAt
    exact (ContinuousAt.comp (f := fun t : ℝ => q + t • (p - q)) hd
      (inner t).continuousAt).continuousWithinAt
  have int : IntervalIntegrable (fun t : ℝ => fderiv ℝ g (q + t • (p - q))) volume 0 1 :=
    cont.intervalIntegrable
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (ContinuousOn.intervalIntegrable (fun t ht =>
      ((cont t ht).clm_apply continuousWithinAt_const)))
  rw [ContinuousLinearMap.intervalIntegral_apply int, ftc]
  simp [φ]

#print axioms norm_iteratedFDeriv_pi_le
#print axioms sub_eq_integral_fderiv

end Hilbert16.CleanRoom
