import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
import Hilbert16.PackageProofs.InsertLogarithm.LogRelations
import Hilbert16.PackageProofs.InsertLogarithm.ScaleInsertion
/-!
# The logarithm of a vanishing signed coordinate

The positive logarithmic escape has an exact signed exponential inverse.
Every divergent affine expansion has a positive first large coefficient.
-/

noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A fixed signed nonzero coordinate has its prescribed sign. -/
theorem signed_abs_identity (sign : Bool) (t : ℝ) (h : 0 < lateralSign sign * t) :
    lateralSign sign * |t| = t := by
  cases sign <;> simp only [lateralSign, Bool.false_eq_true, ite_false, ite_true,
    one_mul, neg_mul] at h ⊢
  · rw [abs_of_neg (by linarith : t < 0)]
    ring
  · exact abs_of_pos h

/-- The coordinate is recovered exactly from its negative logarithm.
Source: 02-flags.tex:183–188. -/
theorem signed_exponential_recovery (sign : Bool) (t : ℝ)
    (h : 0 < lateralSign sign * t) :
    lateralSign sign * Real.exp (-(-Real.log |t|)) = t := by
  have ht : t ≠ 0 := by intro ht; simp [ht] at h
  rw [neg_neg, Real.exp_log (abs_pos.mpr ht)]
  exact signed_abs_identity sign t h

/-- A signed coordinate tending to zero gives a logarithm tending to positive
infinity. Source: 02-flags.tex:159–160. -/
theorem vanishing_coordinate_log_diverges (t : ℕ → ℝ) (sign : Bool)
    (hzero : Tendsto t atTop (𝓝 0)) (hsign : ∀ q, 0 < lateralSign sign * t q) :
    Tendsto (fun q => -Real.log |t q|) atTop atTop := by
  have hnonzero : ∀ q, t q ≠ 0 := by
    intro q hq
    simpa only [hq, mul_zero, lt_self_iff_false] using hsign q
  have habs : Tendsto (fun q => |t q|) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [abs_zero] using hzero.abs,
      Eventually.of_forall fun q => abs_pos.mpr (hnonzero q)⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp habs)

/-- A divergent scalar represented by ordered large scales and a convergent
remainder has a positive first nonzero large coefficient. -/
theorem divergent_affine_leading {m k : ℕ} {F : FlagSignature m k}
    (S : FlagSequence F)
    (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) (c : Space m)
    (b : ℕ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L))
    (heq : ∀ q, f q = (∑ i, c i * S.scale q i) + b q) :
    ∃ first : Fin m, 0 < c first ∧ ∀ i, i < first → c i = 0 := by
  classical
  have hnonzero : ∃ i, c i ≠ 0 := by
    by_contra h
    have hc : ∀ i, c i = 0 := by simpa only [not_exists, not_not] using h
    have heq' : f = b := by
      funext q
      simpa only [hc, zero_mul, Finset.sum_const_zero, zero_add] using heq q
    rw [heq'] at hf
    obtain ⟨q, hq, hq'⟩ := ((hf.eventually_gt_atTop (L + 1)).and
      (hb.eventually (gt_mem_nhds (lt_add_one L)))).exists
    linarith
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  have hsupport : support.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first := support.min' hsupport
  have hfirst : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ i, i < first → c i = 0 := by
    intro i hi
    by_contra hc
    have hmem : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩
    exact (not_le_of_gt hi) (support.min'_le i hmem)
  have haffine : Tendsto (fun q => f q / (c first * S.scale q first)) atTop (𝓝 1) := by
    simpa only [← heq] using Hilbert16.PackageProofs.BoundedBackgroundStability.affine_div_leading_limit
      (fun i q => S.scale q i) first (fun q => S.positive q first) (S.diverges first)
      (fun j hj => S.hierarchy first j hj) c hfirst hbefore b
      (Hilbert16.PackageProofs.InsertLogarithm.eventually_abs_bound hb)
  refine ⟨first, ?_, hbefore⟩
  obtain ⟨q, hq, hq'⟩ := ((hf.eventually_gt_atTop 0).and
    (haffine.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  by_contra hc
  have hcneg : c first < 0 := lt_of_le_of_ne (le_of_not_gt hc) hfirst
  have hneg := div_neg_of_pos_of_neg hq (mul_neg_of_neg_of_pos hcneg (S.positive q first))
  linarith

/-- The signed exponential of an affine scale expression is analytic on the
entire ordinary and scale coordinate space. -/
def promotionRecovery {n m : ℕ} (sign : Bool) (c : Space m)
    (residual : Space n →L[ℝ] ℝ) (constant : ℝ) (x : Space (n + m)) : ℝ :=
  lateralSign sign * Real.exp (-(∑ i, c i * x (Fin.natAdd n i)) -
    (residual (fun i => x (Fin.castAdd m i)) + constant))

/-- The exact recovery formula introduces no logarithm into the analytic
background charts. -/
theorem promotionRecovery_analytic {n m : ℕ} (sign : Bool) (c : Space m)
    (residual : Space n →L[ℝ] ℝ) (constant : ℝ) (x : Space (n + m)) :
    AnalyticAt ℝ (promotionRecovery sign c residual constant) x := by
  have hs : AnalyticAt ℝ (fun x : Space (n + m) => ∑ i, c i * x (Fin.natAdd n i)) x := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (analyticAt_const (v := c i)).mul
      ((ContinuousLinearMap.proj (Fin.natAdd n i) :
        Space (n + m) →L[ℝ] ℝ).analyticAt x)
  have hr : AnalyticAt ℝ (fun x : Space (n + m) =>
      residual (fun i => x (Fin.castAdd m i))) x := by
    apply (residual.analyticAt _).comp
    apply analyticAt_pi_iff.mpr
    intro i
    exact (ContinuousLinearMap.proj (Fin.castAdd m i) :
      Space (n + m) →L[ℝ] ℝ).analyticAt x
  exact (analyticAt_const (v := lateralSign sign)).mul
    (hs.neg.sub (hr.add (analyticAt_const (v := constant)))).rexp'

@[simp] theorem promotionRecovery_append {n m : ℕ} (sign : Bool) (c : Space m)
    (residual : Space n →L[ℝ] ℝ) (constant : ℝ) (t : Space n) (z : Space m) :
    promotionRecovery sign c residual constant (Fin.append t z) =
      lateralSign sign * Real.exp (-(∑ i, c i * z i) - (residual t + constant)) := by
  simp only [promotionRecovery, Fin.append_right, Fin.append_left]


end Hilbert16.PackageProofs.OrdinaryPromotion
