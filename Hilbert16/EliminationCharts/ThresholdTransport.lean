import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.DeferredFloor.DeferredFloorPerturbation
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorLogSize
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorThresholdAgreement
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorThresholdJets
import Hilbert16.Blueprint.Elimination.DeferredFloor.OrdinaryScaleLog
import Hilbert16.Blueprint.Elimination.DeferredFloor.OrdinaryVariation
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
/-!
# Transport across logarithmic thresholds

A derivative bound needed only inside a fixed value range controls a short
segment starting in that range. Applied at polynomial logarithmic thresholds,
this gives symmetric comparison under negligible ordinary displacements.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A short segment cannot leave a value range before its derivative bound
has paid for the displacement. Source: `05-elimination.tex:993–1007`. -/
theorem threshold_segment_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x y : E} {K ε : ℝ}
    (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s)
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ s, |f z| ≤ |f x| + 1 → ‖fderiv ℝ f z‖ ≤ K)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hshort : K * ‖y - x‖ < ε / 2) :
    |f y - f x| ≤ ε := by
  let path : ℝ → E := fun t => x + t • (y - x)
  have hpath_mem : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ s := by
    intro t ht
    have heq : path t = (1 - t) • x + t • y := by
      dsimp [path]
      module
    rw [heq]
    exact hs hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hpath_deriv : ∀ t, HasDerivAt path (y - x) t := by
    intro t
    simpa only [path, id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (y - x)).const_add x)
  let g : ℝ → ℝ := fun t => f (path t) - f x
  let dg : ℝ → ℝ := fun t => fderiv ℝ f (path t) (y - x)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (dg t) t := by
    intro t ht
    exact ((hf _ (hpath_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hpath_deriv t)).sub_const (f x)
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) := fun t ht =>
    (hg t ht).continuousAt.continuousWithinAt
  have hboundary : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => ε / 2 * u + ε / 2) (ε / 2) t := by
    intro t
    convert ((hasDerivAt_id t).const_mul (ε / 2)).add_const (ε / 2) using 1 <;> simp
  have hfence := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    hcont (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => ε / 2 * t + ε / 2) (B' := fun _ => ε / 2)
    (by simp [g, path]; positivity) hboundary
    (fun t ht heq => ?_)
  · have h := hfence (right_mem_Icc.mpr zero_le_one)
    simpa [g, path, Real.norm_eq_abs] using h
  · have hsize : |f (path t) - f x| ≤ 1 := by
      change ‖g t‖ ≤ 1
      rw [heq]
      nlinarith [ht.1, ht.2, hε]
    have hvalue : |f (path t)| ≤ |f x| + 1 := by
      calc
        |f (path t)| = |f x + (f (path t) - f x)| := by congr 1; ring
        _ ≤ |f x| + |f (path t) - f x| := abs_add_le _ _
        _ ≤ |f x| + 1 := by linarith
    exact ((fderiv ℝ f (path t)).le_opNorm (y - x)).trans_lt
      ((mul_le_mul_of_nonneg_right
        (hbound _ (hpath_mem t (Ico_subset_Icc_self ht)) hvalue) (norm_nonneg _)).trans_lt
        hshort)

#print axioms threshold_segment_bound

/-- Negligibility puts a displacement inside every fixed positive room. -/
theorem negligible_eventually_lt {E : Type} [NormedAddCommGroup E]
    {δ : NumericalWidth} {v : ℕ → E} (hv : FloorNegligible δ v)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ q in atTop, ‖v q‖ < r := by
  filter_upwards [hv 1, δ.tends_zero.eventually (gt_mem_nhds hr)] with q hvq hδq
  have h : ‖v q‖ ≤ δ.value q := by simpa only [pow_one] using hvq
  exact h.trans_lt hδq

/-- Every fixed logarithmic loss is absorbed without spending the requested
final power of the numerical floor. Source: `05-elimination.tex:993–1007`. -/
theorem negligible_log_loss {E : Type} [NormedAddCommGroup E]
    {δ : NumericalWidth} {v : ℕ → E} (hv : FloorNegligible δ v)
    (D N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ q in atTop, K * floorLogSize δ q ^ D * ‖v q‖ < δ.value q ^ N / 2 := by
  have ht := (EliminationNumerics.tendsto_logLoss_mul_pow
    δ.tends_zero δ.positive D 1 le_rfl).const_mul K
  rw [mul_zero] at ht
  have hsmall : ∀ᶠ q in atTop,
      K * ((1 + |Real.log (δ.value q)|) ^ D * δ.value q) < 1 / 4 := by
    simpa only [pow_one, mul_zero] using ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hv (N + 1), hsmall] with q hvq hq
  have hp : 0 < δ.value q ^ N := pow_pos (δ.positive q) N
  calc
    K * floorLogSize δ q ^ D * ‖v q‖ ≤
        K * floorLogSize δ q ^ D * δ.value q ^ (N + 1) := by
      apply mul_le_mul_of_nonneg_left hvq
      exact mul_nonneg hK (pow_nonneg (by unfold floorLogSize; positivity) _)
    _ = (K * ((1 + |Real.log (δ.value q)|) ^ D * δ.value q)) * δ.value q ^ N := by
      simp only [floorLogSize, pow_succ]; ring
    _ < 1 / 4 * δ.value q ^ N := mul_lt_mul_of_pos_right hq hp
    _ < δ.value q ^ N / 2 := by nlinarith

variable {m k n : ℕ} {F : FlagSignature m k}

/-- The old free coordinates are unchanged at the reference ordinary input. -/
theorem ordinaryVariation_center (C : CurrentScaleChart F n) (q : ℕ) :
    ordinaryVariation C q (sourceBlock (C.point q)) = C.point q := by
  exact Fin.append_castAdd_natAdd

/-- Ordinary variation costs at most its absolute ordinary displacement. -/
theorem ordinaryVariation_dist_le (C : CurrentScaleChart F n) (q : ℕ) (t : Space n) :
    dist (ordinaryVariation C q t) (C.point q) ≤ ‖t - sourceBlock (C.point q)‖ := by
  have heq : ordinaryVariation C q t - C.point q =
      Fin.append (t - sourceBlock (C.point q)) (0 : Space k) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [ordinaryVariation, sourceBlock]
  rw [dist_eq_norm, heq]
  exact (EliminationNumerics.norm_append_le _ _).trans (by simp)

/-- A genuine ordinary ball remains inside the original physical domain. -/
theorem ordinaryVariation_mem (C : CurrentScaleChart F n) (q : ℕ) {t : Space n}
    (ht : t ∈ ball (sourceBlock (C.point q)) C.room) :
    ordinaryVariation C q t ∈ C.domain q := by
  refine C.room_inside q _ ((ordinaryVariation_dist_le C q t).trans_lt (mem_ball.mp ht))
    fun i _ => ?_
  simp only [ordinaryVariation, Fin.append_right, dist_self]
  exact C.freeRoom_positive q

/-- The actual scale logarithms are differentiable on that ordinary ball. -/
theorem ordinaryScaleLog_differentiable (C : CurrentScaleChart F n) (q : ℕ)
    (i : Fin m) {t : Space n} (ht : t ∈ ball (sourceBlock (C.point q)) C.room) :
    DifferentiableAt ℝ (ordinaryScaleLog C i q) t := by
  have hD := ordinaryVariation_mem C q ht
  have hvar : Differentiable ℝ (ordinaryVariation C q) := by
    have heq : ordinaryVariation C q = fun t =>
        EliminationNumerics.srcIncl n k t +
          EliminationNumerics.unkIncl n k (unknownBlock (C.point q)) := by
      funext t
      exact EliminationNumerics.append_eq_add _ _
    rw [heq]
    exact (EliminationNumerics.srcIncl n k).differentiable.add_const _
  have hs := ((C.scale_smooth q).contDiffAt ((C.domain_open q).mem_nhds hD)).differentiableAt
    (by simp)
  have hc := (ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).differentiableAt.comp
    (ordinaryVariation C q t) hs
  exact (hc.log (ne_of_gt (C.positive q _ hD i))).comp t hvar.differentiableAt

/-- Domain retention needs no logarithmic comparison hypothesis. -/
theorem deferred_floor_domain (C : CurrentScaleChart F n) (δ : NumericalWidth)
    (P : DeferredFloorPerturbation C δ) :
    ∀ᶠ q in atTop, ordinaryVariation C q (P.ordinary q) ∈ C.domain q := by
  filter_upwards [negligible_eventually_lt P.negligible C.room_positive] with q hq
  exact ordinaryVariation_mem C q (by simpa [mem_ball, dist_eq_norm] using hq)

/-- First-order threshold jets suffice for the symmetric deferred-floor
comparison. The argument starts at either endpoint in the comparison range.
Source: `05-elimination.tex:993–1007`. -/
theorem deferred_floor_agreement_of_jets (C : CurrentScaleChart F n) (δ : NumericalWidth)
    (H : FloorThresholdJets C δ 1) (P : DeferredFloorPerturbation C δ) (i : Fin m) :
    FloorThresholdAgreement δ
      (fun q => Real.log (C.scale q (C.point q) i))
      (fun q => ordinaryScaleLog C i q (P.ordinary q)) := by
  intro power B hB N
  obtain ⟨D, K, hK, hest⟩ := H.estimates power (B + 1) (by linarith)
  filter_upwards [hest, negligible_eventually_lt P.negligible H.radius_positive,
    negligible_log_loss P.negligible D N hK.le] with q hq hroom hshort
  let a := sourceBlock (C.point q)
  let b := P.ordinary q
  let f := ordinaryScaleLog C i q
  have ha : a ∈ ball a H.radius := mem_ball_self H.radius_positive
  have hb : b ∈ ball a H.radius := by simpa [a, b, mem_ball, dist_eq_norm] using hroom
  have hfa : f a = Real.log (C.scale q (C.point q) i) := by
    simp [f, a, ordinaryScaleLog, ordinaryVariation_center]
  have hL : 1 ≤ floorLogSize δ q ^ power := by
    apply one_le_pow₀
    unfold floorLogSize
    linarith [abs_nonneg (Real.log (δ.value q))]
  have htransport (x y : Space n) (hx : x ∈ ball a H.radius) (hy : y ∈ ball a H.radius)
      (hfx : |f x| ≤ B * floorLogSize δ q ^ power)
      (hd : ‖y - x‖ ≤ ‖b - a‖) : |f y - f x| ≤ δ.value q ^ N := by
    apply threshold_segment_bound (convex_ball a H.radius) hx hy
      (fun z hz => ordinaryScaleLog_differentiable C q i
        ((ball_subset_ball H.radius_small.le) hz))
      (K := K * floorLogSize δ q ^ D)
    · intro z hz hzval
      have hzthreshold : |f z| ≤ (B + 1) * floorLogSize δ q ^ power := by
        calc
          |f z| ≤ |f x| + 1 := hzval
          _ ≤ B * floorLogSize δ q ^ power + 1 := by linarith
          _ ≤ (B + 1) * floorLogSize δ q ^ power := by nlinarith
      have h := (hq i z hz hzthreshold).2 1 le_rfl
      simpa only [norm_iteratedFDeriv_one] using h
    · exact pow_pos (δ.positive q) N
    · exact pow_le_one₀ (δ.positive q).le (δ.small q)
    · exact (mul_le_mul_of_nonneg_left hd
        (mul_nonneg hK.le (pow_nonneg (by unfold floorLogSize; positivity) _))).trans_lt hshort
  intro hthreshold
  rcases hthreshold with hleft | hright
  · simpa only [hfa] using htransport a b ha hb (by simpa [hfa] using hleft) le_rfl
  · have h := htransport b a hb ha hright (by rw [norm_sub_rev])
    simpa only [hfa, abs_sub_comm] using h

#print axioms negligible_eventually_lt
#print axioms negligible_log_loss
#print axioms ordinaryVariation_center
#print axioms ordinaryVariation_dist_le
#print axioms ordinaryVariation_mem
#print axioms ordinaryScaleLog_differentiable
#print axioms deferred_floor_domain
#print axioms deferred_floor_agreement_of_jets

end Hilbert16.EliminationCharts
