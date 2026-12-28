import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.AdditiveA.Pending.SliceFDeriv
import Hilbert16.AdditiveA.Pending.SliceTaylor
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The linear fiber coefficient of the formal fiber recursion vanishes -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Differentiate `formalTransformRHS S (formalTransform S) k Y u` in `u` at `0`
(joint analyticity from `formal_transform_analytic` lets derivatives in `u` commute with the
`h`-Taylor coefficient at `0` and with the profile `fderiv`s in the Euler operator).
- Forcing: `∂_u [h^k] g (Y, Ptr_k (Y, u, h))|_{u=0} = [h^k] (∂_v g (Y, Ptr_k (Y, 0, h)) ·
  ∂_u Ptr_k (Y, 0, h))`, and by `formal_transform_at_zero`, `Ptr_k (Y, 0, h) =
  (formalGraphState S k).1 Y h` and `∂_u Ptr_k (Y, 0, h) = 1`; so it equals `formalSlope S k Y`.
- Euler term: `∂_u` of `formalEuler S (fun Y' => T̂_k Y' u) Y - k T̂_k Y u` at `u = 0` is the
  Euler operator of `Y' ↦ ∂_u T̂_k Y' 0`, a constant (`1` or `0`) near `Y`, minus `k` times it;
  for `k = 0` it is `0 - 0`, for `k ≥ 1` it is `0`.
- Slope sum: `∂_u (u ∂_u T̂_l) |_{u=0} = ∂_u T̂_l Y 0 = [l = 0]`, so the sum gives
  `formalSlope S k Y`.
The total is `s_k - 0 - s_k = 0`. -/

private lemma formalRoom_isOpen (S : AdditiveASpec) (ρ₀ η₀ : ℝ) :
    IsOpen (formalRoom S ρ₀ η₀) := by
  have hslow : Continuous (fun Y : FormalPoint S =>
      ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖) := by
    fun_prop
  have hparameter : Continuous (fun Y : FormalPoint S =>
      ‖(fun i : Fin S.ordinaryDimension =>
          Y (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖) := by
    fun_prop
  rw [formalRoom]
  exact (hslow.isOpen_preimage (Iio ρ₀) isOpen_Iio).inter
    (hparameter.isOpen_preimage (Iio η₀) isOpen_Iio)

private lemma formalTransform_deriv_hasDerivAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (l : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    HasDerivAt (fun u => u * deriv (formalTransform S l Y) u) (if l = 0 then 1 else 0) 0 := by
  by_cases hl : l = 0
  · subst hl
    have hT : formalTransform S 0 Y = id := funext (formalTransform_zero S Y)
    have hd : deriv (formalTransform S 0 Y) = fun _ => 1 := by
      rw [hT]
      ext u
      exact (hasDerivAt_id u).deriv
    have heq : (fun u => u * deriv (formalTransform S 0 Y) u) = id := by
      ext u
      simp [hd]
    rw [heq]
    simp only [ite_true]
    exact hasDerivAt_id (0 : ℂ)
  · simp only [hl, ite_false]
    have han := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS l).1
    have hrpos : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
    have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (S.stateRadius / 4) :=
      Metric.mem_ball_self hrpos
    have hpt : (Y, (0 : ℂ)) ∈ formalRoom S ρ₀ η₀ ×ˢ Metric.ball (0 : ℂ) (S.stateRadius / 4) :=
      ⟨hY, h0ball⟩
    have hanAt : AnalyticAt ℂ (fun p : FormalPoint S × ℂ => formalTransform S l p.1 p.2) (Y, 0) :=
      han (Y, 0) hpt
    have hanSlice : AnalyticAt ℂ (formalTransform S l Y) 0 := hanAt.along_snd
    have hanDeriv : AnalyticAt ℂ (deriv (formalTransform S l Y)) 0 := hanSlice.deriv
    have hdiff : DifferentiableAt ℂ (deriv (formalTransform S l Y)) 0 := hanDeriv.differentiableAt
    have hprod := (hasDerivAt_id (0 : ℂ)).mul hdiff.hasDerivAt
    have hzero := (formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS l Y hY).2
    simp [hl] at hzero
    convert hprod using 1
    · ext u
      simp [Pi.mul_apply]
    · simp [hzero]

private lemma slope_sum_hasDerivAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (k : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    HasDerivAt
      (fun u => ∑ l ∈ Finset.range (k + 1), formalSlope S (k - l) Y * (u * deriv (formalTransform S l Y) u))
      (formalSlope S k Y) 0 := by
  have hterm (l : ℕ) : HasDerivAt
      (fun u => formalSlope S (k - l) Y * (u * deriv (formalTransform S l Y) u))
      (formalSlope S (k - l) Y * (if l = 0 then 1 else 0)) 0 :=
    (formalTransform_deriv_hasDerivAt S hρ₀ hρS hρ1 hη₀ hηS l hY).const_mul _
  have hsum := HasDerivAt.fun_sum (u := Finset.range (k + 1)) (fun l _ => hterm l)
  have hval : ∑ l ∈ Finset.range (k + 1), formalSlope S (k - l) Y * (if l = 0 then (1 : ℂ) else 0) =
      formalSlope S k Y := by
    rw [Finset.sum_eq_single_of_mem (a := 0)]
    · simp
    · exact Finset.mem_range.mpr (Nat.succ_pos k)
    · intro b _ hb0
      simp [hb0]
  rw [hval] at hsum
  exact hsum

private lemma formalTransform_mul_hasDerivAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (k : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    HasDerivAt (fun u => (k : ℂ) * formalTransform S k Y u) 0 0 := by
  have han := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS k).1
  have hrpos : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (S.stateRadius / 4) := Metric.mem_ball_self hrpos
  have hanSlice : AnalyticAt ℂ (formalTransform S k Y) 0 :=
    (han (Y, 0) ⟨hY, h0ball⟩).along_snd
  have hd : HasDerivAt (formalTransform S k Y) (deriv (formalTransform S k Y) 0) 0 :=
    hanSlice.differentiableAt.hasDerivAt
  have hzero := (formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS k Y hY).2
  have hprod := hd.const_mul (k : ℂ)
  rw [hzero] at hprod
  convert hprod using 1
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

private lemma fiberInv_eq (F : ℂ → ℂ) (u : ℂ) :
    fiberInv F u = -F 0 + u ^ 2 * ∑' m : ℕ,
      iteratedDeriv (m + 2) F 0 / ((m + 2).factorial : ℂ) / ((m + 1 : ℕ) : ℂ) * u ^ m := by
  unfold fiberInv
  congr 1
  rw [← tsum_mul_left]
  congr 1
  ext m
  have hpow : u ^ (m + 2) = u ^ 2 * u ^ m := by
    rw [pow_add, mul_comm]
  rw [hpow]
  ring

private lemma formalEuler_zero_eq (S : AdditiveASpec) (Y : FormalPoint S) (u : ℂ) :
    formalEuler S (fun Y' => formalTransform S 0 Y' u) Y = 0 := by
  have heq : (fun Y' => formalTransform S 0 Y' u) = fun _ => u := by
    ext Y'
    exact formalTransform_zero S Y' u
  simp only [formalEuler, heq, fderiv_const_apply, zero_apply, mul_zero,
    Finset.sum_const_zero]

private lemma formalEuler_zero_hasDerivAt (S : AdditiveASpec) (Y : FormalPoint S) :
    HasDerivAt (fun u => formalEuler S (fun Y' => formalTransform S 0 Y' u) Y) 0 0 := by
  have heq : (fun u => formalEuler S (fun Y' => formalTransform S 0 Y' u) Y) = fun _ => 0 := by
    ext u
    exact formalEuler_zero_eq S Y u
  rw [heq]
  exact hasDerivAt_const 0 0

private lemma forcing_zero_eq (S : AdditiveASpec) (Y : FormalPoint S) (u : ℂ) :
    formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) 0 Y' u h) 0 Y =
      formalField S Y u := by
  unfold formalForcing formalTransformTrunc
  simp [formalTransform_zero]

private lemma formalSlope_zero_val (S : AdditiveASpec) (Y : FormalPoint S) :
    formalSlope S 0 Y = deriv (formalField S Y) 0 := by
  simp [formalSlope, formalStateSlope, formalGraphState]

private lemma formalFieldArgs_analyticAt' (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) :
    AnalyticAt ℂ (formalFieldArgs S Y) v := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simpa [formalFieldArgs] using
        (analyticAt_const (v := Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j))) (x := v))
    · intro j
      have heq : (fun w : ℂ => formalFieldArgs S Y w
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count j))) = fun w => w := by
        funext w
        simp [formalFieldArgs]
      rw [heq]
      exact analyticAt_id
  · intro j
    simpa [formalFieldArgs] using
      (analyticAt_const (v := Y (Fin.natAdd (S.slow.count + 1) j)) (x := v))

private lemma formalField_args_mem' (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) {v : ℂ}
    (hv : ‖v‖ < S.stateRadius) : formalFieldArgs S Y v ∈ S.field.domain := by
  let P : ComplexSpace (S.slow.count + 1) := fun i =>
    Y (Fin.castAdd S.ordinaryDimension i)
  let X : ComplexSpace S.slow.count := fun i =>
    Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let η' : ComplexSpace S.ordinaryDimension := fun i =>
    Y (Fin.natAdd (S.slow.count + 1) i)
  have hP : ‖P‖ < ρ := by simpa [P] using hY.1
  have hη : ‖η' - complexify S.parameterCenter‖ < η := by
    simpa [η'] using hY.2
  have hXle : ‖X‖ ≤ ‖P‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg P)).2
    intro i
    simpa [X, P] using (norm_le_pi_norm P (Fin.castAdd 1 i))
  have hX : ‖X‖ < S.profileRadius := hXle.trans_lt (hP.trans_le hρS)
  have hη' : ‖η' - complexify S.parameterCenter‖ < S.parameterRadius := hη.trans_le hηS
  have hargs : formalFieldArgs S Y v =
      Fin.append (Fin.append X (fun _ : Fin 1 => v)) η' := rfl
  rw [hargs]
  exact S.larger_room X v η' hX hv hη'

private lemma formalField_analyticOn' (S : AdditiveASpec) {ρ η : ℝ}
    (hρS : ρ ≤ S.profileRadius) (hηS : η ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) :
    AnalyticOnNhd ℂ (fun v => formalField S Y v) (ball 0 S.stateRadius) := by
  intro v hv
  have hv' : ‖v‖ < S.stateRadius := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hmem := formalField_args_mem' S hρS hηS hY hv'
  change AnalyticAt ℂ (S.field.value ∘ formalFieldArgs S Y) v
  exact (S.field.analytic _ hmem).comp (formalFieldArgs_analyticAt' S Y v)

private lemma formalEuler_hasDerivAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (k : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    HasDerivAt (fun u => formalEuler S (fun Y' => formalTransform S k Y' u) Y) 0 0 := by
  by_cases hk : k = 0
  · subst hk
    exact formalEuler_zero_hasDerivAt S Y
  · have hroom := (formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS).1
    have hrpos : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
    set U : Set (FormalPoint S × ℂ) := formalRoom S ρ₀ η₀ ×ˢ ball (0 : ℂ) (S.stateRadius / 4)
    have hU : IsOpen U := hroom.prod isOpen_ball
    have han := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS k).1
    have hp : (Y, (0 : ℂ)) ∈ U := ⟨hY, mem_ball_self hrpos⟩
    have hzero : (fun Y' => deriv (fun u => formalTransform S k Y' u) 0) =ᶠ[nhds Y]
        fun _ => (0 : ℂ) := by
      filter_upwards [hroom.mem_nhds hY] with Y' hY'
      have := (formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS k Y' hY').2
      simpa [hk] using this
    have hterm : ∀ i : Fin (S.slow.count + 1), HasDerivAt
        (fun u => (additiveSlowWeight S.slow i : ℂ) * Y (Fin.castAdd S.ordinaryDimension i) *
          fderiv ℂ (fun Y' => formalTransform S k Y' u) Y
            (Pi.single (Fin.castAdd S.ordinaryDimension i) 1)) 0 0 := by
      intro i
      have h := hasDerivAt_fderiv_slice (f := fun p : FormalPoint S × ℂ =>
        formalTransform S k p.1 p.2) hU han hp (Pi.single (Fin.castAdd S.ordinaryDimension i) 1)
      rw [hzero.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h
      have h2 := h.const_mul ((additiveSlowWeight S.slow i : ℂ) *
        Y (Fin.castAdd S.ordinaryDimension i))
      simpa using h2
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    simp only [Finset.sum_const_zero] at hsum
    unfold formalEuler
    exact hsum

private lemma forcing_hasDerivAt (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (k : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    HasDerivAt
      (fun u => formalForcing S (fun Y' h => formalTransformTrunc (formalTransform S) k Y' u h) k Y)
      (formalSlope S k Y) 0 := by
  have hroom := (formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS).1
  have hrpos : 0 < S.stateRadius / 4 := div_pos S.stateRadius_positive (by norm_num)
  have hrS : S.stateRadius / 4 < S.stateRadius := by linarith [S.stateRadius_positive]
  have hTan : ∀ i, AnalyticOnNhd ℂ (formalTransform S i Y) (ball (0 : ℂ) (S.stateRadius / 4)) := by
    intro i u hu
    have h := (formal_transform_analytic S hρ₀ hρS hρ1 hη₀ hηS i).1 (Y, u) ⟨hY, hu⟩
    exact h.comp (analyticAt_const.prod analyticAt_id)
  set P : ℂ × ℂ → ℂ := fun p => formalTransformTrunc (formalTransform S) k Y p.1 p.2 with hPdef
  set B : Set (ℂ × ℂ) := ball (0 : ℂ) (S.stateRadius / 4) ×ˢ univ with hBdef
  have hPan : AnalyticOnNhd ℂ P B := by
    intro p hp
    simp only [hPdef, formalTransformTrunc]
    refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
    exact ((hTan i p.1 hp.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)
  set U : Set (ℂ × ℂ) := B ∩ P ⁻¹' ball (0 : ℂ) S.stateRadius with hUdef
  have hU : IsOpen U :=
    hPan.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) isOpen_ball
  have hP0 : ∀ h : ℂ, P (0, h) = (formalGraphState S k).1 Y h := by
    intro h
    rw [formalGraphState_fst]
    simp only [hPdef, formalTransformTrunc]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS i Y hY).1]
  have h00 : ((0 : ℂ), (0 : ℂ)) ∈ U := by
    refine ⟨⟨mem_ball_self hrpos, mem_univ _⟩, ?_⟩
    show P (0, 0) ∈ ball (0 : ℂ) S.stateRadius
    rw [hP0, formalGraphState_fst, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.succ_pos k)) (fun i _ hi => by simp [zero_pow hi])]
    simp [formalGraph_zero, S.stateRadius_positive]
  have hfield := formalField_analyticOn' S hρS hηS hY
  set G : ℂ × ℂ → ℂ := fun p => formalField S Y (P p) with hGdef
  have hGan : AnalyticOnNhd ℂ G U := fun p hp =>
    (hfield (P p) hp.2).comp (hPan p hp.1)
  have hmain := hasDerivAt_iteratedDeriv_slice hU hGan h00 k
  have hev : (fun h => deriv (fun u => G (u, h)) 0) =ᶠ[nhds (0 : ℂ)]
      fun h => formalStateSlope S Y ((formalGraphState S k).1 Y h) := by
    have hcont : Continuous (fun h : ℂ => ((0 : ℂ), h)) := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h00)] with h hh
    have hPd : HasDerivAt (fun u => P (u, h)) 1 0 := by
      have hs : HasDerivAt (fun u => P (u, h))
          (∑ i ∈ Finset.range (k + 1), deriv (formalTransform S i Y) 0 * h ^ i) 0 := by
        simp only [hPdef, formalTransformTrunc]
        refine HasDerivAt.fun_sum (fun i _ => ?_)
        exact ((hTan i 0 (mem_ball_self hrpos)).differentiableAt.hasDerivAt).mul_const _
      convert hs using 1
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
      · rw [(formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS 0 Y hY).2]; simp
      · intro i _ hi
        rw [(formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ hηS i Y hY).2]; simp [hi]
    have hgd : HasDerivAt (formalField S Y) (deriv (formalField S Y) (P (0, h))) (P (0, h)) :=
      (hfield (P (0, h)) hh.2).differentiableAt.hasDerivAt
    have hcomp := hgd.comp (0 : ℂ) hPd
    simp only [mul_one] at hcomp
    show deriv (fun u => formalField S Y (P (u, h))) 0 = _
    rw [show (fun u => formalField S Y (P (u, h))) = formalField S Y ∘ fun u => P (u, h) from rfl,
      hcomp.deriv, hP0]
    rfl
  rw [hev.iteratedDeriv_eq] at hmain
  have h2 := hmain.div_const (k.factorial : ℂ)
  exact h2

/-- The right side of the formal fiber recursion has no linear term in the
fiber coordinate. -/
theorem formal_transform_consistency (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (k : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    deriv (formalTransformRHS S (formalTransform S) k Y) 0 = 0 := by
  have hforce := forcing_hasDerivAt S hρ₀ hρS hρ1 hη₀ hηS k hY
  have heuler := formalEuler_hasDerivAt S hρ₀ hρS hρ1 hη₀ hηS k hY
  have hTmul := formalTransform_mul_hasDerivAt S hρ₀ hρS hρ1 hη₀ hηS k hY
  have hslope := slope_sum_hasDerivAt S hρ₀ hρS hρ1 hη₀ hηS k hY
  have heuler_sub := heuler.sub hTmul
  have hforce_sub := hforce.sub heuler_sub
  have htotal := hforce_sub.sub hslope
  have hval : formalSlope S k Y - (0 - 0) - formalSlope S k Y = 0 := by ring
  rw [hval] at htotal
  change HasDerivAt (formalTransformRHS S (formalTransform S) k Y) 0 0 at htotal
  exact htotal.deriv

end Hilbert16.AdditiveA
