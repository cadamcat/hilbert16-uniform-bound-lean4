import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalAgreeOff
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
noncomputable section

open Hilbert16.AdditivePrimitives

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped ContDiff Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private def smallFinalSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem smallFinalSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    smallFinalSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [smallFinalSliceDirs]

private theorem smallFinalSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (smallFinalSliceDirs (n := n) (i :: w)) = smallFinalSliceDirs w := by
  funext r
  change smallFinalSliceDirs (n := n) (i :: w) r.succ = smallFinalSliceDirs (n := n) w r
  simp [smallFinalSliceDirs]

private theorem smallFinalProfileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (smallFinalSliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (smallFinalSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (smallFinalSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (smallFinalSliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc := hdiff.iteratedFDeriv_succ_apply_left'
      (m := smallFinalSliceDirs (n := n) (i :: rest))
    rw [smallFinalSliceDirs_cons_zero, smallFinalSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

private theorem smallFinalTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := smallFinalProfileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold smallFinalSliceDirs at h
  rw [← h]

private theorem smallFinalProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) =
      fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, Hilbert16.AdditivePrimitives.complexProfileJet_cons, coordDeriv, coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

private theorem smallFinalTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun z => v (y.1 + z, y.2)) β := by
  rw [smallFinalTaylorCoeff_eq_slice_jet hroom hv hy β]
  unfold multiTaylorCoefficient
  have h := congrFun (smallFinalProfileJet_translate (multiIndexList β)
    (fun z => v (z, y.2)) y.1) 0
  simpa [multiIndexList] using congrArg (fun z : ℂ => z / ∏ t, ((β t).factorial : ℂ)) h.symm

section SmallTaylorLocalAnalytic

local instance smallFinalComplexNormedAddCommGroup : NormedAddCommGroup ℂ :=
  NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
local instance smallFinalComplexNormedSpace : NormedSpace ℂ ℂ :=
  NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)

private theorem smallFinalTaylorCoeff_factor_zero {p n : ℕ}
    {H f : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (t : Fin p) (N : ℕ) (hH : AnalyticAt ℂ H y) (hf : AnalyticAt ℂ f y)
    (hfactor : f =ᶠ[𝓝 y] fun z => z.1 t ^ N * H z) (hy : y.1 t = 0)
    (β : Fin p → ℕ) (hβ : β t < N) :
    smallTaylorCoeff f y β = 0 := by
  obtain ⟨r₀, hr₀, hH₀⟩ := hH.exists_ball_analyticOnNhd
  obtain ⟨rF, hrF, hf₀⟩ := hf.exists_ball_analyticOnNhd
  have hclose : {z | ‖H z - H y‖ < 1} ∈ 𝓝 y := by
    filter_upwards [hH.continuousAt.eventually (Metric.ball_mem_nhds (H y) one_pos)] with z hz
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hclose
  have hfactorSet : {z | f z = z.1 t ^ N * H z} ∈ 𝓝 y := hfactor
  obtain ⟨rFactor, hrFactor, hballFactor⟩ := Metric.mem_nhds_iff.mp hfactorSet
  let r : ℝ := min r₀ (min r₁ (min rF rFactor))
  let ρ : ℝ := r / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hρ : 0 < ρ := by positivity
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hrle₀ : r ≤ r₀ := by dsimp [r]; exact min_le_left _ _
  have hrle₁ : r ≤ r₁ := by dsimp [r]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrleF : r ≤ rF := by
    dsimp [r]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrleFactor : r ≤ rFactor := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let shift : ComplexSpace p → ((Fin p → ℂ) × ComplexSpace n) := fun z => (y.1 + z, y.2)
  let slice : ComplexSpace p → ℂ := fun z => f (shift z)
  let hslice : ComplexSpace p → ℂ := fun z => H (shift z)
  have hmap : AnalyticAt ℂ shift 0 := by fun_prop
  have hhslice : AnalyticAt ℂ hslice 0 := by
    change AnalyticAt ℂ (H ∘ shift) 0
    have hH' : AnalyticAt ℂ H (shift 0) := by simpa [shift] using hH
    exact AnalyticAt.comp (g := H) (f := shift) (x := 0) hH' hmap
  have hslice_analytic : AnalyticOnNhd ℂ slice (Metric.ball 0 r) := by
    intro z hz
    have hz' : ‖z‖ < r₀ := by
      have hz0 : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact hz0.trans_le hrle₀
    have hpair : (y.1 + z, y.2) ∈ Metric.ball y r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [Prod.norm_def, dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hz'
    change AnalyticAt ℂ (f ∘ shift) z
    exact AnalyticAt.comp (g := f) (f := shift) (x := z)
      (hf₀ (shift z) (by
        rw [Metric.mem_ball, dist_eq_norm]
        have hzF : ‖z‖ < rF := (by
          have hz0 : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
          exact hz0.trans_le hrleF)
        simpa [Prod.norm_def, shift, dist_eq_norm, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm] using
            (max_lt_iff.mpr ⟨hzF, hrF⟩)))
      (by fun_prop)
  have hHbound : ∀ z ∈ Metric.ball 0 r, ‖hslice z‖ ≤ ‖H y‖ + 1 := by
    intro z hz
    have hz0 : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz1 : ‖z‖ < r₁ := hz0.trans_le hrle₁
    have hpair : (y.1 + z, y.2) ∈ Metric.ball y r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [Prod.norm_def, dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hz1
    have hc := hball₁ hpair
    have htriangle : ‖H (shift z)‖ ≤ ‖H y‖ + ‖H (shift z) - H y‖ := by
      calc
        ‖H (shift z)‖ = ‖(H (shift z) - H y) + H y‖ := by congr 1 <;> abel
        _ ≤ ‖H (shift z) - H y‖ + ‖H y‖ := norm_add_le _ _
        _ = _ := by ring
    dsimp [hslice]
    change ‖H (shift z) - H y‖ < 1 at hc
    calc
      ‖H (shift z)‖ ≤ ‖H y‖ + ‖H (shift z) - H y‖ := htriangle
      _ ≤ ‖H y‖ + 1 := by linarith
  let hweight : Fin p → ℕ := fun i => if i = t then 1 else 0
  have hα : ∑ i, hweight i * β i ≤ N - 1 := by
    have hsum : ∑ i : Fin p, hweight i * β i = β t := by
      classical
      simp [hweight]
    rw [hsum]
    omega
  let B : ℝ := (‖H y‖ + 1) * ρ ^ N
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : ComplexSpace p,
      (∀ i, ‖z i‖ ≤ ε ^ hweight i * ρ) →
        z ∈ Metric.ball 0 r ∧ ‖slice z‖ ≤ B * ε ^ ((N - 1) + 1) := by
    intro ε hε hε1 z hz
    have hcoord_le : ∀ i, ε ^ hweight i * ρ ≤ ρ := by
      intro i
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hzNorm : ‖z‖ ≤ ρ := by
      apply (pi_norm_le_iff_of_nonneg hρ.le).2
      intro i
      exact (hz i).trans (hcoord_le i)
    have hzU : z ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hzNorm.trans_lt hρr
    have hz_t : ‖z t‖ ≤ ε * ρ := by
      simpa [hweight, pow_one] using hz t
    have hfactz : slice z = z t ^ N * hslice z := by
      change f (shift z) = z t ^ N * H (shift z)
      have hpairFactor : shift z ∈ Metric.ball y rFactor := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hzFactor : ‖z‖ < rFactor := by
          have hz0 : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hzU
          exact hz0.trans_le hrleFactor
        simpa [Prod.norm_def, shift, dist_eq_norm, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm] using
            (max_lt_iff.mpr ⟨hzFactor, hrFactor⟩)
      have hEq := hballFactor hpairFactor
      change f (shift z) = (shift z).1 t ^ N * H (shift z) at hEq
      rw [hEq]
      simp [shift, hy, Pi.add_apply]
    refine ⟨hzU, ?_⟩
    rw [hfactz, norm_mul, norm_pow]
    calc
      ‖z t‖ ^ N * ‖hslice z‖ ≤ (ε * ρ) ^ N * (‖H y‖ + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_t _) (hHbound z hzU)
          (norm_nonneg _) (by positivity)
      _ = ((‖H y‖ + 1) * ρ ^ N) * ε ^ N := by rw [mul_pow]; ring
      _ = B * ε ^ ((N - 1) + 1) := by
        have hN : (N - 1) + 1 = N := by omega
        simp [B, hN]
  have hmulti := Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_zero_of_weighted
    (U := Metric.ball 0 r) hslice_analytic hweight (N - 1) hρ hbound hα
  rw [smallFinalTaylorCoeff_eq_multiTaylorCoefficient
    (hroom := Metric.isOpen_ball) (hv := hf₀) (hy := Metric.mem_ball_self hrF) β]
  simpa [slice] using hmulti

private theorem smallFinal_smallTaylorCoeff_sub {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β =
      smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfun : (fun z => f z - g z) = f - g := by
    funext z
    rfl
  rw [hfun]
  rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

end SmallTaylorLocalAnalytic

private theorem mixedSmallFullPolynomial_tail (ν : ℝ) (l J N : ℕ) (h : ℂ)
    (y : ℂ × MixedCoefficientPoint S) (hN : N ≤ J) :
    mixedSmallFullPolynomial S ν l J (h, y) - mixedSmallFullPolynomial S ν l N (h, y) =
      h ^ (N + 1) * ∑ q ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) y * h ^ q := by
  unfold mixedSmallFullPolynomial
  have hsplit : J + 1 = (N + 1) + (J - N) := by omega
  rw [hsplit, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [pow_add]
  ring

private def smallInverseRatioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) /
    (g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))

private theorem smallInverseRatio_eq_slot_mul_unit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E z =
      z.1 (fastPoleRatio g E).inverseSlot * smallInverseRatioUnit g E z := by
  dsimp [smallInverseRatio, smallInverseRatioUnit, fastPoleRatio]
  rw [mul_div_assoc]

private def smallBaseTailAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ) (N J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if ν ∈ smallChargeSet S then
    smallChargeFactor g ν z.1 *
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1 *
          (smallInverseRatioUnit g E z ^ (N + 1) *
            ∑ q ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                (fastSlotAt g z.1 .shift trivial, pt) * (smallInverseRatio g E z) ^ q)
  else 0

private theorem smallBaseValueAt_finalBin_diff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ε ε' ν : ℝ)
    (p q : ℤ) (N J : ℕ) (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hJ : fastGevreyDegree ε' p = J) (hN : fastGevreyDegree ε' q = N) (hNJ : N ≤ J) :
    smallBaseValueAt g E ε ε' ν true p z pt - smallBaseValueAt g E ε ε' ν true q z pt =
      z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) * smallBaseTailAt g E ν N J z pt := by
  classical
  by_cases hcharge : ν ∈ smallChargeSet S
  · simp only [smallBaseValueAt, if_pos hcharge, hJ, hN, if_true]
    let shift : ℂ := fastSlotAt g z.1 .shift trivial
    let sumJ : ℂ := ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
      smallClockPrefactor g ν l z.1 *
        mixedSmallFullPolynomial S ν l J
          (smallInverseRatio g E z, (shift, pt))
    let sumN : ℂ := ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
      smallClockPrefactor g ν l z.1 *
        mixedSmallFullPolynomial S ν l N
          (smallInverseRatio g E z, (shift, pt))
    let tailQ : ℕ → ℂ := fun l =>
      ∑ r ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + r))
          (shift, pt) * (smallInverseRatio g E z) ^ r
    let tailL : ℂ := ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
      smallClockPrefactor g ν l z.1 * tailQ l
    change (smallFreeTerm S ν shift pt + smallChargeFactor g ν z.1 * sumJ) -
        (smallFreeTerm S ν shift pt + smallChargeFactor g ν z.1 * sumN) =
      z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) * smallBaseTailAt g E ν N J z pt
    have hratio := smallInverseRatio_eq_slot_mul_unit g E z
    have hsumTail : sumJ - sumN =
        (smallInverseRatio g E z) ^ (N + 1) * tailL := by
      dsimp [sumJ, sumN]
      rw [← Finset.sum_sub_distrib]
      calc
        (∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          (smallClockPrefactor g ν l z.1 *
              mixedSmallFullPolynomial S ν l J
                (smallInverseRatio g E z, (shift, pt)) -
            smallClockPrefactor g ν l z.1 *
              mixedSmallFullPolynomial S ν l N
                (smallInverseRatio g E z, (shift, pt)))) =
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z.1 *
              (mixedSmallFullPolynomial S ν l J
                  (smallInverseRatio g E z, (shift, pt)) -
                mixedSmallFullPolynomial S ν l N
                  (smallInverseRatio g E z, (shift, pt))) := by
            apply Finset.sum_congr rfl
            intro l hl
            ring
        _ = ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z.1 *
              ((smallInverseRatio g E z) ^ (N + 1) * tailQ l) := by
            apply Finset.sum_congr rfl
            intro l hl
            rw [mixedSmallFullPolynomial_tail ν l J N (smallInverseRatio g E z) (shift, pt) hNJ]
        _ = (smallInverseRatio g E z) ^ (N + 1) * tailL := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro l hl
            ring
    have hpow :
        (smallInverseRatio g E z) ^ (N + 1) =
          z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
            smallInverseRatioUnit g E z ^ (N + 1) := by
      rw [hratio, mul_pow]
    have hUnitSum : smallInverseRatioUnit g E z ^ (N + 1) * tailL =
        ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          smallClockPrefactor g ν l z.1 *
            (smallInverseRatioUnit g E z ^ (N + 1) * tailQ l) := by
      dsimp [tailL]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    calc
      (smallFreeTerm S ν shift pt + smallChargeFactor g ν z.1 * sumJ) -
          (smallFreeTerm S ν shift pt + smallChargeFactor g ν z.1 * sumN) =
          smallChargeFactor g ν z.1 * (sumJ - sumN) := by ring
      _ = smallChargeFactor g ν z.1 * ((smallInverseRatio g E z) ^ (N + 1) *
            tailL) := by rw [hsumTail]
      _ = z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) * smallBaseTailAt g E ν N J z pt := by
        rw [hpow]
        calc
          smallChargeFactor g ν z.1 *
              (z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
                smallInverseRatioUnit g E z ^ (N + 1) * tailL) =
            z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
              (smallChargeFactor g ν z.1 *
                (smallInverseRatioUnit g E z ^ (N + 1) * tailL)) := by ring
          _ = z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
              (smallChargeFactor g ν z.1 *
                ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
                  smallClockPrefactor g ν l z.1 *
                    (smallInverseRatioUnit g E z ^ (N + 1) * tailQ l)) := by
                rw [hUnitSum]
          _ = z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) * smallBaseTailAt g E ν N J z pt := by
                simp only [smallBaseTailAt, if_pos hcharge, tailQ, shift]
  · simp [smallBaseValueAt, smallBaseTailAt, hcharge]

private theorem smallSlotShift_inverseSlot {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ)
    (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinv : (fastPoleRatio g E).inverseSlot = fastSlotEquiv g inv := by rfl
  have hslot : ((fastSlotEquiv g).symm (fastPoleRatio g E).inverseSlot).1 = FastSlot.inverse := by
    rw [hinv, Equiv.symm_apply_apply]
  simp [smallSlotShift, fastSlotShift, hslot]

private def smallBaseTailShift {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (ν : ℝ) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  smallBaseTailAt g (fastExtension D) ν N J
    (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2)

private theorem smallValueShift_finalBin_diff {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (ε ε' ν : ℝ) (p q : ℤ) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hJ : fastGevreyDegree ε' p = J) (hN : fastGevreyDegree ε' q = N) (hNJ : N ≤ J) :
    smallValueShift g Y ε ε' ν true p y v - smallValueShift g Y ε ε' ν true q y v =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
        smallBaseTailShift g Y ν N J y v := by
  unfold smallValueShift smallBaseTailShift
  rw [smallBaseValueAt_finalBin_diff g (fastExtension D) ε ε' ν p q N J
    (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint Y y.2 + v.2) hJ hN hNJ]
  simp only [Prod.fst]
  rw [smallSlotShift_inverseSlot]

private theorem smallFinal_mixedOutputJet_analyticOnNhd
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    {f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (word : List (Fin a)) : AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      let G : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := mixedOutputJet C f rest
      have hG : AnalyticOnNhd ℂ G U := ih
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ G) U := hG.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly : AnalyticOnNhd ℂ
          ((ContinuousLinearMap.apply ℂ ℂ e) ∘ (fderiv ℂ G)) U :=
        (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      simpa [G, e, Function.comp_def, mixedOutputJet] using happly

private theorem smallFinal_mixedOutputJet_sub
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    {f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin a)) :
    ∀ x ∈ U,
      mixedOutputJet C (fun v => f v - g v) word x =
        mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      intro x hx
      let F : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := mixedOutputJet C f rest
      let G : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := mixedOutputJet C g rest
      have hF : AnalyticOnNhd ℂ F U := smallFinal_mixedOutputJet_analyticOnNhd hU hf rest
      have hG : AnalyticOnNhd ℂ G U := smallFinal_mixedOutputJet_analyticOnNhd hU hg rest
      have hEq : mixedOutputJet C (fun v => f v - g v) rest =ᶠ[𝓝 x]
          fun v => F v - G v := by
        filter_upwards [hU.mem_nhds hx] with v hv
        exact ih v hv
      have hsub : fderiv ℂ (fun v => F v - G v) x = fderiv ℂ F x - fderiv ℂ G x :=
        fderiv_sub (hF x hx).differentiableAt (hG x hx).differentiableAt
      simp only [mixedOutputJet]
      rw [hEq.fderiv_eq, hsub]
      rfl

private theorem smallFinal_mixedOutputJet_const_mul
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    {f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (c : ℂ) (word : List (Fin a)) :
    ∀ x ∈ U,
      mixedOutputJet C (fun v => c * f v) word x =
        c * mixedOutputJet C f word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      intro x hx
      let F : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ := mixedOutputJet C f rest
      have hF : AnalyticOnNhd ℂ F U := smallFinal_mixedOutputJet_analyticOnNhd hU hf rest
      have hEq : mixedOutputJet C (fun v => c * f v) rest =ᶠ[𝓝 x]
          fun v => c * F v := by
        filter_upwards [hU.mem_nhds hx] with v hv
        exact ih v hv
      have hconst : fderiv ℂ (fun v => c * F v) x = c • fderiv ℂ F x :=
        fderiv_const_mul (hF x hx).differentiableAt c
      simp only [mixedOutputJet]
      rw [hEq.fderiv_eq, hconst]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl

private theorem smallFinal_mixedComplexLayout_analyticAt (w : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) w := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) w :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt w
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

private theorem smallFinal_fastCoefficientPoint_analyticAt
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fastCoefficientPoint Y) w := by
  have hw' : ((w ∈ E.domain ∧ w ∈ (Y.clock 0).domain) ∧ w ∈ (Y.clock 1).domain) ∧
      (∀ j : Fin a, w ∈ (Y.bounded j).domain) := by
    simpa only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] using hw
  have hvalues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    rw [analyticAt_pi_iff]
    intro j
    exact ((Y.bounded j).analytic w (hw'.2 j)).comp analyticAt_id
  have hlayout : AnalyticAt ℂ (fun z =>
      mixedComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    (smallFinal_mixedComplexLayout_analyticAt (C := C) _).comp hvalues
  have hpoint : AnalyticAt ℂ (fun z =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (mixedComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpoint

private theorem smallFinal_smallCoefficientRoom_sub {G : MixedTreeCoefficients S} :
    smallCoefficientRoom G ⊆ mixedSmallCoefficientRoom G
      (64 * mixedContourBase (mixedRoomData S)) := by
  intro pt hpt
  let β := mixedContourBase (mixedRoomData S)
  have hβ : 1 ≤ β := one_le_mixedContourBase (mixedRoomData S)
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (128 * β))
    (2 * G.inputRadius / (128 * β)) (2 * G.parameterRadius / (128 * β)) at hpt
  change pt ∈ mixedCoefficientBox S (2 * G.amplitude / (64 * β))
    (2 * G.inputRadius / (64 * β)) (2 * G.parameterRadius / (64 * β))
  rcases hpt with ⟨ha, hi, hs, hp⟩
  have hden₁ : 0 < 128 * β := by positivity
  have hden₂ : 0 < 64 * β := by positivity
  have hrA : 2 * G.amplitude / (128 * β) ≤ 2 * G.amplitude / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.amplitude_positive, hβ]
  have hrI : 2 * G.inputRadius / (128 * β) ≤ 2 * G.inputRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.input_positive, hβ]
  have hrP : 2 * G.parameterRadius / (128 * β) ≤
      2 * G.parameterRadius / (64 * β) := by
    rw [div_le_div_iff₀ hden₁ hden₂]
    nlinarith [G.parameter_positive, hβ]
  exact ⟨ha.trans_le hrA, hi.trans_le hrA, hs.trans_le hrI, hp.trans_le hrP⟩

private theorem smallFinal_fastSlotAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) (s : FastSlot m) (hs : s.Valid g)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    AnalyticAt ℂ (fun w => fastSlotAt g w s hs) z := by
  unfold fastSlotAt
  exact (analyticAt_pi_iff.mp analyticAt_id) ((fastSlotEquiv g) ⟨s, hs⟩)

private theorem smallFinal_smallTheta_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    AnalyticAt ℂ (fun w => smallTheta g c w) z := by
  unfold smallTheta
  apply Finset.analyticAt_fun_sum
  intro t ht
  exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)

private theorem smallFinal_smallChargeFactor_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    AnalyticAt ℂ (fun w => smallChargeFactor g ν w) z := by
  by_cases hν : ν = 0
  · simpa [smallChargeFactor, hν] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Fin (Fintype.card (FastSlotIndex g)) → ℂ => (1 : ℂ)) z)
  · simp [smallChargeFactor, hν]
    exact smallFinal_fastSlotAt_analyticAt g .charge (by simp [FastSlot.Valid]) z

private theorem smallFinal_ratioUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (w : ComplexSpace n) (hw : w ∈ E.domain) :
    AnalyticAt ℂ (fun w => g.ratioUnit E w) w := by
  have h0 : AnalyticAt ℂ (fun w => E.background w (g.leadingNode 0)) w :=
    E.background_analytic (g.leadingNode 0) w hw
  have h1 : AnalyticAt ℂ (fun w => E.background w (g.leadingNode 1)) w :=
    E.background_analytic (g.leadingNode 1) w hw
  have hk : AnalyticAt ℂ (fun w => E.background w g.ratioNode) w :=
    E.background_analytic g.ratioNode w hw
  unfold MixedUnbalancedGeometry.ratioUnit
  exact analyticAt_const.mul (analyticAt_cexp.comp (h0.sub h1 |>.sub hk))

private theorem smallFinal_smallTheta_zero_eq_numerator {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (w : ComplexSpace n)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallTheta g 0 z = ∑ t, (fastPoleRatio g E).numerator t w * z t := by
  simp [smallTheta, fastPoleRatio]

private theorem smallFinal_smallTheta_one_eq_denominator {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (w : ComplexSpace n)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallTheta g 1 z = ∑ t, (fastPoleRatio g E).denominator t w * z t := by
  simp [smallTheta, fastPoleRatio, otherMixedClock]

private theorem smallFinal_smallRoom_parts {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A (fastExtension D)) (ε r ν : ℝ) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hz : z ∈ smallPresRoom G g Y ε r ν true p) :
    z.2 ∈ Y.ordinaryDomain ∧ fastCoefficientPoint Y z.2 ∈ smallCoefficientRoom G ∧
      (∀ t, ‖z.1 t‖ < r) ∧
      g.ratioUnit (fastExtension D) z.2 *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit (fastExtension D) z.2‖ := by
  simpa [smallPresRoom] using hz

private theorem smallFinal_smallTheta_nonzero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ε : ℝ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hprod : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t ≠ 0)
    (hfloor : 2048 * ε < ‖g.ratioUnit E z.2‖) (hε : 0 < ε) :
    g.ratioUnit E z.2 ≠ 0 ∧
      (1 + smallTheta g 0 z.1 ≠ 0) ∧ (1 + smallTheta g 1 z.1 ≠ 0) := by
  have hunit : g.ratioUnit E z.2 ≠ 0 := by
    intro hzero
    simp [hzero] at hfloor
    have hpos : 0 < 2048 * ε := by positivity
    linarith
  have hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0 :=
    (mul_ne_zero_iff.mp hprod).2
  have hθ0 : 1 + smallTheta g 0 z.1 ≠ 0 := by
    rw [smallFinal_smallTheta_zero_eq_numerator g E z.2 z.1]
    exact hnum
  have hθ1 : 1 + smallTheta g 1 z.1 ≠ 0 := by
    rw [smallFinal_smallTheta_one_eq_denominator g E z.2 z.1]
    exact hden
  exact ⟨hunit, hθ0, hθ1⟩

private theorem smallFinal_smallClockPrefactor_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (l : ℕ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hθ0 : 1 + smallTheta g 0 z ≠ 0) (hθ1 : 1 + smallTheta g 1 z ≠ 0) :
    AnalyticAt ℂ (fun w => smallClockPrefactor g ν l w) z := by
  have htheta0 : AnalyticAt ℂ (fun w => smallTheta g 0 w) z :=
    by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
  have htheta1 : AnalyticAt ℂ (fun w => smallTheta g 1 w) z :=
    by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
  have hlead1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos 1))
  have hden : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z) ≠ 0 :=
    mul_ne_zero hlead1 hθ1
  have hleadInv0 : AnalyticAt ℂ
      (fun w => fastSlotAt g w (.leadInverse 0) (by simp [FastSlot.Valid])) z :=
    by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 0, by simp [FastSlot.Valid]⟩)
  have hleadInv1 : AnalyticAt ℂ
      (fun w => fastSlotAt g w (.leadInverse 1) (by simp [FastSlot.Valid])) z :=
    by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 1, by simp [FastSlot.Valid]⟩)
  unfold smallClockPrefactor
  simp only [otherMixedClock]
  fun_prop (disch := assumption)

private theorem smallFinal_smallInverseRatioUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hE : z.2 ∈ E.domain) (hunit : g.ratioUnit E z.2 ≠ 0)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0) :
    AnalyticAt ℂ (fun w => smallInverseRatioUnit g E w) z := by
  have hslotVec : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
    analyticAt_fst
  have hord : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2) z :=
    analyticAt_snd
  have hslot (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1 t) z :=
    (analyticAt_pi_iff.mp hslotVec) t
  have hnumCoeff (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          (fastPoleRatio g E).numerator t w.2) z := by
    have hc : AnalyticAt ℂ (fun _ : ComplexSpace n =>
        fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) z.2 := analyticAt_const
    have hc' : AnalyticAt ℂ
        (fun w : ComplexSpace n => (fastPoleRatio g E).numerator t w) z.2 := by
      simpa [fastPoleRatio] using hc
    exact hc'.comp hord
  have hdenCoeff (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          (fastPoleRatio g E).denominator t w.2) z := by
    have hc : AnalyticAt ℂ (fun _ : ComplexSpace n =>
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) z.2 := analyticAt_const
    have hc' : AnalyticAt ℂ
        (fun w : ComplexSpace n => (fastPoleRatio g E).denominator t w) z.2 := by
      simpa [fastPoleRatio, otherMixedClock] using hc
    exact hc'.comp hord
  have hnumAt : AnalyticAt ℂ (fun w =>
      1 + ∑ t, (fastPoleRatio g E).numerator t w.2 * w.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact (hnumCoeff t).mul (hslot t)
  have hdenAt : AnalyticAt ℂ (fun w =>
      1 + ∑ t, (fastPoleRatio g E).denominator t w.2 * w.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact (hdenCoeff t).mul (hslot t)
  have hbg0 : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w (g.leadingNode 0)) z.2 :=
    E.background_analytic (g.leadingNode 0) z.2 hE
  have hbg1 : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w (g.leadingNode 1)) z.2 :=
    E.background_analytic (g.leadingNode 1) z.2 hE
  have hbgk : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w g.ratioNode) z.2 :=
    E.background_analytic g.ratioNode z.2 hE
  have hunitAt : AnalyticAt ℂ (fun w : ComplexSpace n => g.ratioUnit E w) z.2 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    exact analyticAt_const.mul (analyticAt_cexp.comp (hbg0.sub hbg1 |>.sub hbgk))
  have hratioAt : AnalyticAt ℂ (fun w => g.ratioUnit E w.2) z := hunitAt.comp hord
  have hdenomAt : AnalyticAt ℂ (fun w =>
      g.ratioUnit E w.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t w.2 * w.1 t)) z :=
    hratioAt.mul hnumAt
  have hdenomNe : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0 :=
    mul_ne_zero hunit hnum
  unfold smallInverseRatioUnit
  fun_prop (disch := assumption)

private theorem smallFinal_smallInverseRatio_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hE : z.2 ∈ E.domain) (hunit : g.ratioUnit E z.2 ≠ 0)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0) :
    AnalyticAt ℂ (fun w => smallInverseRatio g E w) z := by
  have hslotVec : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
    analyticAt_fst
  have hslot : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        w.1 (fastPoleRatio g E).inverseSlot) z :=
    (analyticAt_pi_iff.mp hslotVec) (fastPoleRatio g E).inverseSlot
  have heq : (fun w => smallInverseRatio g E w) = fun w =>
      w.1 (fastPoleRatio g E).inverseSlot * smallInverseRatioUnit g E w := by
    funext w
    exact smallInverseRatio_eq_slot_mul_unit g E w
  rw [heq]
  exact hslot.mul (smallFinal_smallInverseRatioUnit_analyticAt g E z hE hunit hnum)

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallBaseTailAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (N J : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hz : z.2 ∈ E.domain)
    (hslots : ∀ t, ‖z.1 t‖ < κ.slot)
    (hprod : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit E z.2‖)
    (hpt : pt ∈ smallCoefficientRoom G) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
        smallBaseTailAt g E ν N J w.1 w.2) (z, pt) := by
  classical
  by_cases hcharge : ν ∈ smallChargeSet S
  · have ⟨hunit, hθ0, hθ1⟩ :=
      smallFinal_smallTheta_nonzero g E κ.cutoff (z.1, z.2) hprod hden hfloor κ.cutoff_pos
    have hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0 :=
      (mul_ne_zero_iff.mp hprod).2
    have hWfst : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
      analyticAt_fst
    have hpairfst : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S => w.1)
        (z, pt) := analyticAt_fst
    have hslotMap : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1.1) (z, pt) := AnalyticAt.comp hWfst hpairfst
    have hchargeSlots : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν w) z.1 := by
      by_cases hν0 : ν = 0
      · simpa [smallChargeFactor, hν0] using
          (analyticAt_const : AnalyticAt ℂ
            (fun _ : Fin (Fintype.card (FastSlotIndex g)) → ℂ => (1 : ℂ)) z.1)
      · simp only [smallChargeFactor, if_neg hν0]
        unfold fastSlotAt
        exact (analyticAt_pi_iff.mp analyticAt_id)
          ((fastSlotEquiv g) ⟨.charge, by simp [FastSlot.Valid]⟩)
    have htheta0 : AnalyticAt ℂ (fun w => smallTheta g 0 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have htheta1 : AnalyticAt ℂ (fun w => smallTheta g 1 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have hlead1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (g.leading_pos 1))
    have hclockDen : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z.1) ≠ 0 :=
      mul_ne_zero hlead1 hθ1
    have hleadInv0 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 0) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 0, by simp [FastSlot.Valid]⟩)
    have hleadInv1 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 1) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 1, by simp [FastSlot.Valid]⟩)
    have hprefSlots (l : ℕ) : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          smallClockPrefactor g ν l w) z.1 := by
      unfold smallClockPrefactor
      simp only [otherMixedClock]
      fun_prop (disch := assumption)
    have hsmallChargeW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallChargeFactor g ν w.1) z := by
      simpa only [Function.comp_def] using hchargeSlots.comp hWfst
    have hsmallCharge : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallChargeFactor g ν w.1.1) (z, pt) := by
      simpa only [Function.comp_def] using hsmallChargeW.comp hpairfst
    have hprefW (l : ℕ) : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallClockPrefactor g ν l w.1) z := by
      simpa only [Function.comp_def] using (hprefSlots l).comp hWfst
    have hpref (l : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallClockPrefactor g ν l w.1.1) (z, pt) := by
      simpa only [Function.comp_def] using (hprefW l).comp hpairfst
    have hratioUnitW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatioUnit g E w) z :=
      smallFinal_smallInverseRatioUnit_analyticAt g E z hz hunit hnum
    have hratioUnit : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatioUnit g E w.1) (z, pt) := by
      simpa only [Function.comp_def] using hratioUnitW.comp hpairfst
    have hinverseW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatio g E w) z :=
      smallFinal_smallInverseRatio_analyticAt g E z hz hunit hnum
    have hinverse : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatio g E w.1) (z, pt) := by
      simpa only [Function.comp_def] using hinverseW.comp hpairfst
    have hshiftW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastSlotAt g w.1 .shift trivial) z :=
      (smallFinal_fastSlotAt_analyticAt g .shift trivial z.1).comp hWfst
    have hshiftSlot : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          fastSlotAt g w.1.1 .shift trivial) (z, pt) := by
      simpa only [Function.comp_def] using hshiftW.comp hpairfst
    have hseries (l : ℕ) (q : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
            (fastSlotAt g w.1.1 .shift trivial, w.2)) (z, pt) := by
      have hshiftSmall : ‖fastSlotAt g z.1 .shift trivial‖ < (1 / 2 : ℝ) := by
        have hs : ‖fastSlotAt g z.1 .shift trivial‖ < κ.slot := by
          exact hslots (fastSlotEquiv g ⟨.shift, trivial⟩)
        have hsle : κ.slot ≤ (1 / 16 : ℝ) := κ.slot_le
        linarith
      have hpt' : pt ∈ mixedSmallCoefficientRoom G
          (64 * mixedContourBase (mixedRoomData S)) :=
        (smallFinal_smallCoefficientRoom_sub (G := G)) hpt
      have hroom : (fastSlotAt g z.1 .shift trivial, pt) ∈
          mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
        ⟨hshiftSmall, hpt'⟩
      have hanalytic : AnalyticAt ℂ (mixedSmallDampingSeries S ν l
          (mixedSmallInverseIndex S ν (N + 1 + q)))
          (fastSlotAt g z.1 .shift trivial, pt) := I.charges.analytic ν hν l
        (mixedSmallInverseIndex S ν (N + 1 + q))
        (fastSlotAt g z.1 .shift trivial, pt) hroom
      exact AnalyticAt.comp₂ hanalytic hshiftSlot analyticAt_snd
    have htailL : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l w.1.1 *
              (smallInverseRatioUnit g E w.1 ^ (N + 1) *
                ∑ q ∈ Finset.range (J - N),
                  mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                    (fastSlotAt g w.1.1 .shift trivial, w.2) * (smallInverseRatio g E w.1) ^ q))
        (z, pt) := by
      apply Finset.analyticAt_fun_sum
      intro l hl
      have htailQ : AnalyticAt ℂ
          (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
            ∑ q ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                (fastSlotAt g w.1.1 .shift trivial, w.2) * (smallInverseRatio g E w.1) ^ q)
          (z, pt) := by
        apply Finset.analyticAt_fun_sum
        intro q hq
        exact (hseries l q).mul (hinverse.pow q)
      exact (hpref l).mul ((hratioUnit.pow (N + 1)).mul htailQ)
    have hfull := hsmallCharge.mul htailL
    have hfull' : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallChargeFactor g ν w.1.1 *
            ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
              smallClockPrefactor g ν l w.1.1 *
                (smallInverseRatioUnit g E w.1 ^ (N + 1) *
                  ∑ q ∈ Finset.range (J - N),
                    mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                      (fastSlotAt g w.1.1 .shift trivial, w.2) *
                      (smallInverseRatio g E w.1) ^ q)) (z, pt) := by
      apply hfull.congr
      filter_upwards [] with w
      rfl
    simpa [smallBaseTailAt, hcharge] using hfull'
  · simpa [smallBaseTailAt, hcharge] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (0 : ℂ)) (z, pt))

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallBaseValueAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (κ : MixedSmallConstants g G) (ε ε' ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (pt : MixedCoefficientPoint S)
    (hE : z.2 ∈ E.domain)
    (hslots : ∀ t, ‖z.1 t‖ < κ.slot)
    (hprod : g.ratioUnit E z.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit E z.2‖)
    (hpt : pt ∈ smallCoefficientRoom G) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
        smallBaseValueAt g E ε ε' ν true p w.1 w.2) (z, pt) := by
  classical
  by_cases hcharge : ν ∈ smallChargeSet S
  · have ⟨hunit, hθ0, hθ1⟩ :=
      smallFinal_smallTheta_nonzero g E κ.cutoff z hprod hden hfloor κ.cutoff_pos
    have hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t ≠ 0 :=
      (mul_ne_zero_iff.mp hprod).2
    have hWfst : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
      analyticAt_fst
    have hpairfst : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (z, pt) := analyticAt_fst
    have hchargeSlots : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν w) z.1 := by
      by_cases hν0 : ν = 0
      · simpa [smallChargeFactor, hν0] using
          (analyticAt_const : AnalyticAt ℂ
            (fun _ : Fin (Fintype.card (FastSlotIndex g)) → ℂ => (1 : ℂ)) z.1)
      · simp only [smallChargeFactor, if_neg hν0]
        unfold fastSlotAt
        exact (analyticAt_pi_iff.mp analyticAt_id)
          ((fastSlotEquiv g) ⟨.charge, by simp [FastSlot.Valid]⟩)
    have hsmallChargeW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallChargeFactor g ν w.1) z := by
      have h := AnalyticAt.comp_of_eq
        (g := fun v : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallChargeFactor g ν v)
        (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1)
        (y := z.1) (x := z) hchargeSlots hWfst rfl
      simpa only [Function.comp_def] using h
    have hsmallCharge : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallChargeFactor g ν w.1.1) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallChargeFactor g ν w.1)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) hsmallChargeW hpairfst rfl
      simpa only [Function.comp_def] using h
    have htheta0 : AnalyticAt ℂ (fun w => smallTheta g 0 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have htheta1 : AnalyticAt ℂ (fun w => smallTheta g 1 w) z.1 := by
      unfold smallTheta
      apply Finset.analyticAt_fun_sum
      intro t ht
      exact analyticAt_const.mul ((analyticAt_pi_iff.mp analyticAt_id) t)
    have hlead1 : (g.leadingCoeff 1 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (g.leading_pos 1))
    have hclockDen : (g.leadingCoeff 1 : ℂ) * (1 + smallTheta g 1 z.1) ≠ 0 :=
      mul_ne_zero hlead1 hθ1
    have hleadInv0 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 0) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 0, by simp [FastSlot.Valid]⟩)
    have hleadInv1 : AnalyticAt ℂ
        (fun w => fastSlotAt g w (.leadInverse 1) (by simp [FastSlot.Valid])) z.1 := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp analyticAt_id)
        ((fastSlotEquiv g) ⟨.leadInverse 1, by simp [FastSlot.Valid]⟩)
    have hprefSlots (l : ℕ) : AnalyticAt ℂ
        (fun w : Fin (Fintype.card (FastSlotIndex g)) → ℂ =>
          smallClockPrefactor g ν l w) z.1 := by
      unfold smallClockPrefactor
      simp only [otherMixedClock]
      fun_prop (disch := assumption)
    have hprefW (l : ℕ) : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallClockPrefactor g ν l w.1) z := by
      have h := AnalyticAt.comp_of_eq
        (g := fun v : Fin (Fintype.card (FastSlotIndex g)) → ℂ => smallClockPrefactor g ν l v)
        (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1)
        (y := z.1) (x := z) (hprefSlots l) hWfst rfl
      simpa only [Function.comp_def] using h
    have hpref (l : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallClockPrefactor g ν l w.1.1) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallClockPrefactor g ν l w.1)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) (hprefW l) hpairfst rfl
      simpa only [Function.comp_def] using h
    have hratioUnitW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatioUnit g E w) z :=
      smallFinal_smallInverseRatioUnit_analyticAt g E z hE hunit hnum
    have hratioUnit : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatioUnit g E w.1) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatioUnit g E w)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) hratioUnitW hpairfst rfl
      simpa only [Function.comp_def] using h
    have hinverseW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatio g E w) z :=
      smallFinal_smallInverseRatio_analyticAt g E z hE hunit hnum
    have hinverse : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallInverseRatio g E w.1) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          smallInverseRatio g E w)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) hinverseW hpairfst rfl
      simpa only [Function.comp_def] using h
    have hshiftW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastSlotAt g w.1 .shift trivial) z :=
      (smallFinal_fastSlotAt_analyticAt g .shift trivial z.1).comp hWfst
    have hshiftSlot : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          fastSlotAt g w.1.1 .shift trivial) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastSlotAt g w.1 .shift trivial)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) hshiftW hpairfst rfl
      simpa only [Function.comp_def] using h
    have hshiftSmall : ‖fastSlotAt g z.1 .shift trivial‖ < (1 / 2 : ℝ) := by
      have hs : ‖fastSlotAt g z.1 .shift trivial‖ < κ.slot := by
        exact hslots (fastSlotEquiv g ⟨.shift, trivial⟩)
      have hsle : κ.slot ≤ (1 / 16 : ℝ) := κ.slot_le
      linarith
    have hpt' : pt ∈ mixedSmallCoefficientRoom G
        (64 * mixedContourBase (mixedRoomData S)) :=
      (smallFinal_smallCoefficientRoom_sub (G := G)) hpt
    have hroom : (fastSlotAt g z.1 .shift trivial, pt) ∈
        mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
      ⟨hshiftSmall, hpt'⟩
    have hpolyMap : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (smallInverseRatio g E w.1, (fastSlotAt g w.1.1 .shift trivial, w.2))) (z, pt) :=
      hinverse.prod (hshiftSlot.prod analyticAt_snd)
    have hpolyTerm (l : ℕ) : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
            (smallInverseRatio g E w.1, (fastSlotAt g w.1.1 .shift trivial, w.2))) (z, pt) := by
      have hbase := (I.charges.polynomial_analytic ν hν l (fastGevreyDegree ε' p))
        (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) hroom
      have h := AnalyticAt.comp_of_eq
        (g := fun w : ℂ × (ℂ × MixedCoefficientPoint S) =>
          mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p) w)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (smallInverseRatio g E w.1, (fastSlotAt g w.1.1 .shift trivial, w.2)))
        (y := (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)))
        (x := (z, pt)) hbase hpolyMap rfl
      simpa only [Function.comp_def] using h
    have hsum : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l w.1.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
                (smallInverseRatio g E w.1, (fastSlotAt g w.1.1 .shift trivial, w.2)))
        (z, pt) := by
      apply Finset.analyticAt_fun_sum
      intro l hl
      exact (hpref l).mul (hpolyTerm l)
    have hptOuter : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.2) (z, pt) := analyticAt_snd
    have hptCoeff : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.2.2.2.1) (z, pt) := by
      have hp1 : AnalyticAt ℂ (fun p : MixedCoefficientPoint S => p.2) pt := analyticAt_snd
      have hp2 : AnalyticAt ℂ
          (fun p : ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) => p.2)
          pt.2 := analyticAt_snd
      have hp3 : AnalyticAt ℂ (fun p : ℂ × ComplexSpace S.ordinaryDimension => p.1)
          pt.2.2 := analyticAt_fst
      have h1 := AnalyticAt.comp_of_eq hp1 hptOuter (y := pt) (x := (z, pt)) rfl
      have h2 := AnalyticAt.comp_of_eq hp2 h1 (y := pt.2) (x := (z, pt)) rfl
      have h3 := AnalyticAt.comp_of_eq hp3 h2 (y := pt.2.2) (x := (z, pt)) rfl
      simpa only [Function.comp_def] using h3
    have hpairfstCurrent : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (z, pt) := analyticAt_fst
    have hWfstCurrent : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) z :=
      analyticAt_fst
    have hslotVecCurrent : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1.1) (z, pt) := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1)
        (f := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.1) (y := z) (x := (z, pt)) hWfstCurrent hpairfstCurrent rfl
      simpa only [Function.comp_def] using h
    have hshiftSlotCurrent : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          fastSlotAt g w.1.1 .shift trivial) (z, pt) := by
      unfold fastSlotAt
      exact (analyticAt_pi_iff.mp hslotVecCurrent)
        ((fastSlotEquiv g) ⟨.shift, by simp [FastSlot.Valid]⟩)
    have hptOuterCurrent : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.2) (z, pt) := analyticAt_snd
    have hptCoeffCurrent : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          w.2.2.2.1) (z, pt) := by
      have hp1 : AnalyticAt ℂ (fun p : MixedCoefficientPoint S => p.2) pt := analyticAt_snd
      have hp2 : AnalyticAt ℂ
          (fun p : ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension) => p.2)
          pt.2 := analyticAt_snd
      have hp3 : AnalyticAt ℂ (fun p : ℂ × ComplexSpace S.ordinaryDimension => p.1)
          pt.2.2 := analyticAt_fst
      have h1 := AnalyticAt.comp_of_eq hp1 hptOuterCurrent (y := pt) (x := (z, pt)) rfl
      have h2 := AnalyticAt.comp_of_eq hp2 h1 (y := pt.2) (x := (z, pt)) rfl
      have h3 := AnalyticAt.comp_of_eq hp3 h2 (y := pt.2.2) (x := (z, pt)) rfl
      simpa only [Function.comp_def] using h3
    have hfree :
        letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
        letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
        AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallFreeTerm S ν (fastSlotAt g w.1.1 .shift trivial) w.2) (z, pt) := by
      by_cases hν0 : ν = 0
      · simp only [smallFreeTerm, if_pos hν0]
        by_cases hd : S.damped
        · have hfreeMul : AnalyticAt ℂ
              (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
                MixedCoefficientPoint S =>
                fastSlotAt g w.1.1 .shift trivial ^ mixedRateDenominator S *
                  w.2.2.2.1) (z, pt) := by
            have h := (hshiftSlotCurrent.pow (mixedRateDenominator S)).mul hptCoeffCurrent
            exact h.congr (by
              filter_upwards [] with w
              rfl)
          simpa [hd] using hfreeMul
        · simpa [hd] using hptCoeffCurrent
      · simpa [smallFreeTerm, hν0] using
          (analyticAt_const : AnalyticAt ℂ
            (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
              MixedCoefficientPoint S => (0 : ℂ)) (z, pt))
    have hbase : AnalyticAt ℂ
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          smallFreeTerm S ν (fastSlotAt g w.1.1 .shift trivial) w.2 +
            smallChargeFactor g ν w.1.1 *
              ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
                smallClockPrefactor g ν l w.1.1 *
                  mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
                    (smallInverseRatio g E w.1, (fastSlotAt g w.1.1 .shift trivial, w.2)))
        (z, pt) := hfree.add (hsmallCharge.mul hsum)
    simpa [smallBaseValueAt, hcharge] using hbase
  · simpa [smallBaseValueAt, hcharge] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (0 : ℂ)) (z, pt))

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallSlotShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) =>
        smallSlotShift g ν w.1 w.2) (v, z) := by
  classical
  have hclockPair : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) => w.1) (v, z) :=
    analyticAt_fst
  have hslotVec : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) => w.2) (v, z) :=
    analyticAt_snd
  have hclock0 : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) => w.1.1) (v, z) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun u : ℂ × ℂ => u.1) (f := fun w => w.1)
      (y := v) (x := (v, z)) analyticAt_fst hclockPair rfl
    simpa only [Function.comp_def] using h
  have hclock1 : AnalyticAt ℂ
      (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) => w.1.2) (v, z) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun u : ℂ × ℂ => u.2) (f := fun w => w.1)
      (y := v) (x := (v, z)) analyticAt_snd hclockPair rfl
    simpa only [Function.comp_def] using h
  have hslotCoord (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) => w.2 t) (v, z) :=
    (analyticAt_pi_iff.mp hslotVec) t
  have hfastAt (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) =>
          fastSlotAt g w.2 s hs) (v, z) := by
    unfold fastSlotAt
    exact (analyticAt_pi_iff.mp hslotVec) ((fastSlotEquiv g) ⟨s, hs⟩)
  rw [analyticAt_pi_iff]
  intro t
  generalize hs : ((fastSlotEquiv g).symm t).1 = s
  cases s with
  | charge =>
      simp [smallSlotShift, fastClockShift, otherMixedClock, hs]
      fun_prop (disch := assumption)
  | shift =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs]
      fun_prop (disch := assumption)
  | shiftNode l =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs]
      fun_prop (disch := assumption)
  | shiftOrdinary =>
      simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs]
      fun_prop (disch := assumption)
  | inverse =>
      simpa [smallSlotShift, fastSlotShift, hs] using hslotCoord t
  | thetaNode c l =>
      simpa [smallSlotShift, fastSlotShift, hs] using hslotCoord t
  | thetaOrdinary c =>
      fin_cases c <;>
        simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs] <;>
        fun_prop (disch := assumption)
  | leadInverse c =>
      simpa [smallSlotShift, fastSlotShift, hs] using hslotCoord t

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallBaseTailShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hOrd : y.2 ∈ Y.ordinaryDomain)
    (hslots : ∀ t, ‖y.1 t‖ < κ.slot)
    (hprod : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖)
    (hcoeff : fastCoefficientPoint Y y.2 ∈ smallCoefficientRoom G) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          smallBaseTailShift g Y ν N J q.1 q.2) (y, 0) := by
  classical
  have hE : y.2 ∈ (fastExtension D).domain := by
    have h := hOrd
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at h
    exact h.1.1.1
  let pt := fastCoefficientPoint Y y.2
  have htail := smallFinal_smallBaseTailAt_analyticAt G I g (fastExtension D) κ ν hν N J
    y pt hE hslots hprod hden hfloor hcoeff
  have hWproj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1) (y, 0) := analyticAt_fst
  have hslotW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) y := analyticAt_fst
  have hslotProj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1.1) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hslotW hWproj rfl
    simpa only [Function.comp_def] using h
  have hVproj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2) (y, 0) := analyticAt_snd
  have hclockV : AnalyticAt ℂ (fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.1) 0 :=
    analyticAt_fst
  have hclockProj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2.1) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.1)
      (f := fun q => q.2) (y := (0 : (ℂ × ℂ) × MixedCoefficientPoint S))
      (x := (y, 0)) hclockV hVproj rfl
    simpa only [Function.comp_def] using h
  have hargs : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => (q.2.1, q.1.1)) (y, 0) :=
    hclockProj.prod hslotProj
  have hslotShift : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          smallSlotShift g ν q.2.1 q.1.1) (y, 0) := by
    have hbase := smallFinal_smallSlotShift_analyticAt g ν 0 y.1
    have hcomp := AnalyticAt.comp_of_eq
      (g := fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) =>
        smallSlotShift g ν w.1 w.2)
      (f := fun q :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) => (q.2.1, q.1.1))
      (y := (0, y.1)) (x := (y, 0))
      hbase hargs rfl
    simpa only [Function.comp_def] using hcomp
  have hordW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2) y :=
    analyticAt_snd
  have hord : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1.2) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hordW hWproj rfl
    simpa only [Function.comp_def] using h
  have hpair : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          (smallSlotShift g ν q.2.1 q.1.1, q.1.2)) (y, 0) :=
    hslotShift.prod hord
  have hcoeffFast : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => fastCoefficientPoint Y q.1.2) (y, 0) := by
    have hfast := smallFinal_fastCoefficientPoint_analyticAt Y y.2 hOrd
    have hfastW : AnalyticAt ℂ
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastCoefficientPoint Y w.2) y := by
      have h := AnalyticAt.comp_of_eq
        (g := fun w : ComplexSpace n => fastCoefficientPoint Y w)
        (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2)
        (y := y.2) (x := y) hfast hordW rfl
      simpa only [Function.comp_def] using h
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastCoefficientPoint Y w.2)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hfastW hWproj rfl
    simpa only [Function.comp_def] using h
  have hVcoeff : AnalyticAt ℂ
      (fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.2) 0 := analyticAt_snd
  have hcoeffShift : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2.2) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.2)
      (f := fun q :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2)
      (y := (0 : (ℂ × ℂ) × MixedCoefficientPoint S))
      (x := (y, 0)) hVcoeff hVproj rfl
    simpa only [Function.comp_def] using h
  have hcoeffAt : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          fastCoefficientPoint Y q.1.2 + q.2.2) (y, 0) :=
    hcoeffFast.add hcoeffShift
  have hmap : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          ((smallSlotShift g ν q.2.1 q.1.1, q.1.2),
            fastCoefficientPoint Y q.1.2 + q.2.2)) (y, 0) :=
    hpair.prod hcoeffAt
  have hshift0 : smallSlotShift g ν 0 y.1 = y.1 := by
    funext t
    generalize hs : ((fastSlotEquiv g).symm t).1 = s
    cases s <;> simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs]
  have hzero : ((smallSlotShift g ν 0 y.1, y.2),
      fastCoefficientPoint Y y.2 + (0 : MixedCoefficientPoint S)) =
      (y, pt) := by
    simp [pt, hshift0]
  have hcomp := AnalyticAt.comp_of_eq htail hmap hzero
  simpa [smallBaseTailShift, pt, Function.comp_def] using hcomp

set_option maxHeartbeats 1000000 in
private theorem smallFinal_smallBaseValueShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (κ : MixedSmallConstants g G) (ε ε' ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hOrd : y.2 ∈ Y.ordinaryDomain)
    (hslots : ∀ t, ‖y.1 t‖ < κ.slot)
    (hprod : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖)
    (hcoeff : fastCoefficientPoint Y y.2 ∈ smallCoefficientRoom G) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          smallValueShift g Y ε ε' ν true p q.1 q.2) (y, 0) := by
  classical
  have hOrdParts := hOrd
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hOrdParts
  have hE : y.2 ∈ (fastExtension D).domain := hOrdParts.1.1.1
  let pt := fastCoefficientPoint Y y.2
  have hbase := smallFinal_smallBaseValueAt_analyticAt G I g (fastExtension D) κ ε ε' ν hν p
    y pt hE hslots hprod hden hfloor hcoeff
  have hWproj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1) (y, 0) := analyticAt_fst
  have hslotW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1) y :=
    analyticAt_fst
  have hslotProj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1.1) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.1)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hslotW hWproj rfl
    simpa only [Function.comp_def] using h
  have hVproj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2) (y, 0) := analyticAt_snd
  have hclockV : AnalyticAt ℂ
      (fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.1) 0 := analyticAt_fst
  have hclockProj : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2.1) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.1)
      (f := fun q :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2)
      (y := (0 : (ℂ × ℂ) × MixedCoefficientPoint S))
      (x := (y, 0)) hclockV hVproj rfl
    simpa only [Function.comp_def] using h
  have hargs : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => (q.2.1, q.1.1)) (y, 0) :=
    hclockProj.prod hslotProj
  have hslotShift : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          smallSlotShift g ν q.2.1 q.1.1) (y, 0) := by
    have hbaseSlot := smallFinal_smallSlotShift_analyticAt g ν 0 y.1
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (ℂ × ℂ) × (Fin (Fintype.card (FastSlotIndex g)) → ℂ) =>
        smallSlotShift g ν w.1 w.2)
      (f := fun q :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) => (q.2.1, q.1.1))
      (y := (0, y.1)) (x := (y, 0)) hbaseSlot hargs rfl
    simpa only [Function.comp_def] using h
  have hordW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2) y :=
    analyticAt_snd
  have hord : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.1.2) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hordW hWproj rfl
    simpa only [Function.comp_def] using h
  have hpair : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          (smallSlotShift g ν q.2.1 q.1.1, q.1.2)) (y, 0) :=
    hslotShift.prod hord
  have hfast := smallFinal_fastCoefficientPoint_analyticAt Y y.2 hOrd
  have hfastW : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastCoefficientPoint Y w.2) y := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : ComplexSpace n => fastCoefficientPoint Y w)
      (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2)
      (y := y.2) (x := y) hfast hordW rfl
    simpa only [Function.comp_def] using h
  have hcoeffFast : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => fastCoefficientPoint Y q.1.2) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastCoefficientPoint Y w.2)
      (f := fun q => q.1) (y := y) (x := (y, 0)) hfastW hWproj rfl
    simpa only [Function.comp_def] using h
  have hVcoeff : AnalyticAt ℂ
      (fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.2) 0 := analyticAt_snd
  have hcoeffShift : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2.2) (y, 0) := by
    have h := AnalyticAt.comp_of_eq
      (g := fun v : ((ℂ × ℂ) × MixedCoefficientPoint S) => v.2)
      (f := fun q :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) => q.2)
      (y := (0 : (ℂ × ℂ) × MixedCoefficientPoint S))
      (x := (y, 0)) hVcoeff hVproj rfl
    simpa only [Function.comp_def] using h
  have hcoeffAt : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          fastCoefficientPoint Y q.1.2 + q.2.2) (y, 0) :=
    hcoeffFast.add hcoeffShift
  have hmap : AnalyticAt ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
          ((smallSlotShift g ν q.2.1 q.1.1, q.1.2),
            fastCoefficientPoint Y q.1.2 + q.2.2)) (y, 0) :=
    hpair.prod hcoeffAt
  have hshift0 : smallSlotShift g ν 0 y.1 = y.1 := by
    funext t
    generalize hs : ((fastSlotEquiv g).symm t).1 = s
    cases s <;> simp [smallSlotShift, fastSlotShift, fastClockShift, otherMixedClock, hs]
  have hzero : ((smallSlotShift g ν 0 y.1, y.2),
      fastCoefficientPoint Y y.2 + (0 : MixedCoefficientPoint S)) =
      (y, pt) := by
    simp [pt, hshift0]
  have hcomp := AnalyticAt.comp_of_eq hbase hmap hzero
  simpa [smallValueShift, Function.comp_def] using hcomp

private theorem smallFinal_smallValueJet_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (word : List (Fin a)) (ε ε' ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hJoint :
      letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
      letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
      AnalyticAt ℂ
        (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
            smallValueShift g Y ε ε' ν true p q.1 q.2) (y, 0)) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ (fun w => smallValue g Y word ε ε' ν true p w) y := by
  classical
  obtain ⟨r, hr, hF⟩ := hJoint.exists_ball_analyticOnNhd
  let U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      (((ℂ × ℂ) × MixedCoefficientPoint S))) := Metric.ball (y, 0) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hjet := analyticOnNhd_mixedOutputJet_param C word hU hF
  have hjetAt : AnalyticAt ℂ
      (fun q => mixedOutputJet C (fun v => smallValueShift g Y ε ε' ν true p q.1 v) word q.2)
      (y, 0) := hjet (y, 0) (Metric.mem_ball_self hr)
  have hmap : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (w, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) y := by
    exact analyticAt_id.prod analyticAt_const
  have hcomp := AnalyticAt.comp_of_eq
    (g := fun q :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        mixedOutputJet C (fun v => smallValueShift g Y ε ε' ν true p q.1 v) word q.2)
    (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      (w, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
    (y := (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) (x := y) hjetAt hmap rfl
  simpa [smallValue, Function.comp_def] using hcomp

private theorem smallFinal_smallBaseTailJet_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (word : List (Fin a)) (ν : ℝ) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hJoint :
      letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
      letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
      AnalyticAt ℂ
        (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          (((ℂ × ℂ) × MixedCoefficientPoint S)) =>
            smallBaseTailShift g Y ν N J q.1 q.2) (y, 0)) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticAt ℂ
      (fun w => mixedOutputJet C (smallBaseTailShift g Y ν N J w) word 0) y := by
  classical
  obtain ⟨r, hr, hF⟩ := hJoint.exists_ball_analyticOnNhd
  let U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      (((ℂ × ℂ) × MixedCoefficientPoint S))) := Metric.ball (y, 0) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hjet := analyticOnNhd_mixedOutputJet_param C word hU hF
  have hjetAt : AnalyticAt ℂ
      (fun q => mixedOutputJet C (fun v => smallBaseTailShift g Y ν N J q.1 v) word q.2)
      (y, 0) := hjet (y, 0) (Metric.mem_ball_self hr)
  have hmap : AnalyticAt ℂ
      (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (w, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) y := by
    exact analyticAt_id.prod analyticAt_const
  have hcomp := AnalyticAt.comp_of_eq
    (g := fun q :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        mixedOutputJet C (fun v => smallBaseTailShift g Y ν N J q.1 v) word q.2)
    (f := fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      (w, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
    (y := (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) (x := y) hjetAt hmap rfl
  simpa only [Function.comp_def] using hcomp

private theorem smallValue_finalBin_diff_of_analytic
    {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A (fastExtension D))
    (word : List (Fin a)) (ε ε' ν : ℝ) (p q : ℤ) (N J : ℕ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hJ : fastGevreyDegree ε' p = J) (hN : fastGevreyDegree ε' q = N) (hNJ : N ≤ J)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (hP : AnalyticOnNhd ℂ (smallValueShift g Y ε ε' ν true p y) U)
    (hQ : AnalyticOnNhd ℂ (smallValueShift g Y ε ε' ν true q y) U)
    (hTail : AnalyticOnNhd ℂ (smallBaseTailShift g Y ν N J y) U) (h0 : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ U) :
    smallValue g Y word ε ε' ν true p y - smallValue g Y word ε ε' ν true q y =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
        mixedOutputJet C (smallBaseTailShift g Y ν N J y) word 0 := by
  let c := y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1)
  let f := fun v => smallValueShift g Y ε ε' ν true p y v -
    smallValueShift g Y ε ε' ν true q y v
  let h := smallBaseTailShift g Y ν N J y
  have hpoint : ∀ v, f v = c * h v := by
    intro v
    exact smallValueShift_finalBin_diff g Y ε ε' ν p q N J y v hJ hN hNJ
  have hfun : f = fun v => c * h v := funext hpoint
  have hsub := smallFinal_mixedOutputJet_sub (C := C) hU hP hQ word 0 h0
  have hmul := smallFinal_mixedOutputJet_const_mul (C := C) hU hTail c word 0 h0
  calc
    smallValue g Y word ε ε' ν true p y - smallValue g Y word ε ε' ν true q y =
        mixedOutputJet C (fun v => smallValueShift g Y ε ε' ν true p y v -
          smallValueShift g Y ε ε' ν true q y v) word 0 := hsub.symm
    _ = mixedOutputJet C (fun v => c * h v) word 0 := by
      exact congrArg (fun F => mixedOutputJet C F word 0) hfun
    _ = c * mixedOutputJet C h word 0 := hmul

private theorem fastGevreyDegree_finalBin_ge {j limit : ℕ} (α : Space j) (ε Kf : ℝ)
    (hε : 0 < ε) (hKf : 0 < Kf) (β : ℕ)
    (hβ : (β : ℝ) + 1 ≤ Kf * (1 + ∑ l : Fin j,
      if l.val < limit then |α l| else 0)) (p : ℤ)
    (hp : fastFinalBin ε Kf limit α ≤ p) :
    β ≤ fastGevreyDegree ε p := by
  let T : ℝ := 1 + ∑ l : Fin j, if l.val < limit then |α l| else 0
  let X : ℝ := Kf * T / ε
  let q : ℤ := ⌈Real.logb 2 X⌉
  have hT : 1 ≤ T := by
    dsimp [T]
    have : 0 ≤ ∑ l : Fin j, if l.val < limit then |α l| else 0 := by positivity
    linarith
  have hX : 0 < X := by
    dsimp [X]
    exact div_pos (mul_pos hKf (by linarith)) hε
  have hlog : Real.logb 2 X ≤ (q : ℝ) := by
    dsimp [q]
    exact_mod_cast (Int.le_ceil (Real.logb 2 X))
  have hpow : X ≤ (2 : ℝ) ^ q := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hX).mp hlog
    simpa only [Real.rpow_intCast] using h
  have hscale : Kf * T ≤ ε * (2 : ℝ) ^ q := by
    calc
      Kf * T = (Kf * T / ε) * ε := by field_simp [ne_of_gt hε]
      _ ≤ (2 : ℝ) ^ q * ε := mul_le_mul_of_nonneg_right hpow hε.le
      _ = ε * (2 : ℝ) ^ q := by ring
  have hq : fastFinalBin ε Kf limit α = q + 1 := by
    simp [fastFinalBin, q, X, T]
  have hfinal : Kf * T ≤ ε * (2 : ℝ) ^ fastFinalBin ε Kf limit α := by
    rw [hq]
    calc
      Kf * T ≤ ε * (2 : ℝ) ^ q := hscale
      _ ≤ ε * (2 : ℝ) ^ (q + 1) :=
        mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hε.le
  have hβ' : (β : ℝ) ≤ Kf * T := by
    dsimp [T] at hβ ⊢
    linarith
  have hreal : (β : ℝ) ≤ ε * (2 : ℝ) ^ fastFinalBin ε Kf limit α := hβ'.trans hfinal
  have hpow_mono : (2 : ℝ) ^ fastFinalBin ε Kf limit α ≤ (2 : ℝ) ^ p :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  exact Nat.le_floor (hreal.trans (mul_le_mul_of_nonneg_left hpow_mono hε.le))

/-- From the first band without bins on, the far bins of a label agree with the label's bin. Source: `08-mixed.tex:1138–1183,1366–1408`. -/
private theorem smallFinal_fastGevreyDegree_mono {ε : ℝ} (hε : 0 ≤ ε)
    {q p : ℤ} (hpq : q ≤ p) :
    fastGevreyDegree ε q ≤ fastGevreyDegree ε p := by
  unfold fastGevreyDegree
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpq) hε

private theorem smallFinal_jointSlice_analyticOnNhd {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x : X) (r : ℝ) (hr : 0 < r)
    {f : X × V → ℂ}
    (hf :
      letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
      letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
      AnalyticOnNhd ℂ f (Metric.ball (x, (0 : V)) r)) :
    letI : NormedAddCommGroup ℂ := NonUnitalNormedRing.toNormedAddCommGroup (α := ℂ)
    letI : NormedSpace ℂ ℂ := NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := ℂ)
    AnalyticOnNhd ℂ (fun v => f (x, v)) (Metric.ball (0 : V) r) := by
  intro v hv
  have hmem : (x, v) ∈ Metric.ball (x, (0 : V)) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    simpa [Prod.norm_def, dist_eq_norm] using hv
  have hAt := hf (x, v) hmem
  have hmap : AnalyticAt ℂ (fun v : V => (x, v)) v :=
    analyticAt_const.prod analyticAt_id
  have hcomp := hAt.comp hmap
  simpa only [Function.comp_def] using hcomp

private theorem smallFinal_smallValueDiff_factor_at_room
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν)
    (ε ε' : ℝ) (p q : ℤ) (hpq : q ≤ p)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hOrd : y.2 ∈ (fastChartData A).ordinaryDomain)
    (hslots : ∀ t, ‖y.1 t‖ < κ.slot)
    (hprod : g.ratioUnit (fastExtension D) y.2 *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t) ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0)
    (hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖)
    (hcoeff : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G) :
    smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y -
      smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true q y =
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^
        (fastGevreyDegree κ.gevrey q + 1) *
        mixedOutputJet C
          (smallBaseTailShift g (fastChartData A) ν
            (fastGevreyDegree κ.gevrey q) (fastGevreyDegree κ.gevrey p) y) word 0 := by
  let N := fastGevreyDegree κ.gevrey q
  let J := fastGevreyDegree κ.gevrey p
  have hN : fastGevreyDegree κ.gevrey q = N := rfl
  have hJ : fastGevreyDegree κ.gevrey p = J := rfl
  have hNJ : N ≤ J := smallFinal_fastGevreyDegree_mono κ.gevrey_pos.le hpq
  have hPjoint := smallFinal_smallBaseValueShift_analyticAt G I g
    (fastChartData A) κ κ.cutoff κ.gevrey ν hν p y hOrd hslots hprod hden hfloor hcoeff
  have hQjoint := smallFinal_smallBaseValueShift_analyticAt G I g
    (fastChartData A) κ κ.cutoff κ.gevrey ν hν q y hOrd hslots hprod hden hfloor hcoeff
  have hTjoint := smallFinal_smallBaseTailShift_analyticAt G I g
    (fastChartData A) κ ν hν N J y hOrd hslots hprod hden hfloor hcoeff
  obtain ⟨rP, hrP, hPball⟩ := hPjoint.exists_ball_analyticOnNhd
  obtain ⟨rQ, hrQ, hQball⟩ := hQjoint.exists_ball_analyticOnNhd
  obtain ⟨rT, hrT, hTball⟩ := hTjoint.exists_ball_analyticOnNhd
  let r := min rP (min rQ rT)
  have hr : 0 < r := by dsimp [r]; positivity
  let U : Set (((ℂ × ℂ) × MixedCoefficientPoint S)) := Metric.ball 0 r
  have hU : IsOpen U := Metric.isOpen_ball
  have hrleP : r ≤ rP := by dsimp [r]; exact min_le_left _ _
  have hrleQ : r ≤ rQ := by dsimp [r]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrleT : r ≤ rT := by dsimp [r]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hsliceP := smallFinal_jointSlice_analyticOnNhd y rP hrP hPball
  have hsliceQ := smallFinal_jointSlice_analyticOnNhd y rQ hrQ hQball
  have hsliceT := smallFinal_jointSlice_analyticOnNhd y rT hrT hTball
  have hsubP : Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r ⊆
      Metric.ball 0 rP := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    exact hv.trans_le hrleP
  have hsubQ : Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r ⊆
      Metric.ball 0 rQ := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    exact hv.trans_le hrleQ
  have hsubT : Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) r ⊆
      Metric.ball 0 rT := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    exact hv.trans_le hrleT
  have hP : AnalyticOnNhd ℂ (smallValueShift g (fastChartData A)
      κ.cutoff κ.gevrey ν true p y) U :=
    AnalyticOnNhd.mono hsliceP hsubP
  have hQ : AnalyticOnNhd ℂ (smallValueShift g (fastChartData A)
      κ.cutoff κ.gevrey ν true q y) U :=
    AnalyticOnNhd.mono hsliceQ hsubQ
  have hT : AnalyticOnNhd ℂ (smallBaseTailShift g (fastChartData A) ν N J y) U :=
    AnalyticOnNhd.mono hsliceT hsubT
  have h0 : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ U :=
    Metric.mem_ball_self hr
  have hEq := smallValue_finalBin_diff_of_analytic g (fastChartData A) word
    κ.cutoff κ.gevrey ν p q N J y hJ hN hNJ hU hP hQ hT h0
  simpa [N, J] using hEq

private theorem smallFinal_flagFirstIndex_eq_of_firstNonzero {m : ℕ}
    (v : Space m) (r : Fin m)
    (hbefore : ∀ l : Fin m, l < r → v l = 0) (hne : v r ≠ 0) :
    flagFirstIndex v = r.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, v ⟨l, hl⟩ ≠ 0 :=
    ⟨r.val, r.isLt, hne⟩
  unfold flagFirstIndex
  rw [dif_pos hex]
  apply Nat.le_antisymm
  · exact Nat.find_min' hex ⟨r.isLt, hne⟩
  · obtain ⟨hnlt, hnne⟩ := Nat.find_spec hex
    by_contra hnot
    have hlt : Nat.find hex < r.val := by omega
    exact hnne (hbefore ⟨Nat.find hex, hnlt⟩ (Fin.mk_lt_mk.mpr hlt))

theorem smallPreChart_final_agree {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j),
      g.retirementNode.val + 1 ≤ j →
        ∀ (p : ℤ),
          fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α ≤ p →
            ∀
              x ∈
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                          p))).extractDomain
                  j,
              x ∈
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (smallValue_analytic_wide G g I κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1)
                              α)))).extractDomain
                    j →
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)
                        (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν true p)
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            p))).extract
                    j hj α x =
                  ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true
                          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                        (AnalyticOnNhd.mono
                          (smallValue_analytic_wide G g I κ word ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α))
                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν true
                            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α)))).extract
                    j hj α x := by
    intro ν hν j hj α hjRet p hp x hxP hxQ
    by_cases hνS : ν ∈ smallChargeSet S
    swap
    · exact smallPreChart_final_agree_off g G I κ word ν hν hνS j hj α hjRet p hp x hxP hxQ
    classical
    let qbin := fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) α
    let P := smallStagePres G g I κ word ν hν true p
    let Q := smallStagePres G g I κ word ν hν true qbin
    have hxP' : x ∈ P.extractDomain j := by
      exact hxP
    have hPdomain : complexOrdinaryPart x ∈ P.ordinaryDomain ∧
        P.pointAt j x ∈ P.room := by
      simpa [FlagPresentation.extractDomain] using hxP'
    let y := P.pointAt j x
    have hyRoom : y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
      change y ∈ P.room
      simpa [y, P, smallStagePres] using hPdomain.2
    rcases smallFinal_smallRoom_parts G g (fastChartData A) κ.cutoff κ.slot ν p y hyRoom with
      ⟨hOrd, hcoeff, hslots, hprod, hden, hfloor⟩
    let inv := (fastPoleRatio g (fastExtension D)).inverseSlot
    have hInvExp : P.exponent inv = F.coefficient g.ratioNode := by
      have hbase : (smallBasePres g (fastChartData A) ν hν).exponent inv =
          F.coefficient g.ratioNode := by
        change smallSlotExponent g ν ((fastSlotEquiv g).symm inv).1 =
          F.coefficient g.ratioNode
        let invFast : FastSlotIndex g := ⟨.inverse, by simp [FastSlot.Valid]⟩
        have hinv : inv = fastSlotEquiv g invFast := by rfl
        have hsInv : ((fastSlotEquiv g).symm inv).1 = FastSlot.inverse := by
          rw [hinv, Equiv.symm_apply_apply]
        rw [hsInv]
        simp [smallSlotExponent, fastSlotExponent]
      change (smallBasePres g (fastChartData A) ν hν).exponent inv =
        F.coefficient g.ratioNode
      exact hbase
    have hInvFirst : flagFirstIndex (P.exponent inv) = g.retirementNode.val := by
      rw [hInvExp]
      exact smallFinal_flagFirstIndex_eq_of_firstNonzero (F.coefficient g.ratioNode)
        g.retirementNode g.retirement_before (ne_of_gt g.retirement_pos)
    have hEarly : P.Early j inv := by
      change flagFirstIndex (P.exponent inv) < j
      rw [hInvFirst]
      omega
    have hInvZero : y.1 inv = 0 := by
      change (if P.Early j inv then 0 else P.argument inv x) = 0
      simp [hEarly]
    let N := fastGevreyDegree κ.gevrey qbin
    let J := fastGevreyDegree κ.gevrey p
    let f : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun w => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p w -
        smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true qbin w
    let H : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
      fun w => mixedOutputJet C
        (smallBaseTailShift g (fastChartData A) ν N J w) word 0
    have hPjoint := smallFinal_smallBaseValueShift_analyticAt G I g
      (fastChartData A) κ κ.cutoff κ.gevrey ν hν p y hOrd hslots hprod hden hfloor hcoeff
    have hQjoint := smallFinal_smallBaseValueShift_analyticAt G I g
      (fastChartData A) κ κ.cutoff κ.gevrey ν hν qbin y hOrd hslots hprod hden hfloor hcoeff
    have hTjoint := smallFinal_smallBaseTailShift_analyticAt G I g
      (fastChartData A) κ ν hν N J y hOrd hslots hprod hden hfloor hcoeff
    have hPjet := smallFinal_smallValueJet_analyticAt g (fastChartData A) word
      κ.cutoff κ.gevrey ν p y hPjoint
    have hQjet := smallFinal_smallValueJet_analyticAt g (fastChartData A) word
      κ.cutoff κ.gevrey ν qbin y hQjoint
    have hH := smallFinal_smallBaseTailJet_analyticAt g (fastChartData A) word ν N J y hTjoint
    have hf : AnalyticAt ℂ f y := by
      change AnalyticAt ℂ
        (fun w => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p w -
          smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true qbin w) y
      exact hPjet.sub hQjet
    have hHAt : AnalyticAt ℂ H y := by
      change AnalyticAt ℂ
        (fun w => mixedOutputJet C (smallBaseTailShift g (fastChartData A) ν N J w) word 0) y
      exact hH
    have hroomOpen := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
    have hroomEvent : smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p ∈ 𝓝 y :=
      hroomOpen.mem_nhds hyRoom
    have hfactor : f =ᶠ[𝓝 y] fun w =>
        w.1 inv ^ (N + 1) * H w := by
      filter_upwards [hroomEvent] with w hw
      rcases smallFinal_smallRoom_parts G g (fastChartData A) κ.cutoff κ.slot ν p w hw with
        ⟨hwOrd, hwcoeff, hwslots, hwprod, hwden, hwfloor⟩
      have hpoint := smallFinal_smallValueDiff_factor_at_room g G I κ word
        ν hν κ.cutoff κ.gevrey p qbin hp w hwOrd
        hwslots hwprod hwden hwfloor hwcoeff
      simpa [f, H, N, J, qbin] using hpoint
    have hmatches : P.Matches j hj α = Q.Matches j hj α := by
      rfl
    have hPpoint : P.pointAt j x = y := rfl
    have hQpoint : Q.pointAt j x = y := rfl
    change P.extract j hj α x = Q.extract j hj α x
    unfold FlagPresentation.extract
    apply finsum_congr
    intro β
    by_cases hm : P.Matches j hj α β
    · have hmQ : Q.Matches j hj α β := hmatches ▸ hm
      have hBaseMatch : (smallBasePres g (fastChartData A) ν hν).Matches j hj α β := by
        exact hm
      have hdom := κ.final_dominates ν hν j hj α β hνS hjRet hBaseMatch
      have hβdegree := fastGevreyDegree_finalBin_ge
        (limit := g.retirementNode.val + 1) α κ.gevrey κ.finalConstant
        κ.gevrey_pos κ.finalConstant_pos (β inv) hdom qbin le_rfl
      have hβlt : β inv < N + 1 := by
        have hβle : β inv ≤ N := by simpa [N] using hβdegree
        omega
      have hvanish := smallFinalTaylorCoeff_factor_zero inv (N + 1) hHAt hf
        hfactor hInvZero β hβlt
      have hsub := smallFinal_smallTaylorCoeff_sub hPjet hQjet β
      have hzeroTaylor : smallTaylorCoeff f y β = 0 := hvanish
      have hzeroSub : smallTaylorCoeff
          (fun w => smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p w -
            smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true qbin w) y β = 0 := by
        simpa [f] using hzeroTaylor
      rw [hsub] at hzeroSub
      have hcoefValEq : smallTaylorCoeff
          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β =
        smallTaylorCoeff
          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true qbin) y β :=
        sub_eq_zero.mp hzeroSub
      have hcoefEq : smallTaylorCoeff P.value (P.pointAt j x) β =
          smallTaylorCoeff Q.value (Q.pointAt j x) β := by
        change smallTaylorCoeff
          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) y β =
        smallTaylorCoeff
          (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true qbin) y β
        exact hcoefValEq
      have hshiftEq : ∏ t, P.shifted j t x ^ β t =
          ∏ t, Q.shifted j t x ^ β t := by
        apply Finset.prod_congr rfl
        intro t ht
        rfl
      simp only [if_pos hm, if_pos hmQ]
      rw [hcoefEq, hshiftEq]
    · have hmQ : ¬ Q.Matches j hj α β := by
        intro hq
        apply hm
        exact hmatches.symm ▸ hq
      simp [hm, hmQ]

end Hilbert16.MixedLayers
