import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
/-! # Scale identities and rate bounds of controlled real columns -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem sweepColumn_flagScaleVector_eq (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let step := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (step^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dite_eq_left hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dite_eq_right hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (step^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                exact hzero (F.triangular i j hji)
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

/-- On a controlled real column the complex flag scales at the input are the real reference scales. -/
theorem SweepColumnControlled.flagScale_eq {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {O : Set ℝ} {T : SweepColumn F n} (hT : SweepColumnControlled E box M pw εm O T)
    {u : ℝ} (hu : u ∈ O) (i : Fin m) :
    flagScales E (T.input u) i = (Real.exp (T.path.referenceLog i u) : ℂ) := by
  have hstart : T.path.start < u := lt_of_le_of_lt T.geometry.path_start (hT.after u hu)
  have hord : complexOrdinaryPart (T.input u) = T.value u := by
    funext j
    simp [complexOrdinaryPart, SweepColumn.input]
  have hfreeP : complexFreePart (T.input u) = fun l => Complex.exp (T.path.freeLog (u : ℂ) l) := by
    funext j
    simp [complexFreePart, SweepColumn.input]
  unfold flagScales
  rw [hord, hfreeP]
  have h := sweepColumn_flagScaleVector_eq F (E.background (T.value u))
    (fun l => Complex.exp (T.path.freeLog (u : ℂ) l)) (fun i => (Real.exp (T.path.referenceLog i u) : ℂ))
    (fun l => by
      have hlog : T.path.freeLog (u : ℂ) l = (T.path.referenceLog (F.freeNode l) u : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]
          exact (T.path.free_agreement l u hstart).symm
        · rw [Complex.ofReal_im]
          exact T.path.freeLog_real u hstart l
      rw [hlog, Complex.ofReal_exp])
    (fun i hi => by
      rw [T.path.dependent_agreement i u hstart hi, hT.background u hu i, Complex.ofReal_exp]
      congr 1
      push_cast
      rfl)
  exact congrFun h i

/-- On a controlled real column the ratio unit is the positive real exponential of the reference backgrounds. -/
theorem SweepColumnControlled.ratioUnit_pos {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {O : Set ℝ} {T : SweepColumn F n} (hT : SweepColumnControlled E box M pw εm O T)
    {u : ℝ} (hu : u ∈ O) :
    (g.ratioUnit E (T.value u)).im = 0 ∧ 0 < (g.ratioUnit E (T.value u)).re := by
  have hB (l : Fin m) : E.background (T.value u) l = (T.path.referenceBackground u l : ℂ) := hT.background u hu l
  have hc1 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hc0 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  set c : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
  have hc : 0 < c := div_pos hc1 hc0
  unfold MixedUnbalancedGeometry.ratioUnit
  have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
  rw [hother, hB (g.leadingNode 0), hB (g.leadingNode 1), hB g.ratioNode]
  have hdiff : ((T.path.referenceBackground u (g.leadingNode 0) -
      T.path.referenceBackground u (g.leadingNode 1) -
      T.path.referenceBackground u g.ratioNode : ℝ) : ℂ) =
      (T.path.referenceBackground u (g.leadingNode 0) : ℂ) -
      (T.path.referenceBackground u (g.leadingNode 1) : ℂ) -
      (T.path.referenceBackground u g.ratioNode : ℂ) := by
    simp [Complex.ofReal_sub]
  rw [← hdiff, ← Complex.ofReal_exp]
  constructor
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul]
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hc (Real.exp_pos _)

/-- On a controlled real column each reference rate is positive and at most the logarithmic majorant. -/
theorem SweepColumnControlled.rate_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {O : Set ℝ} {T : SweepColumn F n} (hT : SweepColumnControlled E box M pw εm O T)
    (hm : 0 < m) {u : ℝ} (hu : u ∈ O) (i : Fin m) :
    0 < T.path.rate i u ∧
      T.path.rate i u ≤ T.geometry.constant * T.path.referenceLog i u *
        (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hT.after u hu
  have hnode : (T.geometry.room true i).start < u := by
    rw [T.geometry.common_start]
    exact hT.after u hu
  exact ⟨T.geometry.rates_positive true i u hnode,
    (T.geometry.real_rate_bounds true ⟨0, hm⟩ i u hroom).2⟩

/-- On a controlled real column the second derivative of a reference logarithm is at most `εm` times the square of
its rate. -/
theorem SweepColumnControlled.rate_second_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {O : Set ℝ} {T : SweepColumn F n} (hT : SweepColumnControlled E box M pw εm O T)
    (hm : 0 < m) {u : ℝ} (hu : u ∈ O) (i : Fin m) :
    |deriv (T.path.rate i) u| ≤ εm.value u * (T.path.rate i u) ^ 2 := by
  have hroom : (T.geometry.room true ⟨0, hm⟩).start < u := by
    rw [T.geometry.common_start]
    exact hT.after u hu
  exact (T.geometry.second_rate_small true ⟨0, hm⟩ i u hroom).trans
    (mul_le_mul_of_nonneg_right (hT.error u (hT.after u hu).le) (sq_nonneg _))

/-- Each ordinary coordinate is twice continuously differentiable along the real column on the window. -/
theorem SweepColumnControlled.coord_contDiffAt {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {O : Set ℝ} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : SweepColumn F n}
    (hT : SweepColumnControlled E box M pw εm O T) {v : ℝ}
    (hvO : v ∈ O) (i : Fin n) :
    ContDiffAt ℝ 2 (fun w : ℝ => T.value w i) v := by
  have h : ContDiffAt ℝ 2 (fun w => T.reference w i) v := contDiffAt_pi.mp (hT.smooth v hvO) i
  exact (Complex.ofRealCLM.contDiff.contDiffAt).comp v h

/-- Each ordinary coordinate and its derivative are differentiable along the real column on the window. -/
theorem SweepColumnControlled.coord_diff {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {O : Set ℝ} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : SweepColumn F n}
    (hT : SweepColumnControlled E box M pw εm O T) {v : ℝ}
    (hvO : v ∈ O) (i : Fin n) :
    DifferentiableAt ℝ (fun w : ℝ => T.value w i) v ∧
      DifferentiableAt ℝ (deriv (fun w : ℝ => T.value w i)) v :=
  ⟨(SweepColumnControlled.coord_contDiffAt hT hvO i).differentiableAt (by norm_num),
    ((SweepColumnControlled.coord_contDiffAt hT hvO i).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)⟩

/-- The ordinary point is twice continuously differentiable along the real column on the window. -/
theorem SweepColumnControlled.value_contDiffAt {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {O : Set ℝ} {M : ℝ} {pw : ℕ}
    {εm : VanishingModulus} {T : SweepColumn F n}
    (hT : SweepColumnControlled E box M pw εm O T) {v : ℝ} (hvO : v ∈ O) :
    ContDiffAt ℝ 2 (fun w : ℝ => T.value w) v :=
  contDiffAt_pi.mpr fun i => SweepColumnControlled.coord_contDiffAt hT hvO i

/-- The ordinary velocity and acceleration along the real column are at most `|M|` in sup norm. -/
theorem SweepColumnControlled.speed_le {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {O : Set ℝ} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : SweepColumn F n} (hT : SweepColumnControlled E box M pw εm O T) {u : ℝ}
    (huO : u ∈ O) :
    ‖deriv (fun v : ℝ => T.value v) u‖ ≤ |M| ∧
      ‖deriv (deriv (fun v : ℝ => T.value v)) u‖ ≤ |M| := by
  have hdiff (v : ℝ) (hv : v ∈ O) (i : Fin n) :
      DifferentiableAt ℝ (fun w : ℝ => T.value w i) v :=
    (SweepColumnControlled.coord_diff hT hv i).1
  have hfirst : deriv (fun v : ℝ => T.value v) u =
      fun i => deriv (fun w : ℝ => T.value w i) u := by
    rw [deriv_pi (fun i => hdiff u huO i)]
  have hfirstFun : deriv (fun v : ℝ => T.value v) =ᶠ[𝓝 u]
      fun v => fun i => deriv (fun w : ℝ => T.value w i) v := by
    filter_upwards [hT.window_open.mem_nhds huO] with v hv
    rw [deriv_pi (fun i => hdiff v hv i)]
  refine ⟨?_, ?_⟩
  · rw [hfirst, pi_norm_le_iff_of_nonneg (abs_nonneg M)]
    intro i
    exact (hT.jets u huO i).1
  · rw [hfirstFun.deriv_eq, deriv_pi (fun i => (SweepColumnControlled.coord_diff hT huO i).2)]
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg M)]
    intro i
    exact (hT.jets u huO i).2

end Hilbert16.MixedLayers
