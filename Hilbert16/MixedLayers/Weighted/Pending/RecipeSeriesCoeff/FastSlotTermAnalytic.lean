import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Holomorphy of the fast slot terms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A coordinate of an argument vector paired with a second factor is holomorphic. -/
private theorem fastSlotTerm_analyticAt_coord {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (t : Fin d) (x : (Fin d → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1 t) x := by
  have hev : AnalyticAt ℂ (fun u : Fin d → ℂ => u t) x.1 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) t).analyticAt x.1
  exact hev.comp analyticAt_fst

/-- The affine function `1 + ∑ t, c t * q.1 t` with constant weights `c` is holomorphic. -/
private theorem fastSlotTerm_analyticAt_affine {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (c : Fin d → ℂ) (x : (Fin d → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => 1 + ∑ t, c t * q.1 t) x :=
  analyticAt_const.add (Finset.analyticAt_fun_sum _ fun t _ =>
    analyticAt_const.mul (fastSlotTerm_analyticAt_coord t x))

/-- The slot-indexed holomorphic part of the mixed layout: the complex layout map is holomorphic. -/
private theorem fastSlotTerm_mixedComplexLayout_analyticAt (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

/-- The coefficient point of the ordinary point is holomorphic on the ordinary domain of the chart data. -/
private theorem fastSlotTerm_coefficientPoint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) {w : ComplexSpace n}
    (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => fastCoefficientPoint Y z) w := by
  have hdom : ∀ j : Fin a, w ∈ (Y.bounded j).domain := by
    intro j
    unfold MixedChartData.ordinaryDomain at hw
    exact Set.mem_iInter.mp hw.2 j
  have hbounded : AnalyticAt ℂ (fun z => fun j : Fin a => (Y.bounded j).value z) w := by
    rw [analyticAt_pi_iff]
    intro j
    exact (Y.bounded j).analytic w (hdom j)
  have hlayout : AnalyticAt ℂ
      (fun z => mixedComplexLayout C (fun j : Fin a => (Y.bounded j).value z)) w :=
    (fastSlotTerm_mixedComplexLayout_analyticAt (C := C) _).comp hbounded
  exact analyticAt_snd.comp hlayout

/-- The ratio unit of a mixed unbalanced geometry is holomorphic on the ordinary domain. -/
private theorem fastSlotTerm_ratioUnit_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.1.1
  have h0 := (E.background_analytic (g.leadingNode 1)).mono hE
  have h1 := (E.background_analytic (g.leadingNode (otherMixedClock 1))).mono hE
  have hr := (E.background_analytic g.ratioNode).mono hE
  have hexp : AnalyticOnNhd ℂ (fun w => Complex.exp
      (E.background w (g.leadingNode 1) - E.background w (g.leadingNode (otherMixedClock 1)) -
        E.background w g.ratioNode)) Y.ordinaryDomain :=
    (h0.sub h1 |>.sub hr).cexp
  have hconst : AnalyticOnNhd ℂ
      (fun _ : ComplexSpace n => ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ))
      Y.ordinaryDomain := analyticOnNhd_const
  exact hconst.mul hexp

/-- The ratio unit is nonzero, since the two leading coefficients are positive. -/
private theorem fastSlotTerm_ratioUnit_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (x : ComplexSpace n) :
    g.ratioUnit E x ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (g.leading_pos 1).ne' (g.leading_pos (otherMixedClock 1)).ne')

/-- A used fast slot value is a coordinate of the small-argument vector, hence holomorphic. -/
private theorem fastSlotTerm_analyticAt_slot {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (s : FastSlot m) (hs : s.Valid g) (x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × X => fastSlotAt g q.1 s hs) x :=
  fastSlotTerm_analyticAt_coord (fastSlotEquiv g ⟨s, hs⟩) x

/-- The argument `L·D` is a finite linear combination of coordinates, hence holomorphic. -/
private theorem fastSlotTerm_analyticAt_LD {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × X => fastLDValue g q.1) x := by
  unfold fastLDValue
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (fastSlotTerm_analyticAt_coord (fastSlotEquiv g i) x)

/-- The inverse ratio `(value)⁻¹` is holomorphic where the ratio unit and the numerator correction do not vanish. -/
private theorem fastSlotTerm_ratioInv_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ Y.ordinaryDomain)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t ≠ 0) :
    AnalyticAt ℂ (fun z => ((fastPoleRatio g E).value z)⁻¹) y := by
  have hunit : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => g.ratioUnit E z.2) y :=
    ((fastSlotTerm_ratioUnit_analyticOnNhd g Y) y.2 hy).comp analyticAt_snd
  have hnumA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y :=
    fastSlotTerm_analyticAt_affine (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) y
  have hdenA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y :=
    fastSlotTerm_analyticAt_affine
      (fun t => fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1) y
  have hinv : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        z.1 (fastPoleRatio g E).inverseSlot) y :=
    fastSlotTerm_analyticAt_coord _ y
  have hbot : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) y :=
    hinv.mul hdenA
  have htop : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) y :=
    hunit.mul hnumA
  have hne : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 :=
    mul_ne_zero (fastSlotTerm_ratioUnit_ne_zero g E y.2) hnum
  have hdiv := hbot.div htop hne
  have heq : (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      ((fastPoleRatio g E).value z)⁻¹) =
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
    funext z
    simp only [Pi.div_apply, RationalPoleRatio.value, inv_div]
    rfl
  rw [heq]
  exact hdiv

/-- A fast slot term at the coefficient point of the ordinary point is holomorphic where the ordinary point lies in the
ordinary domain, its coefficient point in the open set of holomorphy of the coefficient, and the two retained corrections
do not vanish. Source: `08-mixed.tex:105–127,1009–1022`. -/
theorem fastSlotTerm_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (charge : Bool) {O : Set (MixedCoefficientPoint S)} (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers)
    (hc : AnalyticOnNhd ℂ s.1 O) :
    AnalyticOnNhd ℂ
      (fun y => fastSlotTerm g (fastExtension D) charge s (y, fastCoefficientPoint (fastChartData A) y.2))
      {y | y.2 ∈ (fastChartData A).ordinaryDomain ∧ fastCoefficientPoint (fastChartData A) y.2 ∈ O ∧
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0 ∧
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t ≠ 0} := by
  intro y hy
  rcases hy with ⟨hord, hO, hden, hnum⟩
  have hL0 : ((g.leadingCoeff 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (g.leading_pos 0).ne'
  have hW0 : ((g.leadingCoeff 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (g.leading_pos 1).ne'
  have hcpY : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastCoefficientPoint (fastChartData A) z.2) y :=
    (fastSlotTerm_coefficientPoint_analyticAt (fastChartData A) hord).comp analyticAt_snd
  have hA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        s.1 (fastCoefficientPoint (fastChartData A) z.2)) y :=
    AnalyticAt.comp (f := fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastCoefficientPoint (fastChartData A) z.2) (x := y) (hc _ hO) hcpY
  have hB : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        if charge then fastSlotAt g z.1 .charge trivial else 1) y := by
    cases charge
    · exact analyticAt_const
    · exact fastSlotTerm_analyticAt_slot g .charge trivial y
  have hC : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastSlotAt g z.1 .shift trivial ^ s.2.shift) y :=
    (fastSlotTerm_analyticAt_slot g .shift trivial y).pow _
  have hD : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastLDValue g z.1 ^ s.2.ld) y :=
    (fastSlotTerm_analyticAt_LD g y).pow _
  have hdenA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t z.2 * z.1 t) y :=
    fastSlotTerm_analyticAt_affine
      (fun t => fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1) y
  have hnumA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t z.2 * z.1 t) y :=
    fastSlotTerm_analyticAt_affine (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) y
  have hR : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        ((fastPoleRatio g (fastExtension D)).value z)⁻¹ ^ s.2.ratio) y :=
    (fastSlotTerm_ratioInv_analyticAt g (fastChartData A) hord hnum).pow _
  have hIL : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastInvLSlot g (fastExtension D) z ^ s.2.invL) y := by
    have hLs : AnalyticAt ℂ
        (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastInvLSlot g (fastExtension D) z) y := by
      unfold fastInvLSlot
      exact (fastSlotTerm_analyticAt_slot g (.leadInverse 0) trivial y).div
        ((analyticAt_const (v := ((g.leadingCoeff 0 : ℝ) : ℂ))).mul hdenA) (mul_ne_zero hL0 hden)
    exact hLs.pow _
  have hIW : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastInvWSlot g (fastExtension D) z ^ s.2.invW) y := by
    have hWs : AnalyticAt ℂ
        (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          fastInvWSlot g (fastExtension D) z) y := by
      unfold fastInvWSlot
      exact (fastSlotTerm_analyticAt_slot g (.leadInverse 1) trivial y).div
        ((analyticAt_const (v := ((g.leadingCoeff 1 : ℝ) : ℂ))).mul hnumA) (mul_ne_zero hW0 hnum)
    exact hWs.pow _
  unfold fastSlotTerm
  exact (((((hA.mul hB).mul hC).mul hD).mul hR).mul hIL).mul hIW

end Hilbert16.MixedLayers
