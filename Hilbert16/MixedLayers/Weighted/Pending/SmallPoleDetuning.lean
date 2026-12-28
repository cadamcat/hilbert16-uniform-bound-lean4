import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioCorrections
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioUnitShape
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact flagScaleStep_iterate_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

/-- The inverse-slot argument times the ratio node's scale is one. -/
private theorem smallPoleInverse_mul_scale {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x *
      flagScales (fastExtension D) x g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hdep : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + E.background (complexOrdinaryPart x) i) := by
    simpa [Z, flagScales] using
      flagScaleVector_dependent F (E.background (complexOrdinaryPart x))
        (complexFreePart x) g.ratio_dependent
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
      ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  have harg :
      (smallBasePres g (fastChartData A) ν hν).argument
          (fastPoleRatio g E).inverseSlot x =
        Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
          Complex.exp (-E.background (complexOrdinaryPart x) i) := by
    change flagShiftFrom E 0
        (smallSlotExponent g ν
          ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
      smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
        (complexOrdinaryPart x) = _
    rw [hinv]
    simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
    rw [show flagShiftFrom E 0 (F.coefficient i) x =
        Complex.exp (-∑ l : Fin m, (F.coefficient i l : ℂ) * Z l) by
          unfold flagShiftFrom
          simp [Z]]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hdep]
  let T : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-B) * Complex.exp (T + B) =
          Complex.exp ((-T) + (-B)) * Complex.exp (T + B) := by
            rw [← Complex.exp_add]
      _ = Complex.exp (-(T + B)) * Complex.exp (T + B) := by
            rw [show (-T) + (-B) = -(T + B) by ring]
      _ = Complex.exp (-(T + B) + (T + B)) := by
            rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [T, B, mul_assoc] using hcancel

/-- On a meromorphic band the retained ratio at the band point is the ratio scale times the unit and the
quotient of the two correction factors. -/
private theorem smallPoleRatio_value_pointAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (hj : j ≤ g.ratioNode.val) (x : ComplexSpace (n + k))
    (hden0 : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t ≠ 0) :
    (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x) =
      flagScales (fastExtension D) x g.ratioNode *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t)) := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) x g.ratioNode
  let y := P.pointAt j x
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinvslot : Q.inverseSlot = fastSlotEquiv g inv := rfl
  have hrow : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
      rw [hinvslot]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
    rw [hslotid]
    simp [smallSlotExponent, fastSlotExponent]
  have hex : ∃ l : ℕ, ∃ hl : l < m,
      F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hidx : flagFirstIndex (F.coefficient g.ratioNode) = g.retirementNode.val := by
    rw [flagFirstIndex, dite_eq_left hex, Nat.find_eq_iff hex]
    constructor
    · exact ⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
    · intro l hl
      rintro ⟨hlm, hne⟩
      exact hne (g.retirement_before ⟨l, hlm⟩ (Fin.mk_lt_mk.mpr hl))
  have hfirst : j ≤ flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hrow, hidx]
    have hret : g.ratioNode.val < g.retirementNode.val :=
      Fin.lt_def.mp g.ratio_lt_retirement
    omega
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge hfirst
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot x * Z = 1 :=
    smallPoleInverse_mul_scale g ν hν x
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have harg : P.argument Q.inverseSlot x = Z⁻¹ := by
    calc
      P.argument Q.inverseSlot x = P.argument Q.inverseSlot x * (Z * Z⁻¹) := by
        rw [mul_inv_cancel₀ hZ, mul_one]
      _ = (P.argument Q.inverseSlot x * Z) * Z⁻¹ := by rw [← mul_assoc]
      _ = Z⁻¹ := by rw [hmul]; simp
  have hy2 : y.2 = complexOrdinaryPart x := by
    simp [y, FlagPresentation.pointAt]
  have hden : 1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * y.1 t ≠ 0 := by
    simpa [hy2] using hden0
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
      (1 + ∑ t, Q.numerator t (complexOrdinaryPart x) * y.1 t) /
      (1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * y.1 t))
  have hunit : Q.unit y.2 = g.ratioUnit (fastExtension D) (complexOrdinaryPart x) := by
    simp [Q, fastPoleRatio, hy2]
  rw [hslot, harg, hunit, hy2]
  field_simp [hZ, hden]

/-- `|arg(1 + w)| ≤ (8/7) |Im w|` whenever `‖w‖ ≤ 1/8`. -/
private theorem abs_arg_one_add_le {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) :
    |Complex.arg (1 + w)| ≤ (8 : ℝ) / 7 * |w.im| := by
  have hre_ge : (7 : ℝ) / 8 ≤ (1 + w).re := by
    have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le w.re, hw]
  have hre : 0 < (1 + w).re := lt_of_lt_of_le (by norm_num) hre_ge
  have hz : 1 + w ≠ 0 := by
    intro h
    have : (1 + w).re = 0 := by simp [h]
    linarith
  have hθ : |(1 + w).arg| < Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hre)
  have hlow : -(Real.pi / 2) < (1 + w).arg := (abs_lt.mp hθ).1
  have hhigh : (1 + w).arg < Real.pi / 2 := (abs_lt.mp hθ).2
  have hmem : (1 + w).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hlow, hhigh⟩
  have hcos0 : Real.cos (1 + w).arg ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
  have htan : Real.tan (1 + w).arg = (1 + w).im / (1 + w).re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg (1 + w), Complex.cos_arg hz]
    field_simp [norm_ne_zero_iff.mpr hz]
  have harg : Complex.arg (1 + w) = Real.arctan ((1 + w).im / (1 + w).re) := by
    rw [← Real.arctan_tan hlow hhigh, htan]
  rw [harg]
  have him : (1 + w).im = w.im := by simp
  calc |Real.arctan ((1 + w).im / (1 + w).re)|
      ≤ |(1 + w).im / (1 + w).re| := Real.abs_arctan_le_abs
    _ = |w.im| / (1 + w).re := by rw [him, abs_div, abs_of_pos hre]
    _ ≤ |w.im| / ((7 : ℝ) / 8) :=
        div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hre_ge
    _ = (8 : ℝ) / 7 * |w.im| := by ring

/-- The argument of a quotient is at most the sum of the arguments when that sum is strictly inside
`(-π, π)`. -/
private theorem abs_arg_mul_div_le {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : |a.arg| + |b.arg| + |c.arg| < Real.pi) :
    |(a * b / c).arg| ≤ |a.arg| + |b.arg| + |c.arg| := by
  have hsumab : |a.arg| + |b.arg| < Real.pi := by
    linarith [abs_nonneg c.arg]
  have hab : a.arg + b.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hlt : |a.arg + b.arg| < Real.pi := lt_of_le_of_lt (abs_add_le a.arg b.arg) hsumab
    have h := abs_lt.mp hlt
    exact ⟨h.1, le_of_lt h.2⟩
  have hmul : (a * b).arg = a.arg + b.arg := Complex.arg_mul ha hb hab
  have hcpi : c.arg ≠ Real.pi := by
    intro hπ
    rw [hπ, abs_of_pos Real.pi_pos] at hsum
    linarith [abs_nonneg a.arg, abs_nonneg b.arg]
  have hinv : (c⁻¹).arg = -c.arg := by
    rw [Complex.arg_inv, ite_eq_right hcpi]
  have hle : |a.arg + b.arg - c.arg| ≤ |a.arg| + |b.arg| + |c.arg| := by
    calc |a.arg + b.arg - c.arg| ≤ |a.arg + b.arg| + |-c.arg| := abs_add_le _ _
      _ = |a.arg + b.arg| + |c.arg| := by rw [abs_neg]
      _ ≤ |a.arg| + |b.arg| + |c.arg| := by linarith [abs_add_le a.arg b.arg]
  have hmem3 : (a * b).arg + (c⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hmul, hinv]
    have hlt : |a.arg + b.arg - c.arg| < Real.pi := lt_of_le_of_lt hle hsum
    have h := abs_lt.mp hlt
    exact ⟨h.1, le_of_lt h.2⟩
  have hdiv : (a * b * c⁻¹).arg = (a * b).arg + (c⁻¹).arg :=
    Complex.arg_mul (mul_ne_zero ha hb) (inv_ne_zero hc) hmem3
  rw [div_eq_mul_inv, hdiv, hmul, hinv]
  exact hle

/-- A real part at least `7/8` keeps `1 + w` away from zero and bounds its norm by `9/8`. -/
private theorem one_add_norm_bounds {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) :
    (7 : ℝ) / 8 ≤ ‖1 + w‖ ∧ ‖1 + w‖ ≤ (9 : ℝ) / 8 := by
  have h1 : (1 + w) + (-w) = (1 : ℂ) := by
    rw [add_assoc, add_neg_cancel, add_zero]
  have hlower : (1 : ℝ) ≤ ‖1 + w‖ + ‖w‖ := by
    have hle := norm_add_le (1 + w) (-w)
    rw [h1, norm_neg] at hle
    simpa using hle
  have hupper : ‖1 + w‖ ≤ 1 + ‖w‖ := by
    simpa using norm_add_le (1 : ℂ) w
  constructor
  · linarith
  · linarith

/-- On each meromorphic band the retained ratio at a test input is the bin scale times a bounded factor whose argument is small against the angular phase, at every ready room point of every test whose rooms lie in the chart domain, with the chart rooms, of a request whose side weight exceeds `2` plus the extra weight. Source: `08-mixed.tex:105–140,587–595,646–650`; `04-calculus.tex:46–52,128–133`. -/
private theorem smallPoleDetuning_ratioShape {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          RetainedRatioShape ((fastExtension D).restrict κ.radius κ.radius_pos)
            ((fastExtension D).restrict κ.radius κ.radius_pos).domain g.ratioNode j (fun (x : ComplexSpace (n + k)) =>
            (fastPoleRatio g (fastExtension D)).value
              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x)) (fastExtraWeight g + smallSlopeWeight g) := by
  intro ν hν j hlj hjk
  obtain ⟨c₀, hc₀, hunit⟩ := smallRatioUnit_shape g G κ j hjk
  refine ⟨c₀ * (7 / 9), mul_pos hc₀ (by norm_num), ?_⟩
  intro W hW M pw εm ε hε
  set ε' : ℝ := min (1 / 8) ((21 / 64) * ε) with hε'def
  have hε' : 0 < ε' := lt_min (by norm_num) (mul_pos (by norm_num) hε)
  have hε'8 : ε' ≤ 1 / 8 := by
    rw [hε'def]
    exact min_le_left _ _
  obtain ⟨Hu, hHu, hunitT⟩ := hunit W M pw εm (ε / 4) (div_pos hε (by norm_num))
  obtain ⟨Hc, hHc, hcorrT⟩ :=
    smallRatioCorrections_small g G I κ ν hν j hlj hjk W hW M pw εm ε' hε'
  refine ⟨thresholdJoin Hu Hc, thresholdJoin_comparisons hHu hHc, ?_⟩
  intro T hT sign z hz hready hrooms
  rw [ready_thresholdJoin] at hready
  obtain ⟨hreadyU, hreadyC⟩ := hready
  obtain ⟨hlowu, hupu, hargu⟩ := hunitT T hT sign z hz hreadyU
  obtain ⟨⟨hnormn, hImn⟩, ⟨hnormd, hImd⟩⟩ := hcorrT T hT sign z hz hreadyC hrooms
  let x := T.input z
  let Θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1 t
  let Θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1 t
  let u0 : ℂ := g.ratioUnit (fastExtension D) (complexOrdinaryPart x)
  let U : ℂ := u0 * (1 + Θn) / (1 + Θd)
  have hΘn8 : ‖Θn‖ ≤ (1 : ℝ) / 8 := le_trans hnormn hε'8
  have hΘd8 : ‖Θd‖ ≤ (1 : ℝ) / 8 := le_trans hnormd hε'8
  obtain ⟨hbn_ge, hbn_le⟩ := one_add_norm_bounds hΘn8
  obtain ⟨hbd_ge, hbd_le⟩ := one_add_norm_bounds hΘd8
  have hbd_ne : 1 + Θd ≠ 0 := by
    intro hzero
    have : ‖1 + Θd‖ = 0 := by simp [hzero]
    linarith
  have hbn_ne : 1 + Θn ≠ 0 := by
    intro hzero
    have : ‖1 + Θn‖ = 0 := by simp [hzero]
    linarith
  have hu0_ne : u0 ≠ 0 := by
    intro hzero
    have : ‖u0‖ = 0 := by simp [hzero]
    linarith
  have hUeq : ‖U‖ = ‖u0‖ * ‖1 + Θn‖ / ‖1 + Θd‖ := by
    simp [U]
  have hden_pos : 0 < ‖1 + Θd‖ := lt_of_lt_of_le (by norm_num) hbd_ge
  have hlowU : c₀ * (7 / 9) ≤ ‖U‖ := by
    calc c₀ * (7 / 9) = c₀ * ((7 : ℝ) / 8) / ((9 : ℝ) / 8) := by ring
      _ ≤ ‖u0‖ * ((7 : ℝ) / 8) / ((9 : ℝ) / 8) := by gcongr
      _ ≤ ‖u0‖ * ‖1 + Θn‖ / ((9 : ℝ) / 8) := by gcongr
      _ ≤ ‖u0‖ * ‖1 + Θn‖ / ‖1 + Θd‖ :=
          div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl hden_pos hbd_le
      _ = ‖U‖ := hUeq.symm
  have hupU : ‖U‖ ≤ (c₀ * (7 / 9))⁻¹ := by
    have hnum : ‖u0‖ * ‖1 + Θn‖ ≤ c₀⁻¹ * ((9 : ℝ) / 8) :=
      mul_le_mul hupu hbn_le (norm_nonneg _) (inv_nonneg.2 hc₀.le)
    have h78pos : (0 : ℝ) < 7 / 8 := by norm_num
    have hinvc : (c₀ * (7 / 9))⁻¹ = c₀⁻¹ * (9 / 7) := by
      rw [mul_inv, inv_div]
    calc ‖U‖ = ‖u0‖ * ‖1 + Θn‖ / ‖1 + Θd‖ := hUeq
      _ ≤ ‖u0‖ * ‖1 + Θn‖ / ((7 : ℝ) / 8) :=
          div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl h78pos hbd_ge
      _ ≤ (c₀⁻¹ * ((9 : ℝ) / 8)) / ((7 : ℝ) / 8) :=
          div_le_div₀ (mul_nonneg (inv_nonneg.2 hc₀.le) (by norm_num)) hnum h78pos le_rfl
      _ = c₀⁻¹ * (9 / 7) := by ring
      _ = (c₀ * (7 / 9))⁻¹ := by rw [hinvc]
  have hval := smallPoleRatio_value_pointAt g ν hν j.val (Fin.le_def.mp hjk) x hbd_ne
  refine ⟨U, ?_, hlowU, hupU, ?_⟩
  · have hscales : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x =
        flagScales (fastExtension D) x := rfl
    rw [hscales]
    simpa [U, u0, Θn, Θd] using hval
  · set φ : ℝ := |z.im| * T.path.rate g.ratioNode z.re with hφdef
    have hφ0 : 0 ≤ φ := by
      by_cases him0 : |z.im| = 0
      · simp [hφdef, him0]
      · have himpos : 0 < |z.im| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm him0)
        have hrate : 0 ≤ T.path.rate g.ratioNode z.re := by
          by_contra hneg
          have hr : T.path.rate g.ratioNode z.re < 0 := lt_of_not_ge hneg
          have hrhs : (ε / 4) * |z.im| * T.path.rate g.ratioNode z.re < 0 :=
            mul_neg_of_pos_of_neg (mul_pos (div_pos hε (by norm_num)) himpos) hr
          exact (lt_irrefl (0 : ℝ)) (lt_of_le_of_lt (le_trans (abs_nonneg _) hargu) hrhs)
        exact mul_nonneg (abs_nonneg _) hrate
    have hargu' : |u0.arg| ≤ (ε / 4) * φ := by
      calc |u0.arg| ≤ (ε / 4) * |z.im| * T.path.rate g.ratioNode z.re := hargu
        _ = (ε / 4) * φ := by rw [hφdef, mul_assoc]
    have hImn' : |Θn.im| ≤ ε' * φ := by
      calc |Θn.im| ≤ ε' * |z.im| * T.path.rate g.ratioNode z.re := hImn
        _ = ε' * φ := by rw [hφdef, mul_assoc]
    have hImd' : |Θd.im| ≤ ε' * φ := by
      calc |Θd.im| ≤ ε' * |z.im| * T.path.rate g.ratioNode z.re := hImd
        _ = ε' * φ := by rw [hφdef, mul_assoc]
    have hargn : |(1 + Θn).arg| ≤ (8 / 7) * (ε' * φ) :=
      le_trans (abs_arg_one_add_le hΘn8) (mul_le_mul_of_nonneg_left hImn' (by norm_num))
    have hargd : |(1 + Θd).arg| ≤ (8 / 7) * (ε' * φ) :=
      le_trans (abs_arg_one_add_le hΘd8) (mul_le_mul_of_nonneg_left hImd' (by norm_num))
    have hε'le : ε' ≤ (21 / 64) * ε := by
      rw [hε'def]
      exact min_le_right _ _
    have hcoeff : ε / 4 + (8 / 7) * ε' + (8 / 7) * ε' ≤ ε := by
      have h16 : (16 / 7) * ε' ≤ (3 / 4) * ε := by
        calc (16 / 7) * ε' ≤ (16 / 7) * ((21 / 64) * ε) :=
              mul_le_mul_of_nonneg_left hε'le (by norm_num)
          _ = (3 / 4) * ε := by ring
      linarith
    have hpieces : (ε / 4) * φ + (8 / 7) * (ε' * φ) + (8 / 7) * (ε' * φ) ≤ ε * φ := by
      have hfac : (ε / 4) * φ + (8 / 7) * (ε' * φ) + (8 / 7) * (ε' * φ) =
          (ε / 4 + (8 / 7) * ε' + (8 / 7) * ε') * φ := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hcoeff hφ0
    have hsumabs : |u0.arg| + |(1 + Θn).arg| + |(1 + Θd).arg| ≤ ε * φ := by
      linarith
    rw [show ε * |z.im| * T.path.rate g.ratioNode z.re = ε * φ by rw [hφdef, mul_assoc]]
    by_cases hbig : Real.pi ≤ ε * φ
    · exact le_trans (Complex.abs_arg_le_pi U) hbig
    · have hsmall : ε * φ < Real.pi := lt_of_not_ge hbig
      have hlt : |u0.arg| + |(1 + Θn).arg| + |(1 + Θd).arg| < Real.pi :=
        lt_of_le_of_lt hsumabs hsmall
      exact le_trans (abs_arg_mul_div_le hu0_ne hbn_ne hbd_ne hlt) hsumabs


/-- On a meromorphic band the damping argument at the evaluated room points of any test whose rooms lie in the chart
domain is at most any fixed fraction of a pole separation of the retained ratio, beyond thresholds depending on that
fraction. Source: `08-mixed.tex:129–140,579–613,646–651,941–944,1009–1032`. -/
theorem smallPreChart_pole_detuning {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), g.leadingNode 0 < j → j ≤ g.ratioNode →
      ∀ (W : PacketRequest m n k b), 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eps : ℝ), 0 < eps →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ T : PacketTest F n b W,
              ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    ∃ delta : ℝ, 0 < delta ∧
                      (smallPoleLattices S ν).Separated
                        ((fastPoleRatio g (fastExtension D)).value
                          ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z))) delta ∧
                      smallDetuning ν hν j.val (T.input z) ≤ eps * delta := by
  intro ν hν j hlj hjk W hW M pw εm eps heps
  let E := (fastExtension D).restrict κ.radius κ.radius_pos
  have hshape := smallPoleDetuning_ratioShape g G I κ ν hν j hlj hjk
  obtain ⟨_, H, _, hH, hmargin⟩ := poleAngular_of_ratioShape
    (lt_of_le_of_lt (Nat.zero_le _) hlj) hjk hshape (smallPoleLattices S ν) W hW M pw εm
  refine ⟨H, hH, ?_⟩
  intro T hT sign z hz hready hrooms
  have hboxDomain : κ.box ⊆ E.domain := by
    intro w hw
    have hrestricted :=
      ((fastChartData A).mem_restrict_ordinaryDomain κ.radius κ.radius_pos).mp (κ.box_sub hw).1
    change w ∈ (fastExtension D).domain ∩ Metric.ball (complexify b) κ.radius
    exact ⟨hrestricted.1.1.1.1, hrestricted.2⟩
  have hTc : ChartControlledTest E E.domain M pw εm T := hT.mono hboxDomain
  obtain ⟨delta, hdelta, _, hsep, _, _⟩ := hmargin T hTc sign z hz hready hrooms
  refine ⟨delta, hdelta, hsep, ?_⟩
  rw [smallDetuning]
  exact mul_nonneg (le_of_lt heps) (le_of_lt hdelta)

end Hilbert16.MixedLayers
