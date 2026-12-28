import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.PoleAngularFree
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioCorrections
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioUnitShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallPreChart_regular_of_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ) (x : ComplexSpace (n + k))
    (hx : (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x)) :
    (fastPoleRatio g (fastExtension D)).Regular
      ((smallBasePres g (fastChartData A) ν hν).pointAt j x) := by
  have hy := hx
  simp only [smallPresRoom] at hy
  rcases hy with ⟨_, hy⟩
  rcases hy with ⟨_, hy⟩
  rcases hy with ⟨_, hy⟩
  rcases hy with ⟨_, hy⟩
  rcases hy with ⟨hden, hy⟩
  rcases hy with ⟨hstage, _⟩
  obtain ⟨hinv, _, _, _, _⟩ := hstage trivial
  exact ⟨hinv, hden⟩

private theorem smallPole_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simpa [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

/-- The inverse-slot argument of a small-damping presentation times the ratio node's scale is one.
Source: `08-mixed.tex:1170–1175`. -/
private theorem smallPole_inverse_mul_scale {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x *
      flagScales (fastExtension D) x g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hfixed : flagScaleStep F (E.background (complexOrdinaryPart x))
      (complexFreePart x) Z = Z := by
    simpa [Z, flagScales] using
      smallPole_flagScaleVector_fixed F (E.background (complexOrdinaryPart x)) (complexFreePart x)
  have hi := congrFun hfixed i
  have hdep : i ∉ Set.range F.freeNode := g.ratio_dependent
  have hi' : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + E.background (complexOrdinaryPart x) i) := by
    simpa [flagScaleStep, hdep, Z] using hi.symm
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
    simp [flagShiftFrom, smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor, E, i, Z]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hi']
  let T : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B₀ : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-T) * Complex.exp (-B₀) * Complex.exp (T + B₀) = 1 := by
    calc
      Complex.exp (-T) * Complex.exp (-B₀) * Complex.exp (T + B₀) =
          Complex.exp ((-T) + (-B₀)) * Complex.exp (T + B₀) := by rw [← Complex.exp_add]
      _ = Complex.exp (-(T + B₀)) * Complex.exp (T + B₀) := by
            rw [show (-T) + (-B₀) = -(T + B₀) by ring]
      _ = Complex.exp (-(T + B₀) + (T + B₀)) := by rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [T, B₀] using hcancel

/-- On a meromorphic band the retained ratio at the band point is the ratio node's scale times the
unit and the quotient of the two correction factors. Source: `08-mixed.tex:120–126,1170–1175`. -/
private theorem smallPole_value_pointAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ g.ratioNode.val)
    (x : ComplexSpace (n + k))
    (hden : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t ≠ 0) :
    (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j x) =
      flagScales (fastExtension D) x g.ratioNode *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 t)) := by
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) x g.ratioNode
  let y := P.pointAt j x
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinvslot : Q.inverseSlot = fastSlotEquiv g inv := by rfl
  have hrow : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
      rw [hinvslot]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
    rw [hslotid]
    simp [smallSlotExponent, fastSlotExponent]
  have hfirst : j ≤ flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hrow]
    by_contra hnot
    have hf : flagFirstIndex (F.coefficient g.ratioNode) < j := Nat.lt_of_not_ge hnot
    have hfm : flagFirstIndex (F.coefficient g.ratioNode) < m := by
      have hret := g.retirementNode.isLt
      have hratio := g.ratio_lt_retirement
      omega
    let hex : ∃ l : ℕ, ∃ hl : l < m,
        F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 := by
      refine ⟨g.retirementNode.val, g.retirementNode.isLt, ?_⟩
      simpa using (ne_of_gt g.retirement_pos)
    have hfind : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
      simp [flagFirstIndex, hex]
    have hnonzero : F.coefficient g.ratioNode
        ⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩ ≠ 0 := by
      have hidx : (⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩ : Fin m) =
          ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
        apply Fin.ext
        exact hfind
      have heval := congrArg (F.coefficient g.ratioNode) hidx
      rw [heval]
      exact (Nat.find_spec hex).2
    have hratioVal : g.ratioNode.val < g.retirementNode.val :=
      Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
    have hfr : flagFirstIndex (F.coefficient g.ratioNode) < g.retirementNode.val := by
      omega
    have hzero := g.retirement_before
      ⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩
      (Fin.lt_iff_val_lt_val.mpr hfr)
    exact hnonzero hzero
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge hfirst
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot x * Z = 1 :=
    smallPole_inverse_mul_scale g ν hν x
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
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (1 + ∑ t, Q.denominator t y.2 * y.1 t))
  rw [hslot, harg]
  field_simp [hZ, hden]

private theorem smallPole_norm_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) :
    7 / 8 ≤ ‖(1 : ℂ) + w‖ ∧ ‖(1 : ℂ) + w‖ ≤ 9 / 8 := by
  have hlow : (1 : ℝ) ≤ ‖(1 : ℂ) + w‖ + ‖w‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖((1 : ℂ) + w) + -w‖ := by congr 1; ring
      _ ≤ ‖(1 : ℂ) + w‖ + ‖-w‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) + w‖ + ‖w‖ := by simp
  have hup : ‖(1 : ℂ) + w‖ ≤ 1 + ‖w‖ := by
    simpa using norm_add_le (1 : ℂ) w
  constructor <;> linarith

/-- `|arg(1 + w)| ≤ (8/7) |Im w|` whenever `‖w‖ ≤ 1/8`, since the real part is at least `7/8` and
`|θ| ≤ |tan θ|` on `(−π/2, π/2)`. -/
private theorem smallPole_abs_arg_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) :
    |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := by
  have hre : 0 < ((1 : ℂ) + w).re := by
    have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hre' : ((1 : ℂ) + w).re = 1 + w.re := by simp
    rw [hre']
    rcases abs_le.mp (habs.trans hw) with ⟨hlo, -⟩
    linarith
  have habs : |Complex.arg (1 + w)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hlo : -(Real.pi / 2) < Complex.arg (1 + w) := by
    have := abs_lt.mp habs
    linarith
  have hhi : Complex.arg (1 + w) < Real.pi / 2 := by
    have := abs_lt.mp habs
    linarith
  have harg : Complex.arg (1 + w) = Real.arctan (((1 : ℂ) + w).im / ((1 : ℂ) + w).re) := by
    rw [← Real.arctan_tan hlo hhi, Complex.tan_arg]
  have hre' : ((1 : ℂ) + w).re = 1 + w.re := by simp
  have him : ((1 : ℂ) + w).im = w.im := by simp
  have hden : 7 / 8 ≤ ((1 : ℂ) + w).re := by
    have habs' : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    rw [hre']
    rcases abs_le.mp (habs'.trans hw) with ⟨hlo, -⟩
    linarith
  rw [harg, him]
  calc
    |Real.arctan (w.im / ((1 : ℂ) + w).re)| ≤ |w.im / ((1 : ℂ) + w).re| := Real.abs_arctan_le_abs
    _ = |w.im| / ((1 : ℂ) + w).re := by rw [abs_div, abs_of_pos hre]
    _ ≤ |w.im| / (7 / 8) := by
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
    _ = (8 / 7) * |w.im| := by ring

private theorem smallPole_arg_mul_div {u a b : ℂ} (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : |Complex.arg u + Complex.arg a - Complex.arg b| < Real.pi) :
    Complex.arg (u * a / b) = Complex.arg u + Complex.arg a - Complex.arg b := by
  set s := Complex.arg u + Complex.arg a - Complex.arg b
  have hmem : s ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    have hsabs : |s| < Real.pi := by simpa [s] using hs
    constructor <;> linarith [neg_abs_le s, le_abs_self s, hsabs]
  have hangle : (Complex.arg (u * a / b) : Real.Angle) = (s : Real.Angle) := by
    rw [Complex.arg_div_coe_angle (mul_ne_zero hu ha) hb, Complex.arg_mul_coe_angle hu ha]
    simp only [s]
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_sub]
  have hto : ((Complex.arg (u * a / b) : Real.Angle).toReal) = Complex.arg (u * a / b) :=
    Complex.arg_coe_angle_toReal_eq_arg _
  have hsto : (s : Real.Angle).toReal = s :=
    (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc).2 hmem
  rw [← hto, hangle, hsto]

private theorem smallPoleInverseRadius_pos (S : MixedSpec) (ν : ℝ) :
    0 < smallPoleInverseRadius S ν := by
  have hconst : 0 ≤ mixedNegativeSlopeConstant S := by
    unfold mixedNegativeSlopeConstant
    positivity
  have hrad : 0 < mixedRetainedRadius S := by
    unfold mixedRetainedRadius
    exact div_pos one_pos (by nlinarith [hconst])
  unfold smallPoleInverseRadius
  exact div_pos hrad (by positivity)

/-- The retained ratio on a meromorphic band has the shape used by the pole margins: the ratio
node's scale times a bounded factor of small argument. Source: `08-mixed.tex:105–140,587–595`. -/
private theorem smallPole_ratio_shape {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode) :
    RetainedRatioShape ((fastExtension D).restrict κ.radius κ.radius_pos)
      ((fastExtension D).restrict κ.radius κ.radius_pos).domain g.ratioNode j
      (fun x => (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val x))
      (fastExtraWeight g + smallSlopeWeight g) := by
  obtain ⟨c₀, hc₀, hunit⟩ := smallRatioUnit_shape g G κ j hjk
  set c₁ : ℝ := c₀ * (7 / 9)
  have hc₁ : 0 < c₁ := mul_pos hc₀ (by norm_num)
  have hc₀ne : c₀ ≠ 0 := hc₀.ne'
  have hc₁inv : c₁⁻¹ = c₀⁻¹ * (9 / 7) := by
    rw [show c₁ = c₀ * (7 / 9) from rfl]
    field_simp
  refine ⟨c₁, hc₁, ?_⟩
  intro W hW M pw εm ε hε
  have hε4 : 0 < ε / 4 := by positivity
  set ε' : ℝ := min (1 / 8) (ε / 8)
  have hε' : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'8 : ε' ≤ 1 / 8 := min_le_left _ _
  have hε'ε : ε' ≤ ε / 8 := min_le_right _ _
  obtain ⟨Hu, hHu, hu⟩ := hunit W M pw εm (ε / 4) hε4
  obtain ⟨Hc, hHc, hc⟩ := smallRatioCorrections_small g G I κ ν hν j hlj hjk W hW M pw εm ε' hε'
  refine ⟨thresholdJoin Hu Hc, thresholdJoin_comparisons hHu hHc, ?_⟩
  intro T hT sign z hz hready hrooms
  simp only [ready_thresholdJoin] at hready
  obtain ⟨ru, rc⟩ := hready
  have hunitT := hu T hT sign z hz ru
  have hcorr := hc T hT sign z hz rc hrooms
  let Q := fastPoleRatio g (fastExtension D)
  set y := (smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)
  set u := Q.unit y.2
  set Θn := ∑ t, Q.numerator t y.2 * y.1 t
  set Θd := ∑ t, Q.denominator t y.2 * y.1 t
  set U := u * (1 + Θn) / (1 + Θd)
  set φ : ℝ := |z.im| * T.path.rate g.ratioNode z.re
  have hy2 : y.2 = complexOrdinaryPart (T.input z) := by
    simp [y, FlagPresentation.pointAt]
  have hunitEq : u = g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) := by
    rw [show u = g.ratioUnit (fastExtension D) y.2 by simp [u, Q, fastPoleRatio], hy2]
  have hnumEq : Θn = ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
      (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t := by
    simp [Θn, y, Q, fastPoleRatio]
  have hdenEq : Θd = ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
      (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t := by
    simp [Θd, y, Q, fastPoleRatio]
  have hphase (c : ℝ) : c * |z.im| * T.path.rate g.ratioNode z.re = c * φ := by
    simp [φ]
    ring
  have hΘn : ‖Θn‖ ≤ ε' ∧ |Θn.im| ≤ ε' * φ := by
    refine ⟨?_, ?_⟩
    · rw [hnumEq]
      exact hcorr.1.1
    · rw [hnumEq, ← hphase ε']
      exact hcorr.1.2
  have hΘd : ‖Θd‖ ≤ ε' ∧ |Θd.im| ≤ ε' * φ := by
    refine ⟨?_, ?_⟩
    · rw [hdenEq]
      exact hcorr.2.1
    · rw [hdenEq, ← hphase ε']
      exact hcorr.2.2
  have hφ : 0 ≤ φ := by
    have h0 : 0 ≤ ε' * φ := le_trans (abs_nonneg Θn.im) hΘn.2
    exact (mul_nonneg_iff_of_pos_left hε').1 h0
  have hnbounds := smallPole_norm_one_add (hΘn.1.trans hε'8)
  have hdbounds := smallPole_norm_one_add (hΘd.1.trans hε'8)
  have hnne : (1 + Θn) ≠ 0 := by
    intro hzero
    have : ‖1 + Θn‖ = 0 := by simp [hzero]
    linarith [hnbounds.1]
  have hdne : (1 + Θd) ≠ 0 := by
    intro hzero
    have : ‖1 + Θd‖ = 0 := by simp [hzero]
    linarith [hdbounds.1]
  have hune : u ≠ 0 := by
    rw [hunitEq]
    exact norm_pos_iff.mp (lt_of_lt_of_le hc₀ hunitT.1)
  have hdenArg : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
      (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t ≠ 0 := by
    rw [← hdenEq]
    exact hdne
  have hval := smallPole_value_pointAt g ν hν j.val (Fin.le_iff_val_le_val.mp hjk)
    (T.input z) hdenArg
  have hscale : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) (T.input z)
      g.ratioNode = flagScales (fastExtension D) (T.input z) g.ratioNode := by
    simp [flagScales, FlagChartExtension.restrict]
  have hUeq : ‖U‖ = ‖u‖ * ‖1 + Θn‖ / ‖1 + Θd‖ := by
    simp only [U]
    rw [norm_div, norm_mul]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · suffices (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)) =
        flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) (T.input z)
          g.ratioNode * U by
      exact this
    rw [hscale, hval, ← hunitEq, ← hnumEq, ← hdenEq]
  · have hnum : c₀ * (7 / 8) ≤ ‖u‖ * ‖1 + Θn‖ := by
      have hu0 : c₀ ≤ ‖u‖ := by
        rw [hunitEq]
        exact hunitT.1
      exact mul_le_mul hu0 hnbounds.1 (by norm_num) (norm_nonneg _)
    have hdiv : ‖u‖ * ‖1 + Θn‖ / (9 / 8) ≤ ‖u‖ * ‖1 + Θn‖ / ‖1 + Θd‖ :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (lt_of_lt_of_le (by norm_num) hdbounds.1) hdbounds.2
    have hbase : c₀ * (7 / 8) / (9 / 8) ≤ ‖u‖ * ‖1 + Θn‖ / (9 / 8) := by
      exact div_le_div_of_nonneg_right hnum (by norm_num)
    have hc₁eq : c₁ = c₀ * (7 / 8) / (9 / 8) := by ring
    linarith
  · have hu1 : ‖u‖ ≤ c₀⁻¹ := by
      rw [hunitEq]
      exact hunitT.2.1
    have hnum : ‖u‖ * ‖1 + Θn‖ ≤ c₀⁻¹ * (9 / 8) :=
      mul_le_mul hu1 hnbounds.2 (norm_nonneg _) (inv_nonneg.mpr hc₀.le)
    have hdiv : ‖u‖ * ‖1 + Θn‖ / ‖1 + Θd‖ ≤ ‖u‖ * ‖1 + Θn‖ / (7 / 8) :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num) hdbounds.1
    have hbase : ‖u‖ * ‖1 + Θn‖ / (7 / 8) ≤ (c₀⁻¹ * (9 / 8)) / (7 / 8) := by
      exact div_le_div_of_nonneg_right hnum (by norm_num)
    have htop : (c₀⁻¹ * (9 / 8)) / (7 / 8) = c₁⁻¹ := by
      rw [hc₁inv]
      ring
    linarith
  · rw [hphase ε]
    have hargu : |Complex.arg u| ≤ (ε / 4) * φ := by
      rw [hunitEq, ← hphase (ε / 4)]
      exact hunitT.2.2
    have hcorrArg {w : ℂ} (hnorm : ‖w‖ ≤ ε') (him : |w.im| ≤ ε' * φ) :
        |Complex.arg (1 + w)| ≤ (ε / 7) * φ := by
      have hraw := smallPole_abs_arg_one_add (hnorm.trans hε'8)
      have h1 : (8 / 7) * |w.im| ≤ (8 / 7) * (ε' * φ) :=
        mul_le_mul_of_nonneg_left him (by norm_num)
      have h2 : (8 / 7) * (ε' * φ) ≤ (8 / 7) * ((ε / 8) * φ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε'ε hφ) (by norm_num)
      have h3 : (8 / 7) * ((ε / 8) * φ) = (ε / 7) * φ := by ring
      linarith
    have hargn : |Complex.arg (1 + Θn)| ≤ (ε / 7) * φ := hcorrArg hΘn.1 hΘn.2
    have hargd : |Complex.arg (1 + Θd)| ≤ (ε / 7) * φ := hcorrArg hΘd.1 hΘd.2
    by_cases hbig : Real.pi ≤ ε * φ
    · exact (Complex.abs_arg_le_pi U).trans hbig
    · push Not at hbig
      have htri : |Complex.arg u + Complex.arg (1 + Θn) - Complex.arg (1 + Θd)| ≤
          |Complex.arg u| + |Complex.arg (1 + Θn)| + |Complex.arg (1 + Θd)| := by
        have h1 := abs_add_le (Complex.arg u + Complex.arg (1 + Θn))
          (-Complex.arg (1 + Θd))
        have h2 := abs_add_le (Complex.arg u) (Complex.arg (1 + Θn))
        rw [abs_neg] at h1
        rw [sub_eq_add_neg]
        linarith
      have hpieces : |Complex.arg u| + |Complex.arg (1 + Θn)| + |Complex.arg (1 + Θd)| ≤
          (ε / 4) * φ + (ε / 7) * φ + (ε / 7) * φ :=
        add_le_add (add_le_add hargu hargn) hargd
      have h15 : (ε / 4) * φ + (ε / 7) * φ + (ε / 7) * φ = (15 / 28) * (ε * φ) := by ring
      have hlt : (15 / 28) * (ε * φ) < Real.pi := by
        have hpos : (0 : ℝ) < 15 / 28 := by norm_num
        have hfrac : (15 / 28 : ℝ) < 1 := by norm_num
        calc
          (15 / 28) * (ε * φ) < (15 / 28) * Real.pi := mul_lt_mul_of_pos_left hbig hpos
          _ < 1 * Real.pi := mul_lt_mul_of_pos_right hfrac Real.pi_pos
          _ = Real.pi := by ring
      have hs : |Complex.arg u + Complex.arg (1 + Θn) - Complex.arg (1 + Θd)| < Real.pi := by
        linarith
      have heq := smallPole_arg_mul_div hune hnne hdne hs
      have hUarg : Complex.arg U = Complex.arg u + Complex.arg (1 + Θn) - Complex.arg (1 + Θd) := by
        simpa [U] using heq
      have hle15 : |Complex.arg U| ≤ (15 / 28) * (ε * φ) := by
        rw [hUarg]
        linarith
      have h15le : (15 / 28) * (ε * φ) ≤ ε * φ := by
        have hfrac : (15 / 28 : ℝ) ≤ 1 := by norm_num
        have hεφ : 0 ≤ ε * φ := mul_nonneg hε.le hφ
        nlinarith
      linarith

/-- On a meromorphic band, at the evaluated room points of any test with the chart rooms, of a request whose side weight exceeds `2` plus the extra weight, whose rooms lie in the chart domain, whose path follows the global free-node rules, whose anchor is at least minus an allowance and whose positive entering bands start within that allowance of the anchor, the retained ratio is regular and in the sector, and it is separated from its pole lattices with the permitted loss: the logarithm of the margin is at most the band growth plus the entering exceptional constant, and on the fringe at most the band growth. The constant is fixed before the request, the bounds of the test and the allowance; only the threshold depends on them. Source: `08-mixed.tex:129–140,579–613`; `02-flags.tex:627–633,793–836`. -/
theorem smallPreChart_pole_family {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∃ (Ka : ℝ),
            0 ≤ Ka ∧
              ∀ (W : PacketRequest m n k b), 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (floor : ℝ),
                ∃ (H : RateThreshold m),
                  (∀ e ∈ H.comparisons, ChartComparison e) ∧
                    ∀ (T : PacketTest F n b W),
                      ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
                          ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
                        FollowsFreeRules T.path →
                          -floor ≤ T.path.anchor →
                            (∀ (sign : Bool) (i : Fin m),
                                0 < i.val → T.path.anchor - floor ≤ (T.geometry.room sign i).start) →
                              ∀ (sign : Bool),
                                ∀ z ∈ (T.geometry.room sign j).domain,
                                  H.Ready T.path z.re →
                                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                                    (∃ (p : ℤ),
                                        T.input z ∈
                                          (((smallBasePres g (fastChartData A) ν hν).withRoomValue
                                                    (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                                                    (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
                                                    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                                                    (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                                                      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).restrictBall
                                                κ.radius κ.radius_pos).extractDomain
                                            j.val) →
                                      (fastPoleRatio g (fastExtension D)).Regular
                                          ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                            (T.input z)) ∧
                                        poleRatioSector (smallPoleInverseRadius S ν)
                                            ((fastPoleRatio g (fastExtension D)).value
                                              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                (T.input z))) ∧
                                          ∃ (delta : ℝ),
                                            0 < delta ∧
                                              delta ≤ 1 ∧
                                                (smallPoleLattices S ν).Separated
                                                    ((fastPoleRatio g (fastExtension D)).value
                                                      ((smallBasePres g (fastChartData A) ν hν).pointAt
                                                        j.val (T.input z)))
                                                    delta ∧
                                                  Real.log delta⁻¹ ≤
                                                      Ka * ((T.geometry.determination sign j).scale j z).re +
                                                        Ka * T.path.enteringExceptional j ∧
                                                    (z ∈ (T.geometry.room sign j).fringe →
                                                      Real.log delta⁻¹ ≤
                                                        Ka * ((T.geometry.determination sign j).scale j z).re) := by
  intro ν hν j hlj hjk
  have hj : 0 < j.val := by
    have := Fin.lt_iff_val_lt_val.mp hlj
    omega
  have hshape := smallPole_ratio_shape g G I κ ν hν j hlj hjk
  obtain ⟨Ka, hKa, hmargin⟩ :=
    poleAngular_of_ratioShape_free hj hjk hshape (smallPoleLattices S ν)
  refine ⟨Ka, hKa, ?_⟩
  intro W hW M pw εm floor
  obtain ⟨H₁, hH₁, h₁⟩ := hmargin W hW M pw εm floor
  have hr := smallPoleInverseRadius_pos S ν
  obtain ⟨H₂, hH₂, h₂⟩ := poleSector_of_ratioShape hjk hshape hr W hW M pw εm
  refine ⟨thresholdJoin H₁ H₂, thresholdJoin_comparisons hH₁ hH₂, ?_⟩
  intro T hT hFR hfloor hstart sign z hz hready hrooms hextract
  simp only [ready_thresholdJoin] at hready
  obtain ⟨r₁, r₂⟩ := hready
  refine ⟨?_, h₂ T hT sign z hz r₂ hrooms, h₁ T hT hFR hfloor hstart sign z hz r₁ hrooms⟩
  rcases hextract with ⟨_p, hp⟩
  rcases hp with ⟨-, ⟨hroom, -⟩⟩
  obtain ⟨-, -, -, -, hden, hst, -⟩ := hroom
  exact ⟨(hst rfl).1, hden⟩

end Hilbert16.MixedLayers
