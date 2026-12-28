import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fast_flagScaleVector_fixed (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val →
      ((flagScaleStep F B X)^[r + 1] 0) i = ((flagScaleStep F B X)^[r] 0) i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        conv_lhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) (r + 1) 0]
        conv_rhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) r 0]
        change (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r + 1] 0) j + B i)) =
               (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r] 0) j + B i))
        by_cases hfree : i ∈ Set.range F.freeNode
        · rw [dif_pos hfree, dif_pos hfree]
        · rw [dif_neg hfree, dif_neg hfree]
          apply congrArg Complex.exp
          apply congrArg (· + B i)
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hzero : F.coefficient i j = 0
          · simp [hzero]
          · have hlt : i.val < j.val := by
              by_contra hnot
              exact hzero (F.triangular i j (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)))
            have hmj : m ≤ r + j.val := by omega
            rw [ih j hmj]
  funext i
  have hstep : flagScaleStep F B X (flagScaleVector F B X) =
      (flagScaleStep F B X)^[m + 1] 0 :=
    (Function.iterate_succ_apply' (flagScaleStep F B X) m 0).symm
  rw [congrFun hstep i]
  exact hiterate m i (by omega)

private theorem fast_flagScaleStep_fixed (E : FlagChartExtension D) (x : ComplexSpace (n + k)) :
    flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (flagScales E x) = flagScales E x := by
  simpa [flagScales] using fast_flagScaleVector_fixed
    (F := F) (E.background (complexOrdinaryPart x)) (complexFreePart x)

private theorem fast_flagScale_dependent (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp
      (∑ j, (F.coefficient i j : ℂ) * flagScales E x j + E.background (complexOrdinaryPart x) i) := by
  have h := congrFun (fast_flagScaleStep_fixed (F := F) E x) i
  simpa [flagScaleStep, hi] using h.symm

private theorem fast_flagShiftFrom_zero (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (ν : Space m) :
    flagShiftFrom E 0 ν x = Complex.exp
      (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  congr 1

private theorem fast_pointAt_zero_argument {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) (t : Fin (Fintype.card (FastSlotIndex g))) :
    ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t =
      (fastBasePres g Y hω ν hν).argument t x := by
  simp [FlagPresentation.pointAt, FlagPresentation.Early]

private theorem fast_basePres_argument_slot {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) (s : FastSlot m) (hs : s.Valid g) :
    (fastBasePres g Y hω ν hν).argument (fastSlotEquiv g ⟨s, hs⟩) x =
      flagShiftFrom E 0 (fastSlotExponent g ω ν s) x *
        fastSlotFactor g Y ω ν s (complexOrdinaryPart x) := by
  change flagShiftFrom E 0 (fastSlotExponent g ω ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1) x *
      fastSlotFactor g Y ω ν
        ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1 (complexOrdinaryPart x) = _
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩) = ⟨s, hs⟩ :=
    (fastSlotEquiv g).symm_apply_apply ⟨s, hs⟩
  rw [heq]

private theorem fast_dependent_scale_inverse (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Complex.exp (-∑ j : Fin m, (F.coefficient i j : ℂ) * flagScales E x j) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) =
        (flagScales E x i)⁻¹ := by
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  have hscale : Z i = Complex.exp
      (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
    simpa [Z, B] using fast_flagScale_dependent (F := F) E x i hi
  have hsum : (∑ j : Fin m, (F.coefficient i j : ℂ) * Z j) =
      ∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j := rfl
  have hExp : Complex.exp
      (-∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j) *
      Complex.exp (-B i) = (Z i)⁻¹ := by
    rw [← Complex.exp_add]
    have hcombine :
        -(∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j) + -B i =
          -((∑ j : Fin m, (F.coefficient i j : ℂ) * Z j) + B i) := by
      rw [hsum]
      ring
    rw [hcombine, Complex.exp_neg, ← hscale]
  simpa [Z, B] using hExp

private theorem fast_inverse_argument {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (fastBasePres g Y hω ν hν).argument (fastPoleRatio g E).inverseSlot x =
      (flagScales E x g.ratioNode)⁻¹ := by
  have harg := fast_basePres_argument_slot g Y hω ν hν x .inverse trivial
  rw [show (fastPoleRatio g E).inverseSlot = fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩ by
    rfl]
  rw [harg]
  simp only [fastSlotExponent, fastSlotFactor]
  rw [fast_flagShiftFrom_zero E x (F.coefficient g.ratioNode)]
  exact fast_dependent_scale_inverse (F := F) E x g.ratioNode g.ratio_dependent

private theorem fast_thetaNode_argument {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (l : Fin m) (x : ComplexSpace (n + k))
    (hrow : g.clockRow c l ≠ 0) (hlead : l ≠ g.leadingNode c) :
    ((fastBasePres g Y hω ν hν).pointAt 0 x).1
        (fastSlotEquiv g ⟨FastSlot.thetaNode c l, ⟨hrow, hlead⟩⟩) =
      flagScales E x l / flagScales E x (g.leadingNode c) := by
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  have harg := fast_basePres_argument_slot g Y hω ν hν x
    (FastSlot.thetaNode c l) ⟨hrow, hlead⟩
  have hdepLead : g.leadingNode c ∉ Set.range F.freeNode := g.leading_dependent c
  have hdepL : l ∉ Set.range F.freeNode :=
    (A.primary (g.primaryIndex c)).primary_logs l hrow
  have hsLead := fast_flagScale_dependent (F := F) E x (g.leadingNode c) hdepLead
  have hsL := fast_flagScale_dependent (F := F) E x l hdepL
  have hsum :
      (∑ j : Fin m,
        ((F.coefficient (g.leadingNode c) j - F.coefficient l j : ℝ) : ℂ) * Z j) =
        (∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j) -
          (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j) := by
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [fast_pointAt_zero_argument, harg, fast_flagShiftFrom_zero]
  simp only [fastSlotExponent, fastSlotFactor]
  change Complex.exp
      (-∑ j : Fin m,
        ((F.coefficient (g.leadingNode c) j - F.coefficient l j : ℝ) : ℂ) * Z j) *
      Complex.exp (B l - B (g.leadingNode c)) = Z l / Z (g.leadingNode c)
  calc
    _ = Complex.exp
          (-(∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j -
              ∑ j : Fin m, (F.coefficient l j : ℂ) * Z j) +
            (B l - B (g.leadingNode c))) := by
          rw [← Complex.exp_add]
          congr 1
          rw [hsum]
    _ = Complex.exp
          ((∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) -
            (∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j +
              B (g.leadingNode c))) := by
          congr 1
          ring
    _ = Complex.exp
          (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) /
        Complex.exp
          (∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j +
            B (g.leadingNode c)) := by
          rw [Complex.exp_sub]
    _ = Z l / Z (g.leadingNode c) := by rw [← hsL, ← hsLead]

private theorem fast_thetaOrdinary_argument {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    ((fastBasePres g Y hω ν hν).pointAt 0 x).1
        (fastSlotEquiv g ⟨FastSlot.thetaOrdinary c, trivial⟩) =
      (Y.clock c).value (complexOrdinaryPart x) /
        flagScales E x (g.leadingNode c) := by
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  have harg := fast_basePres_argument_slot g Y hω ν hν x
    (FastSlot.thetaOrdinary c) trivial
  have hdepLead : g.leadingNode c ∉ Set.range F.freeNode := g.leading_dependent c
  have hExp := fast_dependent_scale_inverse (F := F) E x (g.leadingNode c) hdepLead
  rw [fast_pointAt_zero_argument, harg, fast_flagShiftFrom_zero]
  simp only [fastSlotExponent, fastSlotFactor]
  change Complex.exp
      (-∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j) *
      ((Y.clock c).value (complexOrdinaryPart x) *
        Complex.exp (-B (g.leadingNode c))) = _
  calc
    _ = (Y.clock c).value (complexOrdinaryPart x) *
        (Complex.exp
          (-∑ j : Fin m, (F.coefficient (g.leadingNode c) j : ℂ) * Z j) *
          Complex.exp (-B (g.leadingNode c))) := by ring
    _ = (Y.clock c).value (complexOrdinaryPart x) * (Z (g.leadingNode c))⁻¹ := by
      rw [hExp]
    _ = (Y.clock c).value (complexOrdinaryPart x) / Z (g.leadingNode c) := by
      simp [div_eq_mul_inv]

private theorem fast_ratio_identity_direct {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (x : ComplexSpace (n + k))
    (hR : flagComplexClock E (A.clockExpression (otherMixedClock d))
      (Y.clock (otherMixedClock d)) x ≠ 0) :
    flagComplexClock E (A.clockExpression d) (Y.clock d) x /
        flagComplexClock E (A.clockExpression (otherMixedClock d))
          (Y.clock (otherMixedClock d)) x =
      g.ratioUnit E (complexOrdinaryPart x) * flagScales E x g.ratioNode *
        (1 + g.theta Y d x) / (1 + g.theta Y (otherMixedClock d) x) := by
  let o := otherMixedClock d
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let a (c : Fin 2) := g.leadingCoeff c
  let S (i : Fin m) := ∑ j : Fin m, (F.coefficient i j : ℂ) * Z j
  have hclock (c : Fin 2) :
      flagComplexClock E (A.clockExpression c) (Y.clock c) x =
        ∑ l : Fin m, (g.clockRow c l : ℂ) * Z l + (Y.clock c).value (complexOrdinaryPart x) := by
    simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
      MixedUnbalancedGeometry.clockRow, g.primary_eq c, Z]
  have ha (c : Fin 2) : (a c : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos c))
  have hZ (c : Fin 2) : Z (g.leadingNode c) ≠ 0 := by
    change flagScales E x (g.leadingNode c) ≠ 0
    rw [fast_flagScale_dependent (F := F) E x (g.leadingNode c) (g.leading_dependent c)]
    exact Complex.exp_ne_zero _
  have hden (c : Fin 2) : (a c : ℂ) * Z (g.leadingNode c) ≠ 0 :=
    mul_ne_zero (ha c) (hZ c)
  have htheta (c : Fin 2) :
      1 + g.theta Y c x =
        flagComplexClock E (A.clockExpression c) (Y.clock c) x /
          ((a c : ℂ) * Z (g.leadingNode c)) := by
    unfold MixedUnbalancedGeometry.theta
    apply (eq_div_iff (hden c)).2
    calc
      _ = (a c : ℂ) * Z (g.leadingNode c) +
          (flagComplexClock E (A.clockExpression c) (Y.clock c) x -
            (a c : ℂ) * Z (g.leadingNode c)) := by
              rw [add_mul, one_mul, div_mul_cancel₀ _ (hden c)]
      _ = flagComplexClock E (A.clockExpression c) (Y.clock c) x := by ring
  have hclockFactor (c : Fin 2) :
      flagComplexClock E (A.clockExpression c) (Y.clock c) x =
        (a c : ℂ) * Z (g.leadingNode c) * (1 + g.theta Y c x) := by
    rw [htheta c]
    calc
      flagComplexClock E (A.clockExpression c) (Y.clock c) x =
          (flagComplexClock E (A.clockExpression c) (Y.clock c) x /
            ((a c : ℂ) * Z (g.leadingNode c))) *
            ((a c : ℂ) * Z (g.leadingNode c)) :=
        (div_mul_cancel₀ _ (hden c)).symm
      _ = (a c : ℂ) * Z (g.leadingNode c) *
          (flagComplexClock E (A.clockExpression c) (Y.clock c) x /
            ((a c : ℂ) * Z (g.leadingNode c))) := by ring
  have hthetaOther : 1 + g.theta Y o x ≠ 0 := by
    intro hz
    have hzero := hclockFactor o
    rw [hz, mul_zero] at hzero
    exact hR hzero
  have hrow : S (g.leadingNode d) = S (g.leadingNode o) + S g.ratioNode := by
    have h := congrArg (fun v : Space m => ∑ j : Fin m, (v j : ℂ) * Z j) g.log_row_tie
    simpa [S, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] using h
  have hsD := fast_flagScale_dependent (F := F) E x (g.leadingNode d) (g.leading_dependent d)
  have hsO := fast_flagScale_dependent (F := F) E x (g.leadingNode o) (g.leading_dependent o)
  have hsK := fast_flagScale_dependent (F := F) E x g.ratioNode g.ratio_dependent
  have hscaleRatio :
      Z (g.leadingNode d) / Z (g.leadingNode o) =
        Z g.ratioNode * Complex.exp
          (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) := by
    calc
      _ = Complex.exp (S (g.leadingNode d) + B (g.leadingNode d)) /
          Complex.exp (S (g.leadingNode o) + B (g.leadingNode o)) := by
            rw [← hsD, ← hsO]
      _ = Complex.exp
          ((S (g.leadingNode d) + B (g.leadingNode d)) -
            (S (g.leadingNode o) + B (g.leadingNode o))) := by
            rw [← Complex.exp_sub]
      _ = Complex.exp (S g.ratioNode + B g.ratioNode) *
          Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) := by
            rw [hrow]
            rw [← Complex.exp_add]
            congr 1
            ring
      _ = Z g.ratioNode * Complex.exp
          (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) := by
            rw [← hsK]
  have hunit :
      g.ratioUnit E (complexOrdinaryPart x) * Z g.ratioNode =
        ((a d / a o : ℝ) : ℂ) *
          (Z (g.leadingNode d) / Z (g.leadingNode o)) := by
    unfold MixedUnbalancedGeometry.ratioUnit
    calc
      _ = ((a d / a o : ℝ) : ℂ) *
          (Z g.ratioNode * Complex.exp
            (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode)) := by
              ring
      _ = ((a d / a o : ℝ) : ℂ) *
          (Z (g.leadingNode d) / Z (g.leadingNode o)) := by rw [hscaleRatio.symm]
  calc
    _ = ((a d : ℂ) * Z (g.leadingNode d) * (1 + g.theta Y d x)) /
        ((a o : ℂ) * Z (g.leadingNode o) * (1 + g.theta Y o x)) := by
          rw [hclockFactor d, hclockFactor o]
    _ = ((a d / a o : ℝ) : ℂ) *
        (Z (g.leadingNode d) / Z (g.leadingNode o)) *
          ((1 + g.theta Y d x) / (1 + g.theta Y o x)) := by
          field_simp [ha o, hZ o, hthetaOther]
          push_cast
          field_simp [ha o]
    _ = g.ratioUnit E (complexOrdinaryPart x) * Z g.ratioNode *
        ((1 + g.theta Y d x) / (1 + g.theta Y o x)) := by
          rw [hunit]
    _ = g.ratioUnit E (complexOrdinaryPart x) * Z g.ratioNode *
        (1 + g.theta Y d x) / (1 + g.theta Y o x) := by ring

private def fastThetaActive {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) (s : FastSlotIndex g) : Prop :=
  match s.1 with
  | .thetaNode c' _ => c' = c
  | .thetaOrdinary c' => c' = c
  | _ => False

private abbrev FastThetaNodeIndex {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) :=
  {l : Fin m // g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c}

private def fastThetaActiveEquiv {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) :
    {s : FastSlotIndex g // fastThetaActive g c s} ≃
      FastThetaNodeIndex g c ⊕ PUnit.{1} := by
  classical
  refine
    { toFun := ?_
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    rcases q with ⟨⟨s, hs⟩, ha⟩
    cases s with
    | thetaNode c' l =>
        have hc : c' = c := by simpa [fastThetaActive] using ha
        exact Sum.inl ⟨l, by simpa [hc] using hs.1, by simpa [hc] using hs.2⟩
    | thetaOrdinary c' =>
        have hc : c' = c := by simpa [fastThetaActive] using ha
        exact Sum.inr PUnit.unit
    | charge => exact False.elim (by simpa [fastThetaActive] using ha)
    | shift => exact False.elim (by simpa [fastThetaActive] using ha)
    | shiftNode l => exact False.elim (by simpa [fastThetaActive] using ha)
    | shiftOrdinary => exact False.elim (by simpa [fastThetaActive] using ha)
    | inverse => exact False.elim (by simpa [fastThetaActive] using ha)
    | leadInverse c' => exact False.elim (by simpa [fastThetaActive] using ha)
  · intro q
    cases q with
    | inl l => exact ⟨⟨FastSlot.thetaNode c l.1, l.2⟩, by simp [fastThetaActive]⟩
    | inr _ => exact ⟨⟨FastSlot.thetaOrdinary c, trivial⟩, by simp [fastThetaActive]⟩
  · intro q
    rcases q with ⟨⟨s, hs⟩, ha⟩
    cases s with
    | thetaNode c' l =>
        have hc : c' = c := by simpa [fastThetaActive] using ha
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun c₀ => FastSlot.thetaNode c₀ l) hc.symm
    | thetaOrdinary c' =>
        have hc : c' = c := by simpa [fastThetaActive] using ha
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg FastSlot.thetaOrdinary hc.symm
    | charge => exact False.elim (by simpa [fastThetaActive] using ha)
    | shift => exact False.elim (by simpa [fastThetaActive] using ha)
    | shiftNode l => exact False.elim (by simpa [fastThetaActive] using ha)
    | shiftOrdinary => exact False.elim (by simpa [fastThetaActive] using ha)
    | inverse => exact False.elim (by simpa [fastThetaActive] using ha)
    | leadInverse c' => exact False.elim (by simpa [fastThetaActive] using ha)
  · intro q
    cases q with
    | inl l => rfl
    | inr u => cases u; rfl

private theorem fast_thetaNode_support_sum {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) (Z : Fin m → ℂ) :
    (∑ l : FastThetaNodeIndex g c,
        (g.clockRow c l.1 : ℂ) * Z l.1) =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) -
        (g.clockRow c (g.leadingNode c) : ℂ) * Z (g.leadingNode c) := by
  classical
  let lead := g.leadingNode c
  let term : Fin m → ℂ := fun l => (g.clockRow c l : ℂ) * Z l
  let p : Fin m → Prop := fun l => g.clockRow c l ≠ 0 ∧ l ≠ lead
  have hfilter :
      (∑ l : FastThetaNodeIndex g c, term l.1) =
        ∑ l ∈ Finset.univ.filter p, term l := by
    exact (Finset.sum_subtype (s := Finset.univ.filter p) (p := p)
      (fun l => by simp) term).symm
  have hmask (l : Fin m) :
      (if p l then term l else 0) = (if l = lead then 0 else term l) := by
    by_cases hlead : l = lead
    · simp [p, hlead]
    · by_cases hzero : g.clockRow c l = 0
      · simp [p, hlead, hzero, term]
      · simp [p, hlead, hzero]
  have hrem :
      (∑ l : Fin m, if l = lead then 0 else term l) =
        ∑ l ∈ Finset.univ.erase lead, term l := by
    calc
      _ = ∑ l : Fin m, if l ≠ lead then term l else 0 := by
        apply Finset.sum_congr rfl
        intro l hl
        by_cases h : l = lead <;> simp [h]
      _ = ∑ l ∈ Finset.univ.filter (fun l : Fin m => l ≠ lead), term l := by
        rw [Finset.sum_filter]
      _ = ∑ l ∈ Finset.univ.erase lead, term l := by
        rw [Finset.filter_ne']
  have herase := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) term
    (Finset.mem_univ lead)
  have hsub :
      (∑ l ∈ Finset.univ.erase lead, term l) =
        (∑ l : Fin m, term l) - term lead := by
    calc
      _ = ((∑ l ∈ Finset.univ.erase lead, term l) + term lead) - term lead := by ring
      _ = (∑ l : Fin m, term l) - term lead := by rw [herase]
  calc
    _ = ∑ l ∈ Finset.univ.filter p, term l := hfilter
    _ = ∑ l : Fin m, if p l then term l else 0 := by rw [Finset.sum_filter]
    _ = ∑ l : Fin m, if l = lead then 0 else term l := by
      apply Finset.sum_congr rfl
      intro l hl
      exact hmask l
    _ = ∑ l ∈ Finset.univ.erase lead, term l := hrem
    _ = (∑ l : Fin m, term l) - term lead := hsub

private theorem fast_theta_correction_sum {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    (∑ t : Fin (fastBasePres g Y hω ν hν).count,
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t) = g.theta Y c x := by
  classical
  let P := fastBasePres g Y hω ν hν
  let e := fastSlotEquiv g
  let Z := flagScales E x
  let lead := g.leadingNode c
  let den : ℂ := (g.leadingCoeff c : ℂ) * Z lead
  let R := (Y.clock c).value (complexOrdinaryPart x)
  let f : FastSlotIndex g → ℂ := fun s =>
    fastThetaCoeff g c s.1 * (P.pointAt 0 x).1 (e s)
  have hreindex :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)),
        fastThetaCoeff g c (e.symm t).1 * (P.pointAt 0 x).1 t) = ∑ s, f s := by
    simpa [f, e] using (e.symm.sum_comp f)
  have hzero :
      (∑ s : {s : FastSlotIndex g // ¬ fastThetaActive g c s}, f s.1) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    rcases q with ⟨⟨s, hs⟩, hnot⟩
    cases s with
    | thetaNode c' l =>
        by_cases hc : c' = c
        · simp [fastThetaActive, hc] at hnot
        · simp [f, fastThetaCoeff, hc]
    | thetaOrdinary c' =>
        by_cases hc : c' = c
        · simp [fastThetaActive, hc] at hnot
        · simp [f, fastThetaCoeff, hc]
    | charge => simp [f, fastThetaCoeff]
    | shift => simp [f, fastThetaCoeff]
    | shiftNode l => simp [f, fastThetaCoeff]
    | shiftOrdinary => simp [f, fastThetaCoeff]
    | inverse => simp [f, fastThetaCoeff]
    | leadInverse c' => simp [f, fastThetaCoeff]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fastThetaActive g c) f
  have hactive :
      (∑ s : {s : FastSlotIndex g // fastThetaActive g c s}, f s.1) = ∑ s, f s := by
    simpa [hzero] using hsplit
  let eA := fastThetaActiveEquiv g c
  have hactiveReindex :
      (∑ q : {s : FastSlotIndex g // fastThetaActive g c s}, f q.1) =
        (∑ l : FastThetaNodeIndex g c, f (eA.symm (Sum.inl l)).1) +
          f (eA.symm (Sum.inr PUnit.unit : FastThetaNodeIndex g c ⊕ PUnit.{1})).1 := by
    calc
      _ = ∑ q : FastThetaNodeIndex g c ⊕ PUnit.{1}, f (eA.symm q).1 := by
        simpa [eA] using (eA.sum_comp (fun q => f (eA.symm q).1))
      _ = _ := by simp
  have hnode (l : FastThetaNodeIndex g c) :
      f (eA.symm (Sum.inl l)).1 =
        ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) *
          (Z l.1 / Z lead) := by
    change fastThetaCoeff g c (FastSlot.thetaNode c l.1) *
      (P.pointAt 0 x).1
        (e ⟨FastSlot.thetaNode c l.1, l.2⟩) = _
    simp only [fastThetaCoeff, if_pos rfl]
    rw [fast_thetaNode_argument g Y hω ν hν c l.1 x l.2.1 l.2.2]
    rfl
  have hordinary :
      f (eA.symm (Sum.inr PUnit.unit)).1 =
        (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
          ((Y.clock c).value (complexOrdinaryPart x) / Z lead) := by
    change fastThetaCoeff g c (FastSlot.thetaOrdinary c) *
      (P.pointAt 0 x).1
        (e ⟨FastSlot.thetaOrdinary c, trivial⟩) = _
    simp only [fastThetaCoeff, if_pos rfl]
    rw [fast_thetaOrdinary_argument g Y hω ν hν c x]
    rfl
  have hnodeSum :
      (∑ l : FastThetaNodeIndex g c, f (eA.symm (Sum.inl l)).1) =
        ∑ l : FastThetaNodeIndex g c,
          ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead) := by
    apply Finset.sum_congr rfl
    intro l hl
    exact hnode l
  have ha : (g.leadingCoeff c : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos c))
  have hZ : Z lead ≠ 0 := by
    change flagScales E x (g.leadingNode c) ≠ 0
    rw [fast_flagScale_dependent (F := F) E x (g.leadingNode c) (g.leading_dependent c)]
    exact Complex.exp_ne_zero _
  have hden : den ≠ 0 := mul_ne_zero ha hZ
  have hnodeTerm (l : FastThetaNodeIndex g c) : den *
        (((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead)) =
          (g.clockRow c l.1 : ℂ) * Z l.1 := by
    simp only [den]
    field_simp [ha, hZ]
    push_cast
    calc
      _ = (g.clockRow c l.1 : ℂ) *
          ((g.leadingCoeff c : ℂ) * (g.leadingCoeff c : ℂ)⁻¹) * Z l.1 := by ac_rfl
      _ = (g.clockRow c l.1 : ℂ) * Z l.1 := by
        rw [mul_inv_cancel₀ ha]
        simp
        all_goals exact mul_comm _ _
      _ = Z l.1 * (g.clockRow c l.1 : ℂ) :=
        mul_comm (g.clockRow c l.1 : ℂ) (Z l.1)
  have hnodeScaled :
      den * (∑ l : FastThetaNodeIndex g c,
          ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead)) =
        (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) -
          (g.clockRow c lead : ℂ) * Z lead := by
    calc
      _ = ∑ l : FastThetaNodeIndex g c,
          (((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) *
            (Z l.1 / Z lead)) * den := by
            calc
              _ = (∑ l : FastThetaNodeIndex g c,
                  ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) *
                    (Z l.1 / Z lead)) * den := by ring
              _ = _ := by rw [Finset.sum_mul]
      _ = ∑ l : FastThetaNodeIndex g c, den *
          (((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead)) := by
            apply Finset.sum_congr rfl
            intro l hl
            ring
      _ = ∑ l : FastThetaNodeIndex g c, Z l.1 * (g.clockRow c l.1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro l hl
            calc
              _ = (g.clockRow c l.1 : ℂ) * Z l.1 := hnodeTerm l
              _ = Z l.1 * (g.clockRow c l.1 : ℂ) :=
                mul_comm (g.clockRow c l.1 : ℂ) (Z l.1)
      _ = (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) -
          (g.clockRow c lead : ℂ) * Z lead := by
            calc
              _ = ∑ l : FastThetaNodeIndex g c, (g.clockRow c l.1 : ℂ) * Z l.1 := by
                    apply Finset.sum_congr rfl
                    intro l hl
                    exact mul_comm (Z l.1) (g.clockRow c l.1 : ℂ)
              _ = _ := fast_thetaNode_support_sum g c Z
  have hordinaryScaled :
      den * ((((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) * (R / Z lead)) = R := by
    simp only [den]
    field_simp [ha, hZ]
    push_cast
    field_simp [ha] <;> ring
  have hclock :
      flagComplexClock E (A.clockExpression c) (Y.clock c) x =
        (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) + R := by
    simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
      MixedUnbalancedGeometry.clockRow, g.primary_eq c, R, Z]
  have hscaled :
      den * ((∑ l : FastThetaNodeIndex g c,
          ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead)) +
            (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) * (R / Z lead)) =
        flagComplexClock E (A.clockExpression c) (Y.clock c) x - den := by
    rw [mul_add, hnodeScaled, hordinaryScaled, hclock]
    simp [den, lead, MixedUnbalancedGeometry.leadingCoeff,
      MixedUnbalancedGeometry.clockRow]
    <;> ring
  have hthetaSum :
      (∑ l : FastThetaNodeIndex g c,
          ((g.clockRow c l.1 / g.leadingCoeff c : ℝ) : ℂ) * (Z l.1 / Z lead)) +
        (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) * (R / Z lead) = g.theta Y c x := by
    unfold MixedUnbalancedGeometry.theta
    apply (eq_div_iff hden).2
    simpa [mul_comm] using hscaled
  calc
    _ = ∑ s, f s := hreindex
    _ = ∑ s : {s : FastSlotIndex g // fastThetaActive g c s}, f s.1 := hactive.symm
    _ = _ := by rw [hactiveReindex, hnodeSum, hordinary, hthetaSum]

/-- Before extraction the retained fast ratio is the physical clock ratio.
Source: `08-mixed.tex:105–127,536–553`. -/
theorem fastPoleRatio_value_initial {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E) {ω : ℝ}
    (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hR : flagComplexClock E (A.clockExpression (otherMixedClock d)) (Y.clock (otherMixedClock d)) x ≠ 0) :
    (fastPoleRatio g E).value ((fastBasePres g Y hω ν hν).pointAt 0 x) =
      flagComplexClock E (A.clockExpression d) (Y.clock d) x /
        flagComplexClock E (A.clockExpression (otherMixedClock d)) (Y.clock (otherMixedClock d)) x := by
  let o := otherMixedClock d
  have hnum := fast_theta_correction_sum g Y hω ν hν d x
  have hden := fast_theta_correction_sum g Y hω ν hν o x
  have hInv :
      ((fastBasePres g Y hω ν hν).pointAt 0 x).1
          (fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩) =
        (flagScales E x g.ratioNode)⁻¹ := by
    rw [fast_pointAt_zero_argument]
    exact fast_inverse_argument g Y hω ν hν x
  have ha : (g.leadingCoeff o : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos o))
  have hZlead : flagScales E x (g.leadingNode o) ≠ 0 := by
    rw [fast_flagScale_dependent (F := F) E x (g.leadingNode o) (g.leading_dependent o)]
    exact Complex.exp_ne_zero _
  have hleading :
      (g.leadingCoeff o : ℂ) * flagScales E x (g.leadingNode o) ≠ 0 :=
    mul_ne_zero ha hZlead
  have hthetaOther : 1 + g.theta Y o x ≠ 0 := by
    intro hzero
    have hfactor :
        flagComplexClock E (A.clockExpression o) (Y.clock o) x =
          (g.leadingCoeff o : ℂ) * flagScales E x (g.leadingNode o) *
            (1 + g.theta Y o x) := by
      unfold MixedUnbalancedGeometry.theta
      field_simp [hleading]
      ring
    rw [hzero, mul_zero] at hfactor
    exact hR hfactor
  change g.ratioUnit E ((fastBasePres g Y hω ν hν).pointAt 0 x).2 *
    (1 + ∑ t : Fin (fastBasePres g Y hω ν hν).count,
      fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t) /
    (((fastBasePres g Y hω ν hν).pointAt 0 x).1
        (fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩) *
      (1 + ∑ t : Fin (fastBasePres g Y hω ν hν).count,
        fastThetaCoeff g o ((fastSlotEquiv g).symm t).1 *
          ((fastBasePres g Y hω ν hν).pointAt 0 x).1 t)) = _
  rw [show ((fastBasePres g Y hω ν hν).pointAt 0 x).2 = complexOrdinaryPart x by rfl]
  rw [hnum, hden, hInv]
  calc
    _ = g.ratioUnit E (complexOrdinaryPart x) * flagScales E x g.ratioNode *
        (1 + g.theta Y d x) / (1 + g.theta Y o x) := by
          field_simp [show flagScales E x g.ratioNode ≠ 0 from by
            rw [fast_flagScale_dependent (F := F) E x g.ratioNode g.ratio_dependent]
            exact Complex.exp_ne_zero _, hthetaOther]
          <;> ring
    _ = flagComplexClock E (A.clockExpression d) (Y.clock d) x /
          flagComplexClock E (A.clockExpression o) (Y.clock o) x :=
        (fast_ratio_identity_direct g Y x hR).symm

end Hilbert16.MixedLayers
