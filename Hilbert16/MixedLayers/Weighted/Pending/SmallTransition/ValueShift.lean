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
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The small-damping presentation value at a shifted base point, in closed form
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Write `Y := fastChartData A`, `E := fastExtension D`, `y := (smallBasePres g Y ν hν).pointAt 0 x`,
`z := smallSlotShift g ν v.1 y.1`, `(L', W') := q.1` (clock `0` is `L`, clock `1` is `W`; `point` and
`fastCoefficientPoint` unfold to the same layout, so `fastCoefficientPoint Y y.2 + v.2 = q.2`; `y.2 =
complexOrdinaryPart x`). Unfold `smallValueShift`, `smallBaseValueAt` (`if_pos hνS`, stage `false`). Slot values, as
the private fast lemmas of `FastTransitionShifted.lean:581–1125` (`fast_pointAt_zero_slot`, `fastSlotAt_shift_slotShift`,
`fastSlotAt_leadInverse_pointAt_zero`, `fastThetaCoeff_sum_slotShift_pointAt_zero`,
`fastPoleRatio_value_slotShift_pointAt_zero`), restated here for `smallBasePres` (its non-charge exponents and factors
are `fastSlotExponent g ω ν s`, `fastSlotFactor g Y ω ν s` with `ω = smallOmega S`, and `smallSlotShift` is
`fastSlotShift g ω ν` off the charge slot): (1) `fastSlotAt g z .shift = exp (-ω W')`; (2) `1 + smallTheta g c z =
(clock c + v_c) / (A_c Z_lead c)` and `fastSlotAt g z (.leadInverse c) = (Z_lead c)⁻¹`, so `A_c (1 + θ_c) =
clock'_c · Z_lead⁻¹` (with `flagScales_dependent_eq` for `Z_lead`); (3) `(fastPoleRatio g E).value (z, y.2) = L'/W'`,
and `smallInverseRatio g E (z, y.2) = ((fastPoleRatio g E).value (z, y.2))⁻¹` (the two are `B₀/A₀` and `A₀/B₀`,
`inv_div`; no nonvanishing needed), hence `= W'/L'`; (4) the charge slot is
`exp (-ν' L' + σ ω W') · Z_lead^P` (`smallSlotExponent .charge`, `smallSlotFactor .charge`, `flagScales_dependent_eq`
for the leading node, `Complex.exp_nat_mul`; `ν' = fastChargeWeight ν`). Then for `ν ≠ 0` (`ν' = ν`, `s =
mixedSmallInverseShift S ν = 2 cb`, `P = smallLeadPower S ν = cb - 1 + s`, `l < cb` so `P - (l + s) = cb - 1 - l`):
`smallChargeFactor · smallClockPrefactor l = e^{-νL'+σωW'} Z^P · (L' Z⁻¹)^{l+s} · Z^{-(P-l-s)} · W'^{-s} =
e^{-νL'+σωW'} L'^l (L'/W')^s` (`(A_R (1+θ_R))⁻¹ Z_R⁻¹ = W'⁻¹` also when `W' = 0`). For `ν = 0`: `smallChargeFactor = 1`,
`cb = 1`, `s = σ = P = 0`, `l = 0`, both sides `1`. -/
private theorem smallVS_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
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
          simp [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

private theorem smallVS_flagScales_dependent {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (smallVS_flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem smallVS_other_zero : otherMixedClock 0 = 1 := by
  simp [otherMixedClock]

private theorem smallVS_clockShift_zero (w : ℂ × ℂ) : fastClockShift w 0 = w.1 := by
  simp [fastClockShift]

private theorem smallVS_clockShift_one (w : ℂ × ℂ) : fastClockShift w 1 = w.2 := by
  simp [fastClockShift]

private theorem smallVS_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem smallVS_slot_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) (s : FastSlotIndex g) :
    ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales E x l) *
        smallSlotFactor g Y ν s.1 (complexOrdinaryPart x) := by
  have h0 : ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g s) =
      (smallBasePres g Y ν hν).argument (fastSlotEquiv g s) x := by
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  rw [h0]
  change flagShiftFrom E 0 (smallSlotExponent g ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) x *
    smallSlotFactor g Y ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1 (complexOrdinaryPart x) = _
  rw [(fastSlotEquiv g).symm_apply_apply]
  rfl

private theorem smallVS_shift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    fastSlotAt g ((smallBasePres g Y ν hν).pointAt 0 x).1 .shift trivial =
      Complex.exp (-((smallOmega S : ℝ) : ℂ) *
        flagComplexClock E (A.clockExpression (otherMixedClock d))
          (Y.clock (otherMixedClock d)) x) := by
  unfold fastSlotAt
  rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.shift, trivial⟩,
    smallVS_clock_decompose g Y (otherMixedClock d) x]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

private theorem smallVS_charge_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    fastSlotAt g ((smallBasePres g Y ν hν).pointAt 0 x).1 .charge trivial =
      Complex.exp (-(fastChargeWeight ν : ℂ) * flagComplexClock E (A.clockExpression d) (Y.clock d) x +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
          flagComplexClock E (A.clockExpression (otherMixedClock d))
            (Y.clock (otherMixedClock d)) x) *
        flagScales E x (g.leadingNode d) ^ smallLeadPower S ν := by
  have hdep := smallVS_flagScales_dependent (E := E) x (g.leading_dependent d)
  unfold fastSlotAt
  rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.charge, trivial⟩,
    smallVS_clock_decompose g Y d x, smallVS_clock_decompose g Y (otherMixedClock d) x, hdep,
    ← Complex.exp_nat_mul]
  simp only [smallSlotExponent, smallSlotFactor, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ratCast]
  simp only [← Complex.exp_add]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private theorem smallVS_leadInverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) (c : Fin 2) :
    fastSlotAt g ((smallBasePres g Y ν hν).pointAt 0 x).1 (.leadInverse c) trivial =
      (flagScales E x (g.leadingNode c))⁻¹ := by
  unfold fastSlotAt
  rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.leadInverse c, trivial⟩]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  have hdep := smallVS_flagScales_dependent (E := E) x (g.leading_dependent c)
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem smallVS_inverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
      (flagScales E x g.ratioNode)⁻¹ := by
  change ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g ⟨.inverse, trivial⟩) = _
  rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.inverse, trivial⟩]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  have hdep := smallVS_flagScales_dependent (E := E) x g.ratio_dependent
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem smallVS_theta_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (c : Fin 2) (x : ComplexSpace (n + k)) :
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g Y ν hν).pointAt 0 x).1 t) =
      flagComplexClock E (A.clockExpression c) (Y.clock c) x /
        ((g.leadingCoeff c : ℂ) * flagScales E x (g.leadingNode c)) := by
  classical
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let R := (Y.clock c).value (complexOrdinaryPart x)
  let lead := g.leadingNode c
  let a := g.leadingCoeff c
  let den : ℂ := (a : ℂ) * Z lead
  let y := ((smallBasePres g Y ν hν).pointAt 0 x).1
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos c))
  have hZlead_eq := smallVS_flagScales_dependent (E := E) x (g.leading_dependent c)
  have hZlead : Z lead ≠ 0 := by
    dsimp [Z, lead]
    rw [hZlead_eq]
    exact Complex.exp_ne_zero _
  have hden : den ≠ 0 := mul_ne_zero ha hZlead
  have hnode : ∀ (l : Fin m) (hl : g.clockRow c l ≠ 0 ∧ l ≠ lead),
      fastThetaCoeff g c (.thetaNode c l) * y (fastSlotEquiv g ⟨.thetaNode c l, hl⟩) =
        ((g.clockRow c l : ℂ) * Z l) / den := by
    intro l hl
    have hdepL : l ∉ Set.range F.freeNode :=
      (A.primary (g.primaryIndex c)).primary_logs l hl.1
    have hZl := smallVS_flagScales_dependent (E := E) x hdepL
    dsimp [y]
    rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.thetaNode c l, hl⟩]
    simp only [fastThetaCoeff, smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor,
      Pi.sub_apply, Complex.ofReal_div]
    have hsum :
        (∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) =
          (∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) -
            (∑ j : Fin m, (F.coefficient l j : ℂ) * Z j) := by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    have hexp :
        Complex.exp (-∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) *
          Complex.exp (B l - B lead) = Z l / Z lead := by
      calc
        _ = Complex.exp ((-∑ j : Fin m, ((F.coefficient lead j - F.coefficient l j : ℝ) : ℂ) * Z j) +
              (B l - B lead)) := by rw [← Complex.exp_add]
        _ = Complex.exp ((∑ j : Fin m, (F.coefficient l j : ℂ) * Z j + B l) -
              (∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j + B lead)) := by
          congr 1; rw [hsum]; ring
        _ = Z l / Z lead := by
          rw [Complex.exp_sub]
          dsimp [Z, B, lead]
          rw [← hZl, ← hZlead_eq]
    rw [hexp]
    dsimp [den, a]
    exact div_mul_div_comm _ _ _ _
  let s_ord : FastSlotIndex g := ⟨.thetaOrdinary c, trivial⟩
  have hord : fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g s_ord) = R / den := by
    dsimp [y, s_ord]
    rw [smallVS_slot_pointAt_zero g Y ν hν x ⟨.thetaOrdinary c, trivial⟩]
    simp only [fastThetaCoeff, smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor,
      Complex.ofReal_inv]
    have hexp :
        Complex.exp (-∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) *
          (R * Complex.exp (-B lead)) = R * (Z lead)⁻¹ := by
      calc
        _ = R * (Complex.exp (-∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j) *
              Complex.exp (-B lead)) := by ring
        _ = R * Complex.exp (-(∑ j : Fin m, (F.coefficient lead j : ℂ) * Z j + B lead)) := by
          rw [← Complex.exp_add]; congr 2; ring
        _ = R * (Z lead)⁻¹ := by
          rw [Complex.exp_neg]
          dsimp [Z, B, lead]
          rw [← hZlead_eq]
    rw [hexp]
    dsimp [den, a]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hterm : ∀ s : FastSlotIndex g,
      fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) =
      (∑ l : Fin m, if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
        if s = s_ord then R / den else 0 := by
    intro s
    have hso : s = s_ord ↔ s.1 = .thetaOrdinary c :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [hso]
    rcases s with ⟨sv, hsv⟩
    cases sv with
    | thetaNode c' l =>
      by_cases hc : c = c'
      · subst hc
        have hl : g.clockRow c l ≠ 0 ∧ l ≠ lead := hsv
        have : (⟨FastSlot.thetaNode c l, hsv⟩ : FastSlotIndex g) = ⟨.thetaNode c l, hl⟩ := rfl
        rw [this]
        simp [hnode l hl]
      · simp [fastThetaCoeff, Ne.symm hc]
    | thetaOrdinary c' =>
      by_cases hc : c = c'
      · subst hc
        calc
          fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g ⟨.thetaOrdinary c, hsv⟩)
            = fastThetaCoeff g c (.thetaOrdinary c) * y (fastSlotEquiv g s_ord) := rfl
          _ = R / den := hord
          _ = (∑ l : Fin m, if (⟨FastSlot.thetaOrdinary c, hsv⟩ : FastSlotIndex g).1 = .thetaNode c l then
                ((g.clockRow c l : ℂ) * Z l) / den else 0) +
              if (⟨FastSlot.thetaOrdinary c, hsv⟩ : FastSlotIndex g).1 = .thetaOrdinary c then R / den else 0 := by
            simp
      · simp [fastThetaCoeff, Ne.symm hc]
    | _ => simp [fastThetaCoeff]
  have hinner : ∀ l : Fin m,
      (∑ s : FastSlotIndex g,
          if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) =
        if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den := by
    intro l
    by_cases hlead : l = lead
    · subst hlead
      have hnot : ∀ s : FastSlotIndex g, s.1 ≠ .thetaNode c lead := by
        rintro ⟨sv, hsv⟩ h
        cases sv <;> cases h
        exact hsv.2 rfl
      simp [hnot]
    · by_cases hrow : g.clockRow c l = 0
      · simp [hlead, hrow]
      · let s_l : FastSlotIndex g := ⟨.thetaNode c l, ⟨hrow, hlead⟩⟩
        have hiff : ∀ s : FastSlotIndex g, s.1 = .thetaNode c l ↔ s = s_l :=
          fun s => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp_rw [hiff]
        rw [Finset.sum_ite_eq' Finset.univ s_l]
        simp [hlead]
  have hreindex :
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) := by
    simpa using (fastSlotEquiv g).symm.sum_comp
      (fun s : FastSlotIndex g => fastThetaCoeff g c s.1 * y (fastSlotEquiv g s))
  have hsum_split :
      1 + (∑ l : Fin m, if l = lead then (0 : ℂ) else ((g.clockRow c l : ℂ) * Z l) / den) =
        (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den := by
    have h1 : (1 : ℂ) = ∑ l : Fin m, if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ lead]
      simp only [Finset.mem_univ, ite_true]
      have hlead_row : g.clockRow c lead = a := rfl
      rw [hlead_row]
      exact (div_self hden).symm
    calc
      1 + (∑ l : Fin m, if l = lead then (0 : ℂ) else ((g.clockRow c l : ℂ) * Z l) / den) =
        (∑ l : Fin m, if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
          (∑ l : Fin m, if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den) := by
        rw [← h1]
      _ = ∑ l : Fin m, ((if l = lead then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
            (if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den)) := by
        rw [← Finset.sum_add_distrib]
      _ = ∑ l : Fin m, ((g.clockRow c l : ℂ) * Z l) / den := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : l = lead <;> simp [h]
      _ = (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den := by
        rw [← Finset.sum_div]
  calc
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t) =
      1 + ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (fastSlotEquiv g s) := by
        rw [hreindex]
    _ = 1 + ∑ s : FastSlotIndex g,
        ((∑ l : Fin m, if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
          if s = s_ord then R / den else 0) := by
        rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    _ = 1 + ((∑ l : Fin m, ∑ s : FastSlotIndex g,
          if s.1 = .thetaNode c l then ((g.clockRow c l : ℂ) * Z l) / den else 0) +
        ∑ s : FastSlotIndex g, if s = s_ord then R / den else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (1 + ∑ l : Fin m, if l = lead then 0 else ((g.clockRow c l : ℂ) * Z l) / den) +
        R / den := by
        rw [Finset.sum_congr rfl (fun l _ => hinner l), Finset.sum_ite_eq' Finset.univ s_ord]
        simp [add_assoc]
    _ = (∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) / den + R / den := by
        rw [hsum_split]
    _ = ((∑ l : Fin m, (g.clockRow c l : ℂ) * Z l) + R) / den := by
        rw [← add_div]
    _ = _ := by rw [← smallVS_clock_decompose g Y c x]

private theorem smallVS_thetaCoeff_sum_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (v : ℂ × ℂ) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * smallSlotShift g ν v z t) =
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t) +
        (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
          (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial) := by
  classical
  let t_ord : Fin (Fintype.card (FastSlotIndex g)) :=
    fastSlotEquiv g ⟨.thetaOrdinary c, trivial⟩
  have hterm : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * smallSlotShift g ν v z t =
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
        if t = t_ord then
          (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
            (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial)
        else 0 := by
    intro t
    rcases hst : (fastSlotEquiv g).symm t with ⟨s, hs⟩
    have ht_iff : t = t_ord ↔ s = .thetaOrdinary c := by
      constructor
      · intro h
        have h1 : (fastSlotEquiv g).symm t = ⟨.thetaOrdinary c, trivial⟩ := by
          rw [h]
          exact (fastSlotEquiv g).symm_apply_apply (⟨.thetaOrdinary c, trivial⟩ : FastSlotIndex g)
        rw [hst] at h1
        exact congrArg Subtype.val h1
      · intro h
        subst h
        have h1 : (fastSlotEquiv g).symm t = (fastSlotEquiv g).symm t_ord := by
          rw [hst]
          exact ((fastSlotEquiv g).symm_apply_apply (⟨.thetaOrdinary c, trivial⟩ : FastSlotIndex g)).symm
        exact (fastSlotEquiv g).symm.injective h1
    simp only [ht_iff]
    cases s with
    | thetaNode c' l =>
      by_cases hc : c' = c <;> simp [smallSlotShift, fastSlotShift, hst, fastThetaCoeff, hc]
    | thetaOrdinary c' =>
      by_cases hc : c' = c
      · subst hc
        simp [smallSlotShift, fastSlotShift, hst, fastThetaCoeff, mul_add]
      · simp [smallSlotShift, fastSlotShift, hst, fastThetaCoeff, hc]
    | _ => simp [smallSlotShift, fastSlotShift, hst, fastThetaCoeff]
  calc
    (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * smallSlotShift g ν v z t) =
      ∑ t, (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * z t +
        if t = t_ord then
          (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ) *
            (fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial)
        else 0) := Finset.sum_congr rfl (fun t _ => hterm t)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t_ord]; simp

private theorem smallVS_theta_slotShift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (c : Fin 2)
    (x : ComplexSpace (n + k)) :
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 t) =
      (flagComplexClock E (A.clockExpression c) (Y.clock c) x + fastClockShift v c) /
        ((g.leadingCoeff c : ℂ) * flagScales E x (g.leadingNode c)) := by
  rw [smallVS_thetaCoeff_sum_slotShift g ν v c ((smallBasePres g Y ν hν).pointAt 0 x).1, ← add_assoc,
    smallVS_theta_pointAt_zero g Y ν hν c x, smallVS_leadInverse_pointAt_zero g Y ν hν x c,
    Complex.ofReal_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem smallVS_shift_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (smallSlotShift g ν v z) .shift trivial =
      fastSlotAt g z .shift trivial *
        Complex.exp (-((smallOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock d)) := by
  unfold fastSlotAt smallSlotShift fastSlotShift
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [heq]

private theorem smallVS_charge_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (smallSlotShift g ν v z) .charge trivial =
      fastSlotAt g z .charge trivial *
        Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
            fastClockShift v (otherMixedClock d)) := by
  unfold fastSlotAt smallSlotShift
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.charge, trivial⟩) = ⟨.charge, trivial⟩ :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [heq]

private theorem smallVS_leadInverse_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (v : ℂ × ℂ) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g (smallSlotShift g ν v z) (.leadInverse c) trivial =
      fastSlotAt g z (.leadInverse c) trivial := by
  unfold fastSlotAt smallSlotShift fastSlotShift
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.leadInverse c, trivial⟩) =
      ⟨.leadInverse c, trivial⟩ :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [heq]

private theorem smallVS_leadInverse_shifted {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (x : ComplexSpace (n + k)) (c : Fin 2) :
    fastSlotAt g (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1)
        (.leadInverse c) trivial =
      (flagScales E x (g.leadingNode c))⁻¹ := by
  rw [smallVS_leadInverse_slotShift g ν v c ((smallBasePres g Y ν hν).pointAt 0 x).1,
    smallVS_leadInverse_pointAt_zero g Y ν hν x c]

private theorem smallVS_inverse_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  unfold smallSlotShift fastSlotShift
  have hinv : (fastSlotEquiv g).symm (fastPoleRatio g E).inverseSlot =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [hinv]

private theorem smallVS_value_slotShift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (x : ComplexSpace (n + k)) :
    (fastPoleRatio g E).value
        (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1,
          complexOrdinaryPart x) =
      (flagComplexClock E (A.clockExpression d) (Y.clock d) x + fastClockShift v d) /
        (flagComplexClock E (A.clockExpression (otherMixedClock d))
            (Y.clock (otherMixedClock d)) x +
          fastClockShift v (otherMixedClock d)) := by
  let o := otherMixedClock d
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let S_row (i : Fin m) := ∑ j : Fin m, (F.coefficient i j : ℂ) * Z j
  have hrow : S_row (g.leadingNode d) = S_row (g.leadingNode o) + S_row g.ratioNode := by
    have h := congrArg (fun u : Space m => ∑ j : Fin m, (u j : ℂ) * Z j) g.log_row_tie
    simpa [S_row, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] using h
  have hsD := smallVS_flagScales_dependent (E := E) x (g.leading_dependent d)
  have hsO := smallVS_flagScales_dependent (E := E) x (g.leading_dependent o)
  have hsK := smallVS_flagScales_dependent (E := E) x g.ratio_dependent
  have hexp_tie :
      Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) *
        Z (g.leadingNode o) * Z g.ratioNode = Z (g.leadingNode d) := by
    dsimp [Z, B]
    rw [hsO, hsK, hsD, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    change (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) +
        (S_row (g.leadingNode o) + B (g.leadingNode o)) +
        (S_row g.ratioNode + B g.ratioNode) =
      S_row (g.leadingNode d) + B (g.leadingNode d)
    rw [hrow]
    ring
  have haO : (g.leadingCoeff o : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos o))
  have haD : (g.leadingCoeff d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (g.leading_pos d))
  have hZO : Z (g.leadingNode o) ≠ 0 := by
    dsimp [Z]; rw [hsO]; exact Complex.exp_ne_zero _
  have hZK : Z g.ratioNode ≠ 0 := by
    dsimp [Z]; rw [hsK]; exact Complex.exp_ne_zero _
  have htie :
      g.ratioUnit E (complexOrdinaryPart x) *
        ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode) =
      (g.leadingCoeff d : ℂ) * Z (g.leadingNode d) := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [Complex.ofReal_div]
    calc
      ((g.leadingCoeff d : ℂ) / (g.leadingCoeff o : ℂ) *
          Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode)) *
          ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode) =
        ((g.leadingCoeff d : ℂ) / (g.leadingCoeff o : ℂ) * (g.leadingCoeff o : ℂ)) *
          (Complex.exp (B (g.leadingNode d) - B (g.leadingNode o) - B g.ratioNode) *
            Z (g.leadingNode o) * Z g.ratioNode) := by ring
      _ = (g.leadingCoeff d : ℂ) * Z (g.leadingNode d) := by
        rw [div_mul_cancel₀ _ haO, hexp_tie]
  have hunit_ne : g.ratioUnit E (complexOrdinaryPart x) ≠ 0 := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [Complex.ofReal_div]
    exact mul_ne_zero (div_ne_zero haD haO) (Complex.exp_ne_zero _)
  have hD_ne : (g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode ≠ 0 :=
    mul_ne_zero (mul_ne_zero haO hZO) hZK
  have hnum := smallVS_theta_slotShift_pointAt_zero g Y ν hν v d x
  have hden := smallVS_theta_slotShift_pointAt_zero g Y ν hν v o x
  have hinv :
      smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
        (Z g.ratioNode)⁻¹ := by
    rw [smallVS_inverse_slotShift g E ν v ((smallBasePres g Y ν hν).pointAt 0 x).1,
      smallVS_inverse_pointAt_zero g Y ν hν x]
  change g.ratioUnit E (complexOrdinaryPart x) *
      (1 + ∑ t, fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 *
        smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 t) /
    (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1
        (fastPoleRatio g E).inverseSlot *
      (1 + ∑ t, fastThetaCoeff g o ((fastSlotEquiv g).symm t).1 *
        smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 t)) = _
  rw [hnum, hden, hinv]
  let cd := flagComplexClock E (A.clockExpression d) (Y.clock d) x + fastClockShift v d
  let co := flagComplexClock E (A.clockExpression o) (Y.clock o) x + fastClockShift v o
  let D_com := (g.leadingCoeff o : ℂ) * Z (g.leadingNode o) * Z g.ratioNode
  change g.ratioUnit E (complexOrdinaryPart x) * (cd / ((g.leadingCoeff d : ℂ) * Z (g.leadingNode d))) /
      ((Z g.ratioNode)⁻¹ * (co / ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o)))) =
    cd / co
  have hnum_eq :
      g.ratioUnit E (complexOrdinaryPart x) * (cd / ((g.leadingCoeff d : ℂ) * Z (g.leadingNode d))) =
        cd * D_com⁻¹ := by
    rw [← htie, div_eq_mul_inv, mul_inv]
    calc
      g.ratioUnit E (complexOrdinaryPart x) *
          (cd * ((g.ratioUnit E (complexOrdinaryPart x))⁻¹ * D_com⁻¹)) =
        (g.ratioUnit E (complexOrdinaryPart x) * (g.ratioUnit E (complexOrdinaryPart x))⁻¹) *
          (cd * D_com⁻¹) := by ring
      _ = cd * D_com⁻¹ := by rw [mul_inv_cancel₀ hunit_ne, one_mul]
  have hden_eq :
      (Z g.ratioNode)⁻¹ * (co / ((g.leadingCoeff o : ℂ) * Z (g.leadingNode o))) =
        co * D_com⁻¹ := by
    dsimp [D_com]
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hnum_eq, hden_eq, mul_div_mul_right cd co (inv_ne_zero hD_ne)]

private theorem smallVS_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = ((fastPoleRatio g E).value y)⁻¹ := by
  unfold smallInverseRatio RationalPoleRatio.value
  rw [inv_div]

private theorem smallVS_prefactor_algebra (a0 a1 Z0 Z1 e L W t0 t1 R : ℂ) (P s l : ℕ)
    (ha0 : a0 ≠ 0) (ha1 : a1 ≠ 0) (hZ0 : Z0 ≠ 0) (hZ1 : Z1 ≠ 0) (hl : l + s ≤ P)
    (h0 : 1 + t0 = L / (a0 * Z0)) (h1 : 1 + t1 = W / (a1 * Z1)) :
    (e * Z0 ^ P) * ((a0 * (1 + t0)) ^ (l + s) * (Z0⁻¹) ^ (P - (l + s)) *
        (((a1 * (1 + t1))⁻¹) * Z1⁻¹) ^ s * R) =
      e * (L ^ l * (L / W) ^ s * R) := by
  have e0 : a0 * (1 + t0) = L * Z0⁻¹ := by
    rw [h0, mul_div_assoc', mul_div_mul_left L Z0 ha0, div_eq_mul_inv]
  have e1 : a1 * (1 + t1) = W * Z1⁻¹ := by
    rw [h1, mul_div_assoc', mul_div_mul_left W Z1 ha1, div_eq_mul_inv]
  have e2 : ((a1 * (1 + t1))⁻¹) * Z1⁻¹ = W⁻¹ := by
    rw [e1, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hZ1, mul_one]
  have hB : Z0⁻¹ ^ (l + s) * Z0⁻¹ ^ (P - (l + s)) = Z0⁻¹ ^ P := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  have hA : Z0 ^ P * Z0⁻¹ ^ P = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hZ0, one_pow]
  have hC : (L / W) ^ s = L ^ s * W⁻¹ ^ s := by
    rw [div_eq_mul_inv, mul_pow]
  rw [e0, e2, mul_pow, hC, pow_add L]
  linear_combination (e * L ^ l * L ^ s * W⁻¹ ^ s * R * Z0 ^ P) * hB +
    (e * L ^ l * L ^ s * W⁻¹ ^ s * R) * hA

private theorem smallVS_charge_shifted {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (hν0 : ν ≠ 0) (v : ℂ × ℂ) (x : ComplexSpace (n + k)) :
    fastSlotAt g (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1) .charge trivial =
      Complex.exp (-(ν : ℂ) * (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x + v.1) +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
            (flagComplexClock E (A.clockExpression 1) (Y.clock 1) x + v.2)) *
        flagScales E x (g.leadingNode 0) ^ smallLeadPower S ν := by
  have hw : fastChargeWeight ν = ν := by simp [fastChargeWeight, hν0]
  rw [smallVS_charge_slotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1,
    smallVS_charge_pointAt_zero g Y ν hν x, hw, smallVS_clockShift_zero,
    smallVS_other_zero, smallVS_clockShift_one, mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem smallVS_term_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (hν0 : ν ≠ 0) (v : ℂ × ℂ) (x : ComplexSpace (n + k)) (l : ℕ)
    (hl : l < mixedSmallClusterBound S ν) (R : ℂ) :
    smallChargeFactor g ν (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1) *
        (smallClockPrefactor g ν l (smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1) * R) =
      Complex.exp (-(ν : ℂ) * (flagComplexClock E (A.clockExpression 0) (Y.clock 0) x + v.1) +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) *
            (flagComplexClock E (A.clockExpression 1) (Y.clock 1) x + v.2)) *
        ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) x + v.1) ^ l *
          ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) x + v.1) /
            (flagComplexClock E (A.clockExpression 1) (Y.clock 1) x + v.2)) ^
              mixedSmallInverseShift S ν * R) := by
  have hθ0 := smallVS_theta_slotShift_pointAt_zero g Y ν hν v 0 x
  have hθ1 := smallVS_theta_slotShift_pointAt_zero g Y ν hν v 1 x
  rw [smallVS_clockShift_zero] at hθ0
  rw [smallVS_clockShift_one] at hθ1
  have hZ0 : flagScales E x (g.leadingNode 0) ≠ 0 := by
    rw [smallVS_flagScales_dependent (E := E) x (g.leading_dependent 0)]
    exact Complex.exp_ne_zero _
  have hZ1 : flagScales E x (g.leadingNode 1) ≠ 0 := by
    rw [smallVS_flagScales_dependent (E := E) x (g.leading_dependent 1)]
    exact Complex.exp_ne_zero _
  have ha0 : ((g.leadingCoeff 0 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos 0))
  have ha1 : ((g.leadingCoeff 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (g.leading_pos 1))
  have hl' : l + mixedSmallInverseShift S ν ≤ smallLeadPower S ν := by
    unfold smallLeadPower; omega
  unfold smallChargeFactor smallClockPrefactor
  rw [if_neg hν0, smallVS_charge_shifted g Y ν hν hν0 v x, smallVS_other_zero]
  rw [smallVS_leadInverse_shifted g Y ν hν v x 0, smallVS_leadInverse_shifted g Y ν hν v x 1]
  exact smallVS_prefactor_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ ha0 ha1 hZ0 hZ1 hl' hθ0 hθ1

/-- The small-damping presentation value of a charge at the base point of `x` shifted by `v`, in closed form: the free
term plus `e^{-ν L + σ ω W}` times the clock powers `L^l (L/W)^s` times the retained cutoff sum at `h = W/L`,
`D = e^{-ω W}`, at the shifted clocks `(L, W)` and the shifted coefficient point. -/
theorem smallValueShift_pointAt_zero_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ε ε' ν : ℝ) (hν : 0 ≤ ν) (hνS : ν ∈ smallChargeSet S) (p : ℤ) (x : ComplexSpace (n + k))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    smallValueShift g (fastChartData A) ε ε' ν false p ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) v =
      smallFreeTerm S ν (Complex.exp (-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).point x + v).1.2))
          ((fastChartData A).point x + v).2 +
        Complex.exp (-(ν : ℂ) * ((fastChartData A).point x + v).1.1 +
            ((mixedSmallSlopeShift S ν : ℂ) * ((smallOmega S : ℝ) : ℂ)) * ((fastChartData A).point x + v).1.2) *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            ((fastChartData A).point x + v).1.1 ^ l *
              (((fastChartData A).point x + v).1.1 / ((fastChartData A).point x + v).1.2) ^
                mixedSmallInverseShift S ν *
              smallRetainedSum S ν l (fastCutoff ε p)
                (((fastChartData A).point x + v).1.2 / ((fastChartData A).point x + v).1.1,
                  (Complex.exp (-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).point x + v).1.2),
                    ((fastChartData A).point x + v).2)) := by
  classical
  have hy2 : ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 = complexOrdinaryPart x := rfl
  have hD : fastSlotAt g (smallSlotShift g ν v.1
      ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1) .shift trivial =
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * ((fastChartData A).point x + v).1.2) := by
    rw [smallVS_shift_slotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
      smallVS_shift_pointAt_zero g (fastChartData A) ν hν x,
      smallVS_other_zero, smallVS_clockShift_one, ← Complex.exp_add]
    congr 1
    simp only [MixedChartData.point, Prod.fst_add, Prod.snd_add]
    ring
  have hh : smallInverseRatio g (fastExtension D)
      (smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
        complexOrdinaryPart x) =
      ((fastChartData A).point x + v).1.2 / ((fastChartData A).point x + v).1.1 := by
    rw [smallVS_inverseRatio_eq, smallVS_value_slotShift_pointAt_zero g (fastChartData A) ν hν v.1 x,
      smallVS_other_zero, smallVS_clockShift_zero, smallVS_clockShift_one, inv_div]
    simp only [MixedChartData.point, Prod.fst_add, Prod.snd_add]
  have hpt : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) + v.2 =
      ((fastChartData A).point x + v).2 := rfl
  unfold smallValueShift smallBaseValueAt
  dsimp only
  rw [if_pos hνS, hy2, hD, hh, hpt]
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_ratCast, MixedChartData.point,
    Prod.fst_add, Prod.snd_add]
  congr 1
  by_cases hν0 : ν = 0
  · subst hν0
    have hcb : mixedSmallClusterBound S 0 = 1 := by simp [mixedSmallClusterBound]
    have hs0 : mixedSmallInverseShift S 0 = 0 := by simp [mixedSmallInverseShift]
    have hP0 : smallLeadPower S 0 = 0 := by simp [smallLeadPower, hcb, hs0]
    have hσ0 : mixedSmallSlopeShift S 0 = 0 := by simp [mixedSmallSlopeShift]
    have hcf0 : ∀ z, smallChargeFactor g 0 z = 1 := fun z => by simp [smallChargeFactor]
    have hpre0 : ∀ z, smallClockPrefactor g 0 0 z = 1 := fun z => by
      simp [smallClockPrefactor, hP0, hs0]
    rw [hcb, Finset.sum_range_one, Finset.sum_range_one, hcf0, hpre0]
    simp [hσ0, hs0]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    exact smallVS_term_eq g (fastChartData A) ν hν hν0 v.1 x l (Finset.mem_range.mp hl) _

end Hilbert16.MixedLayers
