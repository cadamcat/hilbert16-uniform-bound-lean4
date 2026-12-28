import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The joint wide room at the shifted slots of a ball point
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallRS_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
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

private theorem smallRS_flagScales_dependent {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (smallRS_flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem smallRS_other_zero : otherMixedClock 0 = 1 := by
  simp [otherMixedClock]

private theorem smallRS_clockShift_zero (w : ℂ × ℂ) : fastClockShift w 0 = w.1 := by
  simp [fastClockShift]

private theorem smallRS_clockShift_one (w : ℂ × ℂ) : fastClockShift w 1 = w.2 := by
  simp [fastClockShift]

private theorem smallRS_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem smallRS_slot_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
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



private theorem smallRS_leadInverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) (c : Fin 2) :
    fastSlotAt g ((smallBasePres g Y ν hν).pointAt 0 x).1 (.leadInverse c) trivial =
      (flagScales E x (g.leadingNode c))⁻¹ := by
  unfold fastSlotAt
  rw [smallRS_slot_pointAt_zero g Y ν hν x ⟨.leadInverse c, trivial⟩]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  have hdep := smallRS_flagScales_dependent (E := E) x (g.leading_dependent c)
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem smallRS_inverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
      (flagScales E x g.ratioNode)⁻¹ := by
  change ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g ⟨.inverse, trivial⟩) = _
  rw [smallRS_slot_pointAt_zero g Y ν hν x ⟨.inverse, trivial⟩]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  have hdep := smallRS_flagScales_dependent (E := E) x g.ratio_dependent
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem smallRS_theta_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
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
  have hZlead_eq := smallRS_flagScales_dependent (E := E) x (g.leading_dependent c)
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
    have hZl := smallRS_flagScales_dependent (E := E) x hdepL
    dsimp [y]
    rw [smallRS_slot_pointAt_zero g Y ν hν x ⟨.thetaNode c l, hl⟩]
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
    rw [smallRS_slot_pointAt_zero g Y ν hν x ⟨.thetaOrdinary c, trivial⟩]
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
    _ = _ := by rw [← smallRS_clock_decompose g Y c x]

private theorem smallRS_thetaCoeff_sum_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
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

private theorem smallRS_theta_slotShift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : 0 ≤ ν) (v : ℂ × ℂ) (c : Fin 2)
    (x : ComplexSpace (n + k)) :
    1 + (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 t) =
      (flagComplexClock E (A.clockExpression c) (Y.clock c) x + fastClockShift v c) /
        ((g.leadingCoeff c : ℂ) * flagScales E x (g.leadingNode c)) := by
  rw [smallRS_thetaCoeff_sum_slotShift g ν v c ((smallBasePres g Y ν hν).pointAt 0 x).1, ← add_assoc,
    smallRS_theta_pointAt_zero g Y ν hν c x, smallRS_leadInverse_pointAt_zero g Y ν hν x c,
    Complex.ofReal_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring




private theorem smallRS_inverse_slotShift {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  unfold smallSlotShift fastSlotShift
  have hinv : (fastSlotEquiv g).symm (fastPoleRatio g E).inverseSlot =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) :=
    (fastSlotEquiv g).symm_apply_apply _
  rw [hinv]

private theorem smallRS_value_slotShift_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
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
  have hsD := smallRS_flagScales_dependent (E := E) x (g.leading_dependent d)
  have hsO := smallRS_flagScales_dependent (E := E) x (g.leading_dependent o)
  have hsK := smallRS_flagScales_dependent (E := E) x g.ratio_dependent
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
  have hnum := smallRS_theta_slotShift_pointAt_zero g Y ν hν v d x
  have hden := smallRS_theta_slotShift_pointAt_zero g Y ν hν v o x
  have hinv :
      smallSlotShift g ν v ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
        (Z g.ratioNode)⁻¹ := by
    rw [smallRS_inverse_slotShift g E ν v ((smallBasePres g Y ν hν).pointAt 0 x).1,
      smallRS_inverse_pointAt_zero g Y ν hν x]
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

private theorem smallRS_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = ((fastPoleRatio g E).value y)⁻¹ := by
  unfold smallInverseRatio RationalPoleRatio.value
  rw [inv_div]

private theorem smallRS_fastSlotShift_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ω ν N r₀ ρ : ℝ}
    (hω : 0 ≤ ω) (hν : 0 ≤ ν) (hνN : ν ≤ N) (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ r₀)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖fastSlotShift g ω ν v z t‖ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) := by
  have hcs : ∀ c : Fin 2, ‖fastClockShift v c‖ ≤ ρ := by
    intro c
    unfold fastClockShift
    split_ifs
    · exact (norm_fst_le v).trans hv
    · exact (norm_snd_le v).trans hv
  have hM : 0 ≤ max (max N 1) ω := by positivity
  have hexp_ge_one : 1 ≤ Real.exp (max (max N 1) ω * ρ) :=
    Real.one_le_exp (mul_nonneg hM hρ)
  have hcw : |fastChargeWeight ν| ≤ max (max N 1) ω := by
    unfold fastChargeWeight
    split_ifs with h0
    · rw [abs_one]
      exact (le_max_right N 1).trans (le_max_left _ _)
    · rw [abs_of_nonneg hν]
      exact (hνN.trans (le_max_left N 1)).trans (le_max_left _ _)
  have hexp_charge :
      ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(fastChargeWeight ν : ℂ) * fastClockShift v d).re
        ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ := Complex.re_le_norm _
      _ = |fastChargeWeight ν| * ‖fastClockShift v d‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ max (max N 1) ω * ρ := mul_le_mul hcw (hcs d) (norm_nonneg _) hM
  have hexp_shift :
      ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ ≤
        Real.exp (max (max N 1) ω * ρ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-(ω : ℂ) * fastClockShift v (otherMixedClock d)).re
        ≤ ‖-(ω : ℂ) * fastClockShift v (otherMixedClock d)‖ := Complex.re_le_norm _
      _ = ω * ‖fastClockShift v (otherMixedClock d)‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hω]
      _ ≤ max (max N 1) ω * ρ :=
        mul_le_mul (le_max_right _ _) (hcs _) (norm_nonneg _) hM
  have hzt := hz t
  have h1ρ : ∀ u : ℝ, 0 ≤ u → r₀ * u ≤ (1 + ρ) * r₀ * u := fun u hu => by
    have : r₀ * u + ρ * (r₀ * u) = (1 + ρ) * r₀ * u := by ring
    nlinarith [mul_nonneg hr₀ hu]
  rcases hst : ((fastSlotEquiv g).symm t).1 with _ | _ | l | _ | _ | ⟨c, l⟩ | c | c <;>
    simp only [fastSlotShift, hst]
  · calc
      ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖
        = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_charge (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · calc
      ‖z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hzt hexp_shift (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        h1ρ _ (Real.exp_pos _).le
  · have hsh : ‖fastSlotAt g z .shift trivial‖ ≤ r₀ := hz _
    have hadd : ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ ≤
        (1 + ρ) * r₀ := by
      calc
        ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖
          ≤ ‖z t‖ + ‖fastClockShift v (otherMixedClock d)‖ * ‖fastSlotAt g z .shift trivial‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs _) hsh (norm_nonneg _) hρ)
        _ = (1 + ρ) * r₀ := by ring
    calc
      ‖(z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial) *
          Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖
        = ‖z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial‖ *
            ‖Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))‖ := norm_mul _ _
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul hadd hexp_shift (norm_nonneg _) (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · have hli : ‖fastSlotAt g z (.leadInverse c) trivial‖ ≤ r₀ := hz _
    calc
      ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖
        ≤ ‖z t‖ + ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) trivial‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ r₀ + ρ * r₀ := add_le_add hzt (mul_le_mul (hcs c) hli (norm_nonneg _) hρ)
      _ = (1 + ρ) * r₀ * 1 := by ring
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)
  · calc
      ‖z t‖ ≤ r₀ := hzt
      _ = r₀ * 1 := (mul_one r₀).symm
      _ ≤ (1 + ρ) * r₀ * 1 := h1ρ 1 zero_le_one
      _ ≤ (1 + ρ) * r₀ * Real.exp (max (max N 1) ω * ρ) :=
        mul_le_mul_of_nonneg_left hexp_ge_one (by positivity)

/-- The charge weight is at most `N + 1` when `0 ≤ ν ≤ N` and `0 < N`. -/
private theorem smallRS_chargeWeight_le {ν N : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hνN : ν ≤ N) :
    |fastChargeWeight ν| ≤ N + 1 := by
  unfold fastChargeWeight
  split_ifs with h0
  · rw [abs_one]; linarith
  · rw [abs_of_nonneg hν]; linarith

/-- Every shifted small slot has norm at most `(1 + ρ) r₀ exp ((N + 1 + ω (1 + σ)) ρ)`, with `ω` the
small slot constant and `σ` the slope shift of the charge. Source: `08-mixed.tex:105–127,1130–1135`. -/
private theorem smallRS_slot_norm_le {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ν N ρ r₀ : ℝ} (hν : 0 ≤ ν) (hνN : ν ≤ N) (hN : 0 < N)
    (hρ : 0 ≤ ρ) (hr₀ : 0 ≤ r₀) (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : ∀ t, ‖z t‖ ≤ r₀)
    (t : Fin (Fintype.card (FastSlotIndex g))) :
    ‖smallSlotShift g ν v z t‖ ≤
      (1 + ρ) * r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
  have hω : (0 : ℝ) ≤ (smallOmega S : ℝ) := by
    unfold smallOmega; positivity
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hωσ : (0 : ℝ) ≤ (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) :=
    mul_nonneg hω (by linarith)
  have hcs : ∀ c : Fin 2, ‖fastClockShift v c‖ ≤ ρ := by
    intro c
    unfold fastClockShift
    split_ifs
    · exact (norm_fst_le v).trans hv
    · exact (norm_snd_le v).trans hv
  have hmax : max (max N 1) (smallOmega S : ℝ) ≤
      N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
    have hω1 : (smallOmega S : ℝ) ≤ (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ)) := by
      nlinarith [mul_nonneg hω hσ]
    refine max_le (max_le ?_ ?_) ?_
    · linarith
    · linarith
    · linarith
  have hexp_le : Real.exp (max (max N 1) (smallOmega S : ℝ) * ρ) ≤
      Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmax hρ)
  have hpre : (0 : ℝ) ≤ (1 + ρ) * r₀ := mul_nonneg (by linarith) hr₀
  unfold smallSlotShift
  split
  · -- charge slot
    have hexp : ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
        ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖ ≤
        Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hc := smallRS_chargeWeight_le hN hν hνN
      have hsO : ‖(mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)‖ =
          (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) := by
        rw [← Complex.ofReal_ratCast, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hω]
      calc (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)).re
          ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d +
            ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)‖ :=
            Complex.re_le_norm _
        _ ≤ ‖-(fastChargeWeight ν : ℂ) * fastClockShift v d‖ +
            ‖((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d)‖ :=
            norm_add_le _ _
        _ = |fastChargeWeight ν| * ‖fastClockShift v d‖ +
            ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * ‖fastClockShift v (otherMixedClock d)‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hsO]
        _ ≤ (N + 1) * ρ + ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * ρ :=
            add_le_add (mul_le_mul hc (hcs d) (norm_nonneg _) (by linarith))
              (mul_le_mul_of_nonneg_left (hcs _) (mul_nonneg hσ hω))
        _ ≤ (N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ := by
            nlinarith [mul_nonneg hω hρ]
    have hX := Real.exp_pos ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ)
    calc ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖
        = ‖z t‖ * ‖Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d +
          ((mixedSmallSlopeShift S ν : ℂ) * (smallOmega S : ℂ)) * fastClockShift v (otherMixedClock d))‖ :=
          norm_mul _ _
      _ ≤ r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) :=
          mul_le_mul (hz t) hexp (norm_nonneg _) hr₀
      _ ≤ (1 + ρ) * r₀ * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) := by
          nlinarith [mul_nonneg hρ (mul_nonneg hr₀ hX.le)]
  · -- the other slots are those of `fastSlotShift`
    exact (smallRS_fastSlotShift_norm_le g hω hν hνN hr₀ hρ v hv z hz t).trans
      (mul_le_mul_of_nonneg_left hexp_le hpre)

/-- Corrections of the retained ratio are at most `1/4` on the slot polydisc of radius `3 slot / 2`.
Source: `08-mixed.tex:120–126,755–768`. -/
private theorem smallRS_corrections {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ 3 / 2 * κ.slot) :
    ‖∑ t, (fastPoleRatio g (fastExtension D)).numerator t w * y t‖ ≤ 1 / 4 ∧
      ‖∑ t, (fastPoleRatio g (fastExtension D)).denominator t w * y t‖ ≤ 1 / 4 := by
  classical
  let Q := fastPoleRatio g (fastExtension D)
  have hnumCoeff :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.numerator t w‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖ := by
    simpa [Q, fastPoleRatio] using
      (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g 0 s.1‖)
  have hdenCoeff :
      (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.denominator t w‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖ := by
    simpa [Q, fastPoleRatio, otherMixedClock] using
      (fastSlotEquiv g).symm.sum_comp (fun s : FastSlotIndex g => ‖fastThetaCoeff g 1 s.1‖)
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have h := κ.slot_small
    have hexp : κ.slot * (1 + ∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) =
        κ.slot + κ.slot *
          (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) := by ring
    linarith [κ.slot_pos]
  have hpos : (0 : ℝ) ≤ 3 / 2 * κ.slot := by linarith [κ.slot_pos]
  have hnum : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 4 := by
    calc ‖∑ t, Q.numerator t w * y t‖ ≤ ∑ t, ‖Q.numerator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.numerator t w‖ * (3 / 2 * κ.slot) := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.numerator t w‖) * (3 / 2 * κ.slot) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖) * (3 / 2 * κ.slot) := by rw [hnumCoeff]
      _ ≤ (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) *
          (3 / 2 * κ.slot) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)) hpos
      _ ≤ 1 / 4 := by nlinarith [hslotSum]
  have hden : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 4 := by
    calc ‖∑ t, Q.denominator t w * y t‖ ≤ ∑ t, ‖Q.denominator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.denominator t w‖ * (3 / 2 * κ.slot) := by
          apply Finset.sum_le_sum
          intro t _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.denominator t w‖) * (3 / 2 * κ.slot) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖) * (3 / 2 * κ.slot) := by rw [hdenCoeff]
      _ ≤ (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) *
          (3 / 2 * κ.slot) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)) hpos
      _ ≤ 1 / 4 := by nlinarith [hslotSum]
  exact ⟨hnum, hden⟩

/-- The ratio unit is at least `4096 κ.cutoff` on the doubled closed chart ball. Source: `08-mixed.tex:525–553`. -/
private theorem smallRS_ratioUnit_floor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (w : ComplexSpace n) (hw : w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) :
    4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) w‖ := by
  have h0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hB0 := κ.ball_background w hw (g.leadingNode 0)
  have hB1 := κ.ball_background w hw (g.leadingNode 1)
  have hBk := κ.ball_background w hw g.ratioNode
  have hreal : -3 * κ.backgroundBound ≤
      ((fastExtension D).background w (g.leadingNode 0) -
        (fastExtension D).background w (g.leadingNode 1) -
        (fastExtension D).background w g.ratioNode).re := by
    have h0' := (Complex.abs_re_le_norm _).trans hB0
    have h1' := (Complex.abs_re_le_norm _).trans hB1
    have hk' := (Complex.abs_re_le_norm _).trans hBk
    have h0lo : -κ.backgroundBound ≤ ((fastExtension D).background w (g.leadingNode 0)).re :=
      (abs_le.mp h0').1
    have h1hi : ((fastExtension D).background w (g.leadingNode 1)).re ≤ κ.backgroundBound :=
      (abs_le.mp h1').2
    have hkhi : ((fastExtension D).background w g.ratioNode).re ≤ κ.backgroundBound :=
      (abs_le.mp hk').2
    simp only [Complex.sub_re]
    linarith [h0lo, h1hi, hkhi]
  dsimp [MixedUnbalancedGeometry.ratioUnit, otherMixedClock]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1), Complex.norm_exp]
  calc
    4096 * κ.cutoff ≤ (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound) :=
      κ.cutoff_small
    _ ≤ (g.leadingCoeff 0 / g.leadingCoeff 1) *
        Real.exp (((fastExtension D).background w (g.leadingNode 0) -
          (fastExtension D).background w (g.leadingNode 1) -
          (fastExtension D).background w g.ratioNode).re) := by
      gcongr

/-- A complex number of norm at most `1/4` has `1 + s ≠ 0`. -/
private theorem smallRS_one_add_ne_zero {s : ℂ} (h : ‖s‖ ≤ 1 / 4) : 1 + s ≠ 0 := by
  intro h0
  have hs : s = -1 := by linear_combination h0
  rw [hs, norm_neg, norm_one] at h
  norm_num at h

/-- Adding a coefficient shift of norm at most `ρ ≤ (room radius) / (64 c)` moves the coefficient box of
radii `2 R / (128 c)` into the box of radii `2 R / (64 c)`. Source: `08-mixed.tex:306–325,737–753`. -/
private theorem smallRS_mem_coeffRoom (G : MixedTreeCoefficients S) {c ρ : ℝ}
    {pt u : MixedCoefficientPoint S}
    (hpt : pt ∈ mixedSmallCoefficientRoom G (128 * c)) (hu : ‖u‖ ≤ ρ)
    (hA : ρ ≤ G.amplitude / (64 * c)) (hI : ρ ≤ G.inputRadius / (64 * c))
    (hP : ρ ≤ G.parameterRadius / (64 * c)) :
    pt + u ∈ mixedSmallCoefficientRoom G (64 * c) := by
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_ofPred_eq] at hpt ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hpt
  simp only [Prod.fst_add, Prod.snd_add]
  have hu1 : ‖u.1‖ ≤ ρ := (norm_fst_le u).trans hu
  have hu2 : ‖u.2.1‖ ≤ ρ := ((norm_fst_le u.2).trans (norm_snd_le u)).trans hu
  have hu3 : ‖u.2.2.1‖ ≤ ρ :=
    ((norm_fst_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))).trans hu
  have hu4 : ‖u.2.2.2‖ ≤ ρ :=
    ((norm_snd_le u.2.2).trans ((norm_snd_le u.2).trans (norm_snd_le u))).trans hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖pt.1 + u.1‖ ≤ ‖pt.1‖ + ‖u.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * c) + G.amplitude / (64 * c) :=
          add_lt_add_of_lt_of_le h1 (hu1.trans hA)
      _ = 2 * G.amplitude / (64 * c) := by ring
  · calc ‖pt.2.1 + u.2.1‖ ≤ ‖pt.2.1‖ + ‖u.2.1‖ := norm_add_le _ _
      _ < 2 * G.amplitude / (128 * c) + G.amplitude / (64 * c) :=
          add_lt_add_of_lt_of_le h2 (hu2.trans hA)
      _ = 2 * G.amplitude / (64 * c) := by ring
  · have e : pt.2.2.1 + u.2.2.1 - (S.stateCenter : ℂ) =
        (pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1 := by ring
    rw [e]
    calc ‖(pt.2.2.1 - (S.stateCenter : ℂ)) + u.2.2.1‖
        ≤ ‖pt.2.2.1 - (S.stateCenter : ℂ)‖ + ‖u.2.2.1‖ := norm_add_le _ _
      _ < 2 * G.inputRadius / (128 * c) + G.inputRadius / (64 * c) :=
          add_lt_add_of_lt_of_le h3 (hu3.trans hI)
      _ = 2 * G.inputRadius / (64 * c) := by ring
  · have e : pt.2.2.2 + u.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2 := by ring
    rw [e]
    calc ‖(pt.2.2.2 - complexify S.parameterCenter) + u.2.2.2‖
        ≤ ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖u.2.2.2‖ := norm_add_le _ _
      _ < 2 * G.parameterRadius / (128 * c) + G.parameterRadius / (64 * c) :=
          add_lt_add_of_lt_of_le h4 (hu4.trans hP)
      _ = 2 * G.parameterRadius / (64 * c) := by ring

/-- The inverse slot of a shifted small argument vector is the inverse slot of the unshifted one, so it stays
nonzero. Source: `08-mixed.tex:1166–1175`. -/
private theorem smallRS_shift_inverse_ne_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hz : z (fastPoleRatio g E).inverseSlot ≠ 0) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot ≠ 0 := by
  rw [smallRS_inverse_slotShift]
  exact hz

/-- The shifted root point of a ball point lies in the joint wide room of a small presentation when the root slots are
at most half the slot radius, the shift `v` has norm at most `ρ` with the slot and coefficient margins, and the shifted
inverse ratio `(W + v₁)/(L + v₀)` satisfies the retained clauses. Source: `08-mixed.tex:664–675,1130–1135,1138–1183`. -/
theorem small_jointWideRoom_shift_of_ball {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) {ν N ρ : ℝ} (hν : 0 ≤ ν) (hνN : ν ≤ N)
    (hN : 0 < N) (hρ0 : 0 ≤ ρ) (p : ℤ)
    (hρslot : (1 + ρ) * Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) ≤ 3)
    (hρcoef : ρ ≤ min G.amplitude (min G.inputRadius G.parameterRadius) /
      (64 * mixedContourBase (mixedRoomData S)))
    {x : ComplexSpace (n + k)} {v : (ℂ × ℂ) × MixedCoefficientPoint S} (hv : ‖v‖ ≤ ρ)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hslot : ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 t‖ ≤ κ.slot / 2)
    (hL : ((fastChartData A).point x).1.1 + v.1.1 ≠ 0) (hW : ((fastChartData A).point x).1.2 + v.1.2 ≠ 0)
    (hnorm : ‖(((fastChartData A).point x).1.2 + v.1.2) / (((fastChartData A).point x).1.1 + v.1.1)‖ < mixedRetainedRadius S)
    (hre : -‖(((fastChartData A).point x).1.2 + v.1.2) / (((fastChartData A).point x).1.1 + v.1.1)‖ / 2 < ((((fastChartData A).point x).1.2 + v.1.2) / (((fastChartData A).point x).1.1 + v.1.1)).re)
    (hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖(((fastChartData A).point x).1.2 + v.1.2) / (((fastChartData A).point x).1.1 + v.1.1)‖ <
      (mixedRateDenominator S : ℝ))
    (hadm : (smallPoleLattices S ν).Admissible
      ((((fastChartData A).point x).1.1 + v.1.1) / (((fastChartData A).point x).1.2 + v.1.2))) :
    ((smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
        ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2),
      fastCoefficientPoint (fastChartData A) ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 + v.2) ∈
      smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  classical
  have hc1 : (1 : ℝ) ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hcpos : (0 : ℝ) < 64 * mixedContourBase (mixedRoomData S) := by linarith
  have hA : ρ ≤ G.amplitude / (64 * mixedContourBase (mixedRoomData S)) :=
    hρcoef.trans (div_le_div_of_nonneg_right (min_le_left _ _) hcpos.le)
  have hI : ρ ≤ G.inputRadius / (64 * mixedContourBase (mixedRoomData S)) :=
    hρcoef.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hcpos.le)
  have hP : ρ ≤ G.parameterRadius / (64 * mixedContourBase (mixedRoomData S)) :=
    hρcoef.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hcpos.le)
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hxb4 : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hxc2 : complexOrdinaryPart x ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall hxb2
  have hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hxb4
  have hv1 : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv
  have hv2 : ‖v.2‖ ≤ ρ := (norm_snd_le v).trans hv
  -- the shifted slots stay inside the slot polydisc of radius `3 κ.slot / 2`
  have hz3 : ∀ t, ‖smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 t‖
      ≤ 3 / 2 * κ.slot := by
    intro t
    have hle := smallRS_slot_norm_le g hν hνN hN hρ0 (by linarith [κ.slot_pos] : (0 : ℝ) ≤ κ.slot / 2)
      v.1 hv1 _ hslot t
    have hmul : (1 + ρ) * (κ.slot / 2) *
        Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ) ≤
          3 / 2 * κ.slot := by
      have h := mul_le_mul_of_nonneg_left hρslot (by linarith [κ.slot_pos] : (0 : ℝ) ≤ κ.slot / 2)
      calc (1 + ρ) * (κ.slot / 2) *
            Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ)
          = κ.slot / 2 * ((1 + ρ) *
            Real.exp ((N + 1 + (smallOmega S : ℝ) * (1 + (mixedSmallSlopeShift S ν : ℝ))) * ρ)) := by ring
        _ ≤ κ.slot / 2 * 3 := h
        _ = 3 / 2 * κ.slot := by ring
    exact hle.trans hmul
  -- the coefficient point
  have hcoef : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) ∈
      mixedSmallCoefficientRoom G (128 * mixedContourBase (mixedRoomData S)) :=
    κ.coefficient_cover _ hxb2
  have hcoefmem : fastCoefficientPoint (fastChartData A)
      ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 + v.2 ∈
      mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    smallRS_mem_coeffRoom G hcoef hv2 hA hI hP
  -- the shifted retained value and inverse ratio
  have ho : otherMixedClock (0 : Fin 2) = 1 := smallRS_other_zero
  have hval : (fastPoleRatio g (fastExtension D)).value
      (smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
        ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2) =
      (((fastChartData A).point x).1.1 + v.1.1) / (((fastChartData A).point x).1.2 + v.1.2) := by
    have h := smallRS_value_slotShift_pointAt_zero g (fastChartData A) ν hν v.1 x
    rw [ho] at h
    rw [show ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 = complexOrdinaryPart x from rfl, h,
      smallRS_clockShift_zero, smallRS_clockShift_one]
    rfl
  have hIR : smallInverseRatio g (fastExtension D)
      (smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
        ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2) =
      (((fastChartData A).point x).1.2 + v.1.2) / (((fastChartData A).point x).1.1 + v.1.1) := by
    rw [smallRS_inverseRatio_eq, hval, inv_div]
  -- the inverse slot is unchanged by the shift and nonzero
  have hzinv : ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1
      (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by
    rw [smallRS_inverse_pointAt_zero g (fastChartData A) ν hν x]
    refine inv_ne_zero ?_
    rw [smallRS_flagScales_dependent (E := fastExtension D) x g.ratio_dependent]
    exact Complex.exp_ne_zero _
  have hinvne : smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1
      (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 :=
    smallRS_shift_inverse_ne_zero g (fastExtension D) ν v.1 _ hzinv
  -- the unit floor and the corrections
  have hfloor : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
    smallRS_ratioUnit_floor g κ _ hxc2
  have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hcorr := smallRS_corrections κ
    (smallSlotShift g ν v.1 ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1)
    (complexOrdinaryPart x) hz3
  -- assemble the membership in the joint wide room
  unfold smallJointWideRoom
  rw [Set.mem_ofPred_eq]
  dsimp only
  refine ⟨hxo, hcoefmem, fun t => lt_of_le_of_lt (hz3 t) (by linarith [κ.slot_pos]),
    mul_ne_zero hunit (smallRS_one_add_ne_zero hcorr.1), smallRS_one_add_ne_zero hcorr.2,
    fun _ => ⟨hinvne, ?_, ?_, ?_, ?_⟩, by
      show 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖
      linarith [κ.cutoff_pos, hfloor]⟩
  · rw [hIR]; exact hnorm
  · rw [hIR]; exact hre
  · rw [hIR]; exact hbudget
  · rw [hval]; exact hadm

end Hilbert16.MixedLayers
