import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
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
# The small presentation room at the root point of a ball point
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallRoom_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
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

private theorem smallRoom_flagScales_dependent {E : FlagChartExtension D} (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i =
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (smallRoom_flagScaleVector_fixed F (E.background (complexOrdinaryPart x))
    (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem smallRoom_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem smallRoom_slot_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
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

private theorem smallRoom_inverse_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot =
      (flagScales E x g.ratioNode)⁻¹ := by
  change ((smallBasePres g Y ν hν).pointAt 0 x).1 (fastSlotEquiv g ⟨.inverse, trivial⟩) = _
  rw [smallRoom_slot_pointAt_zero g Y ν hν x ⟨.inverse, trivial⟩]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  have hdep := smallRoom_flagScales_dependent (E := E) x g.ratio_dependent
  rw [hdep, ← Complex.exp_add, ← Complex.exp_neg]
  congr 1
  ring

private theorem smallRoom_theta_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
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
  have hZlead_eq := smallRoom_flagScales_dependent (E := E) x (g.leading_dependent c)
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
    have hZl := smallRoom_flagScales_dependent (E := E) x hdepL
    dsimp [y]
    rw [smallRoom_slot_pointAt_zero g Y ν hν x ⟨.thetaNode c l, hl⟩]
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
    rw [smallRoom_slot_pointAt_zero g Y ν hν x ⟨.thetaOrdinary c, trivial⟩]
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
    _ = _ := by rw [← smallRoom_clock_decompose g Y c x]

private theorem smallRoom_value_pointAt_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)) :
    (fastPoleRatio g E).value ((smallBasePres g Y ν hν).pointAt 0 x) =
      flagComplexClock E (A.clockExpression d) (Y.clock d) x /
        flagComplexClock E (A.clockExpression (otherMixedClock d)) (Y.clock (otherMixedClock d)) x := by
  let o := otherMixedClock d
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  let S_row (i : Fin m) := ∑ j : Fin m, (F.coefficient i j : ℂ) * Z j
  have hrow : S_row (g.leadingNode d) = S_row (g.leadingNode o) + S_row g.ratioNode := by
    have h := congrArg (fun u : Space m => ∑ j : Fin m, (u j : ℂ) * Z j) g.log_row_tie
    simpa [S_row, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] using h
  have hsD := smallRoom_flagScales_dependent (E := E) x (g.leading_dependent d)
  have hsO := smallRoom_flagScales_dependent (E := E) x (g.leading_dependent o)
  have hsK := smallRoom_flagScales_dependent (E := E) x g.ratio_dependent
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
  have hnum := smallRoom_theta_pointAt_zero g Y ν hν d x
  have hden := smallRoom_theta_pointAt_zero g Y ν hν o x
  have hinv := smallRoom_inverse_pointAt_zero g Y ν hν x
  change g.ratioUnit E (complexOrdinaryPart x) *
      (1 + ∑ t, fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g Y ν hν).pointAt 0 x).1 t) /
    (((smallBasePres g Y ν hν).pointAt 0 x).1 (fastPoleRatio g E).inverseSlot *
      (1 + ∑ t, fastThetaCoeff g o ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g Y ν hν).pointAt 0 x).1 t)) = _
  rw [hnum, hden, hinv]
  let cd := flagComplexClock E (A.clockExpression d) (Y.clock d) x
  let co := flagComplexClock E (A.clockExpression o) (Y.clock o) x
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

private theorem smallRoom_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E y = ((fastPoleRatio g E).value y)⁻¹ := by
  unfold smallInverseRatio RationalPoleRatio.value
  rw [inv_div]

private theorem smallRoom_ratio_corrections {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ComplexSpace n)
    (hy : ∀ t, ‖y t‖ ≤ κ.slot / 2) :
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
  have htotal : 0 ≤ ∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by positivity
  have hslotSum : κ.slot *
      (∑ s : FastSlotIndex g, (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8 := by
    have := κ.slot_small
    nlinarith [κ.slot_pos]
  have hnum : ‖∑ t, Q.numerator t w * y t‖ ≤ 1 / 4 := by
    calc
      ‖∑ t, Q.numerator t w * y t‖ ≤ ∑ t, ‖Q.numerator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.numerator t w‖ * (κ.slot / 2) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.numerator t w‖) * (κ.slot / 2) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 0 s.1‖) * (κ.slot / 2) := by rw [hnumCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 2) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]
  have hden : ‖∑ t, Q.denominator t w * y t‖ ≤ 1 / 4 := by
    calc
      ‖∑ t, Q.denominator t w * y t‖ ≤ ∑ t, ‖Q.denominator t w * y t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖Q.denominator t w‖ * (κ.slot / 2) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)
      _ = (∑ t, ‖Q.denominator t w‖) * (κ.slot / 2) := by rw [Finset.sum_mul]
      _ = (∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖) * (κ.slot / 2) := by rw [hdenCoeff]
      _ ≤ (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) * (κ.slot / 2) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg κ.slot_pos.le (by norm_num))
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ 1 / 4 := by nlinarith [hslotSum, κ.slot_pos]
  exact ⟨hnum, hden⟩

theorem smallRoom_ratioUnit_floor {A : PrimitiveFlagMap (.mixed S C) D}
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

/-- The room membership of a point with the ordinary part of the chart ball: the room conditions at a point `y`
of the presentation, given the slot bound, the inverse slot, the inverse ratio and the retained ratio value. -/
private theorem smallRoom_mem_of_point {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    {ν : ℝ} (p : ℤ) {x : ComplexSpace (n + k)}
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy2 : y.2 = complexOrdinaryPart x)
    (hslot : ∀ t, ‖y.1 t‖ ≤ κ.slot / 2)
    (hinvslot : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0)
    (hinvR : smallInverseRatio g (fastExtension D) y =
      ((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1)
    (hval : (fastPoleRatio g (fastExtension D)).value y =
      ((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2)
    (hnorm : ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ < mixedRetainedRadius S)
    (hre : -‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ / 2 <
      (((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1).re)
    (hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) *
      ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ < (mixedRateDenominator S : ℝ))
    (hadm : (smallPoleLattices S ν).Admissible
      (((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2)) :
    y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  have hxr : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hxr
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  have hcoeff : fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) ∈ smallCoefficientRoom G :=
    κ.coefficient_cover _ hxb2
  have hfloor : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
    smallRoom_ratioUnit_floor g κ _ (Metric.ball_subset_closedBall hxb2)
  have hunit : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := by
    linarith [κ.cutoff_pos]
  have hunitne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    linarith [κ.cutoff_pos]
  have hunit' : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ := by
    rw [hy2]; exact hunit
  have hunitne' : g.ratioUnit (fastExtension D) y.2 ≠ 0 := by
    rw [hy2]; exact hunitne
  have hxo' : y.2 ∈ (fastChartData A).ordinaryDomain := by
    rw [hy2]; exact hxo
  have hcoeff' : fastCoefficientPoint (fastChartData A) y.2 ∈ smallCoefficientRoom G := by
    rw [hy2]; exact hcoeff
  have hcorr := smallRoom_ratio_corrections κ y.1 y.2 hslot
  have hnumNe : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t ≠ 0 := by
    intro hz
    have hsum : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t = -1 := by
      linear_combination hz
    have h1 := hcorr.1
    rw [hsum, norm_neg, norm_one] at h1
    norm_num at h1
  have hdenNe : 1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t ≠ 0 := by
    intro hz
    have hsum : ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t = -1 := by
      linear_combination hz
    have h1 := hcorr.2
    rw [hsum, norm_neg, norm_one] at h1
    norm_num at h1
  unfold smallPresRoom
  show _ ∧ _
  refine ⟨hxo', hcoeff', ?_, mul_ne_zero hunitne' hnumNe, hdenNe,
    fun _ => ⟨hinvslot, ?_, ?_, ?_, ?_⟩, hunit'⟩
  · intro t
    exact lt_of_le_of_lt (hslot t) (by linarith [κ.slot_pos])
  · rw [hinvR]
    exact hnorm
  · rw [hinvR]
    exact hre
  · rw [hinvR]
    exact hbudget
  · rw [hval]
    exact hadm

/-- At a point whose ordinary part lies in the chart ball and whose root-point slots are at most half the slot radius,
the root point of a small presentation lies in its room (stage `false`) when the inverse ratio `W / L` of the clocks has
norm below the retained radius, lies in the half-plane `Re h > -‖h‖/2`, satisfies the slope budget of the bin, and the
ratio `L / W` is admissible for the pole lattices. Source: `08-mixed.tex:529–570,646–675,1138–1183`. -/
theorem small_presRoom_zero_of_ball {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) {ν : ℝ} (hν : 0 ≤ ν) (p : ℤ)
    {x : ComplexSpace (n + k)}
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius)
    (hslot : ∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1 t‖ ≤ κ.slot / 2)
    (hL : ((fastChartData A).point x).1.1 ≠ 0) (hW : ((fastChartData A).point x).1.2 ≠ 0)
    (hnorm : ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ < mixedRetainedRadius S)
    (hre : -‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ / 2 < (((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1).re)
    (hbudget : 4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1‖ <
      (mixedRateDenominator S : ℝ))
    (hadm : (smallPoleLattices S ν).Admissible
      (((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2)) :
    (smallBasePres g (fastChartData A) ν hν).pointAt 0 x ∈
      smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
  have hvalpt : (fastPoleRatio g (fastExtension D)).value
      ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) =
      ((fastChartData A).point x).1.1 / ((fastChartData A).point x).1.2 :=
    smallRoom_value_pointAt_zero g (fastChartData A) ν hν x
  have hinvpt : smallInverseRatio g (fastExtension D) ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) =
      ((fastChartData A).point x).1.2 / ((fastChartData A).point x).1.1 := by
    rw [smallRoom_inverseRatio_eq g (fastExtension D) ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x),
      hvalpt, inv_div]
  have hzk : flagScales (fastExtension D) x g.ratioNode ≠ 0 := by
    rw [smallRoom_flagScales_dependent (E := fastExtension D) x g.ratio_dependent]
    exact Complex.exp_ne_zero _
  have hinvslot : ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1
      (fastPoleRatio g (fastExtension D)).inverseSlot ≠ 0 := by
    rw [smallRoom_inverse_pointAt_zero g (fastChartData A) ν hν x]
    exact inv_ne_zero hzk
  exact smallRoom_mem_of_point g κ p hxb ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) rfl hslot
    hinvslot hinvpt hvalpt hnorm hre hbudget hadm

end Hilbert16.MixedLayers
