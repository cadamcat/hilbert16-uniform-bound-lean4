import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem isOpen_smallCoefficientBox (S : MixedSpec) (a i p : ℝ) :
    IsOpen (mixedCoefficientBox S a i p) := by
  have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < a} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < a} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < i} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
      continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < p} :=
    isOpen_lt (continuous_norm.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const))
      continuous_const
  unfold mixedCoefficientBox
  convert h1.inter (h2.inter (h3.inter h4)) using 1 <;> ext x <;> simp

private theorem continuousOn_fastCoefficientPoint
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) :
    ContinuousOn (fun w : ComplexSpace n => fastCoefficientPoint Y w) Y.ordinaryDomain := by
  have hvalue (j : Fin a) : ContinuousOn (Y.bounded j).value Y.ordinaryDomain := by
    refine (Y.bounded j).analytic.continuousOn.mono ?_
    intro w hw
    have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
        ⋂ j, (Y.bounded j).domain := by
      simpa [MixedChartData.ordinaryDomain] using hw
    exact Set.mem_iInter.mp hw'.2 j
  have hlayout : ContinuousOn
      (fun w => mixedComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold mixedComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hvalue j).smul
      (continuousOn_const : ContinuousOn (fun _ : ComplexSpace n =>
        mixedDirection (C.layout (Pi.single j 1))) Y.ordinaryDomain)
  exact continuous_snd.comp_continuousOn hlayout

private theorem isOpen_smallChartOrdinaryDomain
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold MixedChartData.ordinaryDomain
  exact (((E.domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter
      (isOpen_iInter_of_finite fun j : Fin a => (Y.bounded j).domain_open))

private theorem continuousOn_smallRatioUnit
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) :
    ContinuousOn (g.ratioUnit E) Y.ordinaryDomain := by
  have hbackground (l : Fin m) : ContinuousOn (fun w => E.background w l) Y.ordinaryDomain := by
    refine (E.background_analytic l).continuousOn.mono ?_
    intro w hw
    have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
        ⋂ j, (Y.bounded j).domain := by
      simpa [MixedChartData.ordinaryDomain] using hw
    exact hw'.1.1.1
  have hlog : ContinuousOn (fun w => E.background w (g.leadingNode d) -
      E.background w (g.leadingNode (otherMixedClock d)) - E.background w g.ratioNode)
      Y.ordinaryDomain :=
    ((hbackground (g.leadingNode d)).sub
      (hbackground (g.leadingNode (otherMixedClock d)))).sub (hbackground g.ratioNode)
  unfold MixedUnbalancedGeometry.ratioUnit
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hlog)

private theorem isOpen_smallPoleLattices_admissible (L : PositivePoleLattices) :
    IsOpen {z : ℂ | L.Admissible z} := by
  apply Metric.isOpen_iff.mpr
  intro z hz
  rcases hz with ⟨δ, hδ, hsep⟩
  let B : ℝ := 1 + ∑ i : Fin L.count, L.multiple i
  have hB : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ i : Fin L.count, L.multiple i :=
      Finset.sum_nonneg fun i _ => (L.multiple_positive i).le
    linarith
  refine ⟨δ / (2 * B), div_pos hδ (mul_pos (by norm_num) hB), ?_⟩
  intro w hw
  have hdist : ‖z - w‖ < δ / (2 * B) := by
    simpa [dist_eq_norm, norm_sub_rev] using hw
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro i q
  have hmi : L.multiple i ≤ B := by
    dsimp [B]
    have hs := Finset.single_le_sum
      (s := Finset.univ) (f := L.multiple)
      (fun j _ => (L.multiple_positive j).le) (Finset.mem_univ i)
    linarith
  have herr : L.multiple i * ‖z - w‖ < δ / 2 := by
    calc
      L.multiple i * ‖z - w‖ ≤ B * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right hmi (norm_nonneg _)
      _ < B * (δ / (2 * B)) := mul_lt_mul_of_pos_left hdist hB
      _ = δ / 2 := by field_simp [ne_of_gt hB]
  have htri : ‖((L.multiple i : ℂ) * z -
      ((L.offset i + L.period i * q : ℝ) : ℂ))‖ ≤
      ‖(L.multiple i : ℂ) * w - ((L.offset i + L.period i * q : ℝ) : ℂ)‖ +
        ‖(L.multiple i : ℂ) * (z - w)‖ := by
    calc
      _ = ‖((L.multiple i : ℂ) * w - ((L.offset i + L.period i * q : ℝ) : ℂ)) +
          (L.multiple i : ℂ) * (z - w)‖ := by congr 1 <;> ring
      _ ≤ _ := norm_add_le _ _
  have hscale : ‖(L.multiple i : ℂ) * (z - w)‖ =
      L.multiple i * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (L.multiple_positive i).le]
  have hcenter := hsep i q
  rw [hscale] at htri
  have hresult : δ / 2 ≤
      ‖(L.multiple i : ℂ) * w - ((L.offset i + L.period i * q : ℝ) : ℂ)‖ := by
    linarith
  exact hresult

/-- The wide rooms of the small-damping presentations are open. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem smallPresWideRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ε r ν : ℝ) (s : Bool) (p : ℤ) : IsOpen (smallPresWideRoom G g Y ε r ν s p) := by
  classical
  let X : Type := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let O : Set X := {y | y.2 ∈ Y.ordinaryDomain}
  let coeff : X → MixedCoefficientPoint S := fun y => fastCoefficientPoint Y y.2
  let coeffBox : Set (MixedCoefficientPoint S) :=
    mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))
  let coeffSet : Set X := O ∩ {y | coeff y ∈ coeffBox}
  let slots : Set X := {y | ∀ t, ‖y.1 t‖ < 2 * r}
  let unit : X → ℂ := fun y => g.ratioUnit E y.2
  let numerator : X → ℂ := fun y => 1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t
  let denominator : X → ℂ := fun y => 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t
  let unitNumerator : X → ℂ := fun y => unit y * numerator y
  let inverseSlot : X → ℂ := fun y => y.1 (fastPoleRatio g E).inverseSlot
  let unitNumeratorSet : Set X := {y | unitNumerator y ≠ 0}
  let denominatorSet : Set X := {y | denominator y ≠ 0}
  let marginSet : Set X := {y | 2048 * ε < ‖unit y‖}
  let base : Set X := ((((coeffSet ∩ slots) ∩ unitNumeratorSet) ∩ denominatorSet) ∩ marginSet)
  let inverseRatio : X → ℂ := fun y => smallInverseRatio g E y
  let retainedRatio : X → ℂ := fun y => (fastPoleRatio g E).value y
  let invSlotSet : Set X := {y | inverseSlot y ≠ 0}
  let regular : Set X := (((O ∩ invSlotSet) ∩ denominatorSet) ∩ (O ∩ unitNumeratorSet))
  let inverseNormSet : Set X := {y | ‖inverseRatio y‖ < mixedRetainedRadius S}
  let sectorSlack : X → ℝ := fun y => (inverseRatio y).re + ‖inverseRatio y‖ / 2
  let sectorSet : Set X := {y | -‖inverseRatio y‖ / 2 < (inverseRatio y).re}
  let slopeSlack : X → ℝ := fun y => (mixedRateDenominator S : ℝ) -
    4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * ‖inverseRatio y‖
  let slopeSet : Set X := {y |
    4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * ‖inverseRatio y‖ <
      (mixedRateDenominator S : ℝ)}
  let poleSet : Set X := {y | (smallPoleLattices S ν).Admissible (retainedRatio y)}
  let extra : Set X := ((((regular ∩ inverseNormSet) ∩ sectorSet) ∩ slopeSet) ∩ poleSet)

  have hO : IsOpen O := by
    change IsOpen (Prod.snd ⁻¹' Y.ordinaryDomain)
    exact (isOpen_smallChartOrdinaryDomain Y).preimage continuous_snd
  have hCoeffCont : ContinuousOn coeff O := by
    dsimp [coeff, O]
    exact (continuousOn_fastCoefficientPoint Y).comp continuousOn_snd (by intro y hy; exact hy)
  have hCoeffBox : IsOpen coeffBox := by
    dsimp [coeffBox, mixedSmallCoefficientRoom]
    exact isOpen_smallCoefficientBox S _ _ _
  have hCoeffSet : IsOpen coeffSet := by
    have h := hCoeffCont.isOpen_inter_preimage hO hCoeffBox
    simpa [coeffSet, Set.preimage] using h

  have hSlot : IsOpen slots := by
    have heq : slots = ⋂ t : Fin (Fintype.card (FastSlotIndex g)),
        {y : X | ‖y.1 t‖ < 2 * r} := by
      ext y
      simp [slots]
    rw [heq]
    have hcoord (t : Fin (Fintype.card (FastSlotIndex g))) :
        Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => y.1 t) := by
      fun_prop
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuous_norm.comp (hcoord t)) continuous_const

  have hUnitCont : ContinuousOn unit O := by
    dsimp [unit, O]
    exact (continuousOn_smallRatioUnit g Y).comp continuousOn_snd (by intro y hy; exact hy)
  have hNumerator : Continuous numerator := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)
    simp only [fastPoleRatio]
    fun_prop
  have hDenominator : Continuous denominator := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)
    simp only [fastPoleRatio]
    fun_prop
  have hUnitNumeratorCont : ContinuousOn unitNumerator O := by
    exact hUnitCont.mul (hNumerator.continuousOn)
  have hZeroOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hUnitNumerator : IsOpen (O ∩ unitNumeratorSet) := by
    have h := hUnitNumeratorCont.isOpen_inter_preimage hO hZeroOpen
    simpa [unitNumeratorSet, unitNumerator, Set.preimage] using h
  have hDenominatorSet : IsOpen (O ∩ denominatorSet) := by
    have h := hDenominator.continuousOn.isOpen_inter_preimage hO hZeroOpen
    simpa [denominatorSet, Set.preimage] using h
  have hUnitNorm : ContinuousOn (fun y : X => ‖unit y‖) O :=
    continuous_norm.comp_continuousOn hUnitCont
  have hMargin : IsOpen (O ∩ marginSet) := by
    have h := hUnitNorm.isOpen_inter_preimage hO
      (isOpen_Ioi : IsOpen (Set.Ioi (2048 * ε)))
    simpa [marginSet, Set.preimage] using h
  have hBase : IsOpen base := by
    have heq : base = (((coeffSet ∩ slots) ∩ (O ∩ unitNumeratorSet)) ∩
        (O ∩ denominatorSet)) ∩ (O ∩ marginSet) := by
      ext y
      simp [base, coeffSet, slots, unitNumeratorSet, denominatorSet, marginSet]
      <;> tauto
    rw [heq]
    exact ((((hCoeffSet.inter hSlot).inter hUnitNumerator).inter hDenominatorSet).inter hMargin)

  have hInverseSlot : Continuous inverseSlot := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      y.1 (fastPoleRatio g E).inverseSlot)
    simp only [fastPoleRatio]
    fun_prop
  have hInverseSlotSet : IsOpen invSlotSet := by
    have h := hZeroOpen.preimage hInverseSlot
    simpa [invSlotSet, Set.preimage] using h
  have hRegular : IsOpen regular := by
    have h := (((hO.inter hInverseSlotSet).inter hDenominatorSet).inter hUnitNumerator)
    have heq : regular = ((O ∩ invSlotSet) ∩ (O ∩ denominatorSet)) ∩
        (O ∩ unitNumeratorSet) := by
      ext y
      simp [regular, denominatorSet]
      <;> tauto
    rw [heq]
    exact h
  have hRegularSubset : regular ⊆ O := by
    intro y hy
    simp only [regular, Set.mem_inter_iff] at hy
    exact hy.1.1.1

  have hUnitNumeratorRegular : ContinuousOn unitNumerator regular :=
    hUnitNumeratorCont.mono hRegularSubset
  have hInverseSlotRegular : ContinuousOn inverseSlot regular :=
    hInverseSlot.continuousOn
  have hDenominatorRegular : ContinuousOn denominator regular := hDenominator.continuousOn
  have hInverseRatio : ContinuousOn inverseRatio regular := by
    have hnum : ContinuousOn (fun y : X => inverseSlot y * denominator y) regular :=
      hInverseSlotRegular.mul hDenominatorRegular
    have hden : ContinuousOn unitNumerator regular := hUnitNumeratorRegular
    have hne : ∀ y ∈ regular, unitNumerator y ≠ 0 := by
      intro y hy
      simp only [regular, Set.mem_inter_iff] at hy
      exact hy.2.2
    have hquot := hnum.div hden hne
    have heq : inverseRatio = fun y => inverseSlot y * denominator y / unitNumerator y := by
      funext y
      rfl
    rw [heq]
    exact hquot
  have hRetainedRatio : ContinuousOn retainedRatio regular := by
    have hnum : ContinuousOn unitNumerator regular := hUnitNumeratorRegular
    have hden : ContinuousOn (fun y : X => inverseSlot y * denominator y) regular :=
      hInverseSlotRegular.mul hDenominatorRegular
    have hne : ∀ y ∈ regular, inverseSlot y * denominator y ≠ 0 := by
      intro y hy
      simp only [regular, Set.mem_inter_iff] at hy
      exact mul_ne_zero hy.1.1.2 hy.1.2
    have hquot := hnum.div hden hne
    have heq : retainedRatio = fun y => unitNumerator y /
        (inverseSlot y * denominator y) := by
      funext y
      rfl
    rw [heq]
    exact hquot

  have hInverseNorm : ContinuousOn (fun y : X => ‖inverseRatio y‖) regular :=
    continuous_norm.comp_continuousOn hInverseRatio
  have hInverseNormSet : IsOpen (regular ∩ inverseNormSet) := by
    have h := hInverseNorm.isOpen_inter_preimage hRegular
      (isOpen_Iio : IsOpen (Set.Iio (mixedRetainedRadius S)))
    simpa [inverseNormSet, Set.preimage] using h
  have hSectorSlack : ContinuousOn sectorSlack regular := by
    exact (Complex.continuous_re.comp_continuousOn hInverseRatio).add (hInverseNorm.div_const 2)
  have hSectorSet : IsOpen (regular ∩ sectorSet) := by
    have h := hSectorSlack.isOpen_inter_preimage hRegular
      (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
    have heq : regular ∩ sectorSlack ⁻¹' Set.Ioi (0 : ℝ) = regular ∩ sectorSet := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hy, hh⟩
        exact ⟨hy, by dsimp [sectorSlack, sectorSet] at hh ⊢; linarith⟩
      · rintro ⟨hy, hh⟩
        exact ⟨hy, by dsimp [sectorSlack, sectorSet] at hh ⊢; linarith⟩
    rw [heq] at h
    exact h
  have hSlopeSlack : ContinuousOn slopeSlack regular := by
    dsimp [slopeSlack]
    exact continuousOn_const.sub
      ((continuousOn_const : ContinuousOn (fun _ : X =>
        (4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) : ℝ)) regular).mul hInverseNorm)
  have hSlopeSet : IsOpen (regular ∩ slopeSet) := by
    have h := hSlopeSlack.isOpen_inter_preimage hRegular
      (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ)))
    have heq : regular ∩ slopeSlack ⁻¹' Set.Ioi (0 : ℝ) = regular ∩ slopeSet := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hy, hh⟩
        exact ⟨hy, by dsimp [slopeSlack, slopeSet] at hh ⊢; linarith⟩
      · rintro ⟨hy, hh⟩
        exact ⟨hy, by dsimp [slopeSlack, slopeSet] at hh ⊢; linarith⟩
    rw [heq] at h
    exact h
  have hPoleSet : IsOpen (regular ∩ poleSet) := by
    have h := hRetainedRatio.isOpen_inter_preimage hRegular
      (isOpen_smallPoleLattices_admissible (smallPoleLattices S ν))
    simpa [poleSet, Set.preimage] using h
  have hExtra : IsOpen extra := by
    have heq : extra = (((regular ∩ inverseNormSet) ∩ (regular ∩ sectorSet)) ∩
        (regular ∩ slopeSet)) ∩ (regular ∩ poleSet) := by
      ext y
      simp [extra, sectorSet, slopeSet, poleSet, regular, inverseNormSet]
      <;> tauto
    rw [heq]
    exact (((hInverseNormSet.inter hSectorSet).inter hSlopeSet).inter hPoleSet)

  have hStage : IsOpen (if s then Set.univ else extra) := by
    cases s <;> simp [hExtra]
  have hRoomEq : smallPresWideRoom G g Y ε r ν s p = base ∩ (if s then Set.univ else extra) := by
    ext y
    cases s <;> simp only [smallPresWideRoom, base, coeffSet, slots, unitNumeratorSet,
      denominatorSet, marginSet, extra, regular, inverseNormSet, sectorSet, slopeSet,
      poleSet, invSlotSet, O, coeff, coeffBox, unitNumerator, unit, numerator, denominator,
      inverseSlot, inverseRatio, retainedRatio, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_univ, Bool.false_eq_true, ite_false]
      <;> tauto
  rw [hRoomEq]
  exact hBase.inter hStage

end Hilbert16.MixedLayers
