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
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallRoom_ordinaryDomain_open {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold MixedChartData.ordinaryDomain
  exact (((E.domain_open.inter (Y.clock 0).domain_open).inter (Y.clock 1).domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open))

private theorem smallRoom_ordinaryDomain_subset_extension {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) : Y.ordinaryDomain ⊆ E.domain := by
  intro w hw
  exact hw.1.1.1

private theorem continuous_mixedComplexLayout : Continuous (mixedComplexLayout C) := by
  unfold mixedComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

private theorem continuousOn_smallCoefficientPoint {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (fastCoefficientPoint Y) Y.ordinaryDomain := by
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j : Fin a => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact ((Y.bounded j).analytic.continuousOn).mono (fun w hw => by
      exact (mem_iInter.mp hw.2) j)
  unfold fastCoefficientPoint
  exact continuous_snd.comp_continuousOn'
    (continuous_mixedComplexLayout.comp_continuousOn' hvalues)

private theorem isOpen_mixedCoefficientBox_basic (S : MixedSpec) (rE rv rp : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv rp) := by
  have hleft : Continuous fun x : MixedCoefficientPoint S => x.1 := continuous_fst
  have hright : Continuous fun x : MixedCoefficientPoint S => x.2.1 :=
    continuous_fst.comp continuous_snd
  have hstate : Continuous fun x : MixedCoefficientPoint S =>
      x.2.2.1 - (S.stateCenter : ℂ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  have hparam : Continuous fun x : MixedCoefficientPoint S =>
      x.2.2.2 - complexify S.parameterCenter :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  unfold mixedCoefficientBox
  exact (isOpen_lt (continuous_norm.comp hleft) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp hright) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hstate) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hparam) continuous_const)))

private theorem isOpen_smallCoefficientRoom (G : MixedTreeCoefficients S) :
    IsOpen (smallCoefficientRoom G) := by
  change IsOpen (mixedCoefficientBox S
    (2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)))
    (2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)))
    (2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))))
  exact isOpen_mixedCoefficientBox_basic S _ _ _

private theorem isOpen_smallSlotPolydisc {d : ℕ} (r : ℝ) :
    IsOpen {x : Fin d → ℂ | ∀ t, ‖x t‖ < r} := by
  have heq : {x : Fin d → ℂ | ∀ t, ‖x t‖ < r} =
      ⋂ t : Fin d, {x : Fin d → ℂ | ‖x t‖ < r} := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun t =>
    isOpen_lt (continuous_norm.comp (continuous_apply t)) continuous_const

private theorem continuousOn_smallRatioUnit {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) : ContinuousOn (g.ratioUnit E) Y.ordinaryDomain := by
  have hbg (l : Fin m) : ContinuousOn (fun w => E.background w l) Y.ordinaryDomain :=
    (E.background_analytic l).continuousOn.mono (smallRoom_ordinaryDomain_subset_extension Y)
  have hexpArg : ContinuousOn (fun w => E.background w (g.leadingNode d) -
      E.background w (g.leadingNode (otherMixedClock d)) - E.background w g.ratioNode)
      Y.ordinaryDomain :=
    ((hbg (g.leadingNode d)).sub (hbg (g.leadingNode (otherMixedClock d)))).sub (hbg g.ratioNode)
  unfold MixedUnbalancedGeometry.ratioUnit
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hexpArg)

private theorem continuousOn_smallRoomNumeratorCorrection
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)
      (Prod.snd ⁻¹' Y.ordinaryDomain) := by
  refine continuousOn_const.add (continuousOn_finsetSum
    (Finset.univ : Finset (Fin (Fintype.card (FastSlotIndex g))))
    fun (t : Fin (Fintype.card (FastSlotIndex g))) _ => ?_)
  exact continuousOn_const.mul ((continuous_apply t).comp_continuousOn' continuousOn_fst)

private theorem continuousOn_smallRoomDenominatorCorrection
    {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) :
    ContinuousOn (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)
      (Prod.snd ⁻¹' Y.ordinaryDomain) := by
  refine continuousOn_const.add (continuousOn_finsetSum
    (Finset.univ : Finset (Fin (Fintype.card (FastSlotIndex g))))
    fun (t : Fin (Fintype.card (FastSlotIndex g))) _ => ?_)
  exact continuousOn_const.mul ((continuous_apply t).comp_continuousOn' continuousOn_fst)

private theorem isOpen_smallPoleAdmissible (L : PositivePoleLattices) :
    IsOpen {z : ℂ | L.Admissible z} := by
  refine Metric.isOpen_iff.mpr ?_
  intro z hz
  rcases hz with ⟨δ, hδ, hsep⟩
  let B : ℝ := 1 + Finset.sum (Finset.univ : Finset (Fin L.count)) L.multiple
  have hB : 0 < B := by
    dsimp [B]
    have hs : 0 ≤ Finset.sum (Finset.univ : Finset (Fin L.count)) L.multiple :=
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin L.count)))
        (fun i _ => (L.multiple_positive i).le)
    linarith
  refine ⟨δ / (2 * B), by positivity, ?_⟩
  intro w hw
  have hdist : ‖w - z‖ < δ / (2 * B) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hdist' : ‖z - w‖ < δ / (2 * B) := by
    simpa [norm_sub_rev] using hdist
  refine ⟨δ / 2, by linarith, ?_⟩
  intro i q
  have hmi := L.multiple_positive i
  have hmiB : L.multiple i ≤ B := by
    dsimp [B]
    have hs := Finset.single_le_sum (f := L.multiple)
      (fun j _ => (L.multiple_positive j).le) (Finset.mem_univ i)
    linarith
  let pole : ℂ := ((L.offset i + L.period i * q : ℝ) : ℂ)
  have htriangle : ‖((L.multiple i : ℂ) * z - pole)‖ ≤
      ‖((L.multiple i : ℂ) * w - pole)‖ +
        ‖((L.multiple i : ℂ) * z - pole - ((L.multiple i : ℂ) * w - pole))‖ := by
    calc
      _ = ‖((L.multiple i : ℂ) * w - pole) +
          (((L.multiple i : ℂ) * z - pole) - ((L.multiple i : ℂ) * w - pole))‖ := by congr 1 <;> ring
      _ ≤ _ := norm_add_le _ _
  have hdiff : ‖((L.multiple i : ℂ) * z - pole -
      ((L.multiple i : ℂ) * w - pole))‖ < δ / 2 := by
    calc
      _ = ‖((L.multiple i : ℂ) * (z - w))‖ := by congr 1 <;> simp [pole] <;> ring
      _ = L.multiple i * ‖z - w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmi]
      _ < B * (δ / (2 * B)) := by
        have hmul := mul_lt_mul_of_pos_left hdist' hmi
        have hbound := mul_le_mul_of_nonneg_right hmiB (by positivity : 0 ≤ δ / (2 * B))
        exact hmul.trans_le hbound
      _ = δ / 2 := by field_simp [ne_of_gt hB]
  have hsep' := hsep i q
  have hlow : δ ≤ ‖((L.multiple i : ℂ) * w - pole)‖ + δ / 2 := by
    calc
      δ ≤ ‖((L.multiple i : ℂ) * z - pole)‖ := hsep'
      _ ≤ _ := htriangle
      _ ≤ ‖((L.multiple i : ℂ) * w - pole)‖ + δ / 2 := by
        linarith
  have hresult : δ / 2 ≤ ‖((L.multiple i : ℂ) * w - pole)‖ := by linarith
  exact hresult

/-- The rooms of the small-damping presentations are open. Source: `08-mixed.tex:529–570,1138–1183`. -/
theorem smallPresRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ε r ν : ℝ) (s : Bool) (p : ℤ) : IsOpen (smallPresRoom G g Y ε r ν s p) := by
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let U : Set X := Prod.snd ⁻¹' Y.ordinaryDomain
  let numCorr : X → ℂ := fun y =>
    1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t
  let denCorr : X → ℂ := fun y =>
    1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t
  let unitNum : X → ℂ := fun y => g.ratioUnit E y.2 * numCorr y
  let unitFloor : X → ℝ := fun y => ‖g.ratioUnit E y.2‖
  let slotRoom : Set (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    {z | ∀ t, ‖z t‖ < r}
  let coefficientSlotRoom : Set (MixedCoefficientPoint S ×
      (Fin (Fintype.card (FastSlotIndex g)) → ℂ)) :=
    smallCoefficientRoom G ×ˢ slotRoom
  let coefficientSlotPoint : X → MixedCoefficientPoint S ×
      (Fin (Fintype.card (FastSlotIndex g)) → ℂ) := fun y =>
    (fastCoefficientPoint Y y.2, y.1)
  have hU : IsOpen U := by
    exact continuous_snd.isOpen_preimage Y.ordinaryDomain (smallRoom_ordinaryDomain_open Y)
  have hcoeff : ContinuousOn coefficientSlotPoint U := by
    exact (continuousOn_smallCoefficientPoint Y).comp' continuousOn_snd
      (fun _ hw => hw) |>.prodMk continuousOn_fst
  have hcoeffRoom : IsOpen coefficientSlotRoom := by
    exact (isOpen_smallCoefficientRoom G).prod (isOpen_smallSlotPolydisc r)
  have hbase : IsOpen (U ∩ coefficientSlotPoint ⁻¹' coefficientSlotRoom) :=
    hcoeff.isOpen_inter_preimage hU hcoeffRoom
  have hUnit : ContinuousOn (fun y : X => g.ratioUnit E y.2) U :=
    (continuousOn_smallRatioUnit g Y).comp' continuousOn_snd (fun _ hw => hw)
  have hNumCorr : ContinuousOn numCorr U := by
    simpa [numCorr] using continuousOn_smallRoomNumeratorCorrection g Y
  have hDenCorr : ContinuousOn denCorr U := by
    simpa [denCorr] using continuousOn_smallRoomDenominatorCorrection g Y
  have hUnitNum : ContinuousOn unitNum U := by
    exact hUnit.mul hNumCorr
  have hNeComplex : IsOpen {z : ℂ | z ≠ 0} := by
    have hnorm : IsOpen {z : ℂ | (0 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    simpa only [norm_pos_iff] using hnorm
  have hUnitNumOpen : IsOpen (U ∩ unitNum ⁻¹' {z : ℂ | z ≠ 0}) :=
    hUnitNum.isOpen_inter_preimage hU hNeComplex
  have hDenCorrOpen : IsOpen (U ∩ denCorr ⁻¹' {z : ℂ | z ≠ 0}) :=
    hDenCorr.isOpen_inter_preimage hU hNeComplex
  have hUnitFloorOpen : IsOpen (U ∩ unitFloor ⁻¹' Set.Ioi (2048 * ε)) := by
    exact hUnit.norm.isOpen_inter_preimage hU (isOpen_Ioi)
  have hInvCoord : Continuous fun y : X => y.1 (fastPoleRatio g E).inverseSlot :=
    (continuous_apply _).comp continuous_fst
  let invCoordNe : Set X := {y : X | y.1 (fastPoleRatio g E).inverseSlot ≠ 0}
  have hInvCoordOpen : IsOpen invCoordNe := hNeComplex.preimage hInvCoord
  let invRoom : Set X := U ∩ unitNum ⁻¹' {z : ℂ | z ≠ 0}
  have hinvRoom : IsOpen invRoom := hUnitNumOpen
  have hInvNumerator : ContinuousOn
      (fun y : X => y.1 (fastPoleRatio g E).inverseSlot * denCorr y) U := by
    exact ((continuous_apply _).comp_continuousOn' continuousOn_fst).mul hDenCorr
  have hSmallInverse : ContinuousOn (smallInverseRatio g E) invRoom := by
    have hdiv : ContinuousOn
        (fun y : X => (y.1 (fastPoleRatio g E).inverseSlot * denCorr y) / unitNum y) invRoom := by
      apply ContinuousOn.div
      · exact hInvNumerator.mono (fun _ hy => hy.1)
      · exact hUnitNum.mono (fun _ hy => hy.1)
      · intro y hy
        exact hy.2
    exact hdiv.congr (by
      intro y hy
      simp [smallInverseRatio, fastPoleRatio, unitNum, numCorr, denCorr, X])
  let inverseNorm : X → ℝ := fun y => ‖smallInverseRatio g E y‖
  have hInverseNorm : ContinuousOn inverseNorm invRoom := by
    simpa [inverseNorm] using hSmallInverse.norm
  have hInverseNormOpen : IsOpen (invRoom ∩ inverseNorm ⁻¹' Set.Iio (mixedRetainedRadius S)) :=
    hInverseNorm.isOpen_inter_preimage hinvRoom isOpen_Iio
  let inverseSector : X → ℝ := fun y =>
    (smallInverseRatio g E y).re + ‖smallInverseRatio g E y‖ / 2
  have hInverseSector : ContinuousOn inverseSector invRoom := by
    have hreal : ContinuousOn (fun y : X => (smallInverseRatio g E y).re) invRoom :=
      Complex.continuous_re.comp_continuousOn hSmallInverse
    have hnorm : ContinuousOn (fun y : X => ‖smallInverseRatio g E y‖ / 2) invRoom := by
      exact (hSmallInverse.norm.mul
        (continuousOn_const : ContinuousOn (fun _ : X => (1 / 2 : ℝ)) invRoom)).congr (by
          intro y hy
          simp [div_eq_mul_inv])
    exact (hreal.add hnorm).congr (by
      intro y hy
      rfl)
  have hInverseSectorOpen : IsOpen (invRoom ∩ inverseSector ⁻¹' Set.Ioi (0 : ℝ)) :=
    hInverseSector.isOpen_inter_preimage hinvRoom isOpen_Ioi
  let slopeValue : X → ℝ := fun y =>
    4 * ((fastCutoff ε p : ℝ) + mixedSmallSlopeShift S ν) * inverseNorm y
  have hSlopeValue : ContinuousOn slopeValue invRoom := by
    exact continuousOn_const.mul hInverseNorm
  have hSlopeOpen : IsOpen
      (invRoom ∩ slopeValue ⁻¹' Set.Iio (mixedRateDenominator S : ℝ)) :=
    hSlopeValue.isOpen_inter_preimage hinvRoom isOpen_Iio
  let ratioDen : X → ℂ := fun y => y.1 (fastPoleRatio g E).inverseSlot * denCorr y
  let ratioRoom : Set X := U ∩ {y | y.1 (fastPoleRatio g E).inverseSlot ≠ 0} ∩
    denCorr ⁻¹' {z : ℂ | z ≠ 0}
  have hRatioRoom : IsOpen ratioRoom := by
    have heq : ratioRoom = (U ∩ invCoordNe) ∩
        (U ∩ denCorr ⁻¹' {z : ℂ | z ≠ 0}) := by
      ext y
      simp [ratioRoom, invCoordNe, Set.mem_inter_iff]
      <;> aesop
    rw [heq]
    exact (hU.inter hInvCoordOpen).inter hDenCorrOpen
  have hRatioDen : ContinuousOn ratioDen U := by
    exact ((continuous_apply _).comp_continuousOn' continuousOn_fst).mul hDenCorr
  have hRatioValue : ContinuousOn ((fastPoleRatio g E).value) ratioRoom := by
    have hdiv : ContinuousOn (fun y : X => unitNum y / ratioDen y) ratioRoom := by
      apply ContinuousOn.div
      · exact hUnitNum.mono (fun _ hy => hy.1.1)
      · exact hRatioDen.mono (fun _ hy => hy.1.1)
      · intro y hy
        exact mul_ne_zero hy.1.2 (by
          have h := hy.2
          simpa [denCorr] using h)
    exact hdiv.congr (by
      intro y hy
      simp [RationalPoleRatio.value, fastPoleRatio, unitNum, numCorr, denCorr, ratioDen, X])
  have hPoleAdmissible : IsOpen {z : ℂ | (smallPoleLattices S ν).Admissible z} :=
    isOpen_smallPoleAdmissible (smallPoleLattices S ν)
  have hPoleOpen : IsOpen
      (ratioRoom ∩ ((fastPoleRatio g E).value) ⁻¹'
        {z : ℂ | (smallPoleLattices S ν).Admissible z}) :=
    hRatioValue.isOpen_inter_preimage hRatioRoom hPoleAdmissible
  by_cases hstage : s = false
  · subst s
    have hEq : smallPresRoom G g Y ε r ν false p =
        (U ∩ coefficientSlotPoint ⁻¹' coefficientSlotRoom) ∩
          (U ∩ unitNum ⁻¹' {z : ℂ | z ≠ 0}) ∩
          (U ∩ denCorr ⁻¹' {z : ℂ | z ≠ 0}) ∩
          (U ∩ unitFloor ⁻¹' Set.Ioi (2048 * ε)) ∩
          (U ∩ invCoordNe) ∩
          (invRoom ∩ inverseNorm ⁻¹' Set.Iio (mixedRetainedRadius S)) ∩
          (invRoom ∩ inverseSector ⁻¹' Set.Ioi (0 : ℝ)) ∩
          (invRoom ∩ slopeValue ⁻¹' Set.Iio (mixedRateDenominator S : ℝ)) ∩
          (ratioRoom ∩ ((fastPoleRatio g E).value) ⁻¹'
            {z : ℂ | (smallPoleLattices S ν).Admissible z}) := by
      ext y
      simp only [smallPresRoom, U, numCorr, denCorr, unitNum, unitFloor, slotRoom,
        coefficientSlotRoom, coefficientSlotPoint, invRoom, inverseNorm, inverseSector,
        slopeValue, ratioRoom, invCoordNe, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Set.mem_Ioi, Set.mem_Iio, and_assoc, true_implies]
      constructor
      · rintro ⟨hdom, hcoeff, hslot, hnum, hden, hinv, hnorm, hsector, hslope, hpole, hfloor⟩
        refine ⟨hdom, hcoeff, hslot, hdom, hnum, hdom, hden, hdom, hfloor,
          hdom, hinv, hdom, hnum, hnorm, hdom, hnum, ?_, hdom, hnum, ?_,
          hdom, hinv, hden, hpole⟩
        · change 0 < (smallInverseRatio g E y).re + ‖smallInverseRatio g E y‖ / 2
          linarith
        · simpa [slopeValue, inverseNorm] using hslope
      · rintro ⟨hdom, hcoeff, hslot, _, hnum, _, hden, _, hfloor, _, hinv,
          _, _, hnorm, _, _, hsector, _, _, hslope, _, _, _, hpole⟩
        refine ⟨hdom, hcoeff, hslot, hnum, hden, hinv, hnorm, ?_, ?_, hpole, hfloor⟩
        · change 0 < (smallInverseRatio g E y).re + ‖smallInverseRatio g E y‖ / 2 at hsector
          linarith
        · simpa [slopeValue, inverseNorm] using hslope
    rw [hEq]
    exact ((((((((hbase.inter hUnitNumOpen).inter hDenCorrOpen).inter hUnitFloorOpen).inter
      (hU.inter hInvCoordOpen)).inter hInverseNormOpen).inter hInverseSectorOpen).inter
        hSlopeOpen).inter hPoleOpen)
  · have hstage' : s = true := by cases s <;> simp_all
    subst s
    have hEq : smallPresRoom G g Y ε r ν true p =
        (U ∩ coefficientSlotPoint ⁻¹' coefficientSlotRoom) ∩
          (U ∩ unitNum ⁻¹' {z : ℂ | z ≠ 0}) ∩
          (U ∩ denCorr ⁻¹' {z : ℂ | z ≠ 0}) ∩
          (U ∩ unitFloor ⁻¹' Set.Ioi (2048 * ε)) := by
      ext y
      simp only [smallPresRoom, U, numCorr, denCorr, unitNum, unitFloor, slotRoom,
        coefficientSlotRoom, coefficientSlotPoint, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi] <;>
        (constructor <;> intro h <;> tauto)
    rw [hEq]
    exact (((hbase.inter hUnitNumOpen).inter hDenCorrOpen).inter hUnitFloorOpen)

end Hilbert16.MixedLayers
