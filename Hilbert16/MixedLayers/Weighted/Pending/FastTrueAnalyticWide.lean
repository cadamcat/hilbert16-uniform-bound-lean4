import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastTsumAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastTrueEndpointOrdinaryProjection_analyticAt
    (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => (y.2.2.1, y.2.2.2)) x := by
  let L₁ : MixedCoefficientPoint S →L[ℂ]
      (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) :=
    ContinuousLinearMap.snd ℂ _ _
  let L₂ : (ComplexSpace S.right.count × (ℂ × ComplexSpace S.ordinaryDimension)) →L[ℂ]
      (ℂ × ComplexSpace S.ordinaryDimension) :=
    ContinuousLinearMap.snd ℂ _ _
  have h := (L₂.comp L₁).analyticAt x
  convert h using 1 <;> rfl

private theorem fastTrueAmplitudeCoordinate_analyticAt
    (i : Fin (S.left.count + S.right.count)) (x : MixedCoefficientPoint S) :
    AnalyticAt ℂ (fun y : MixedCoefficientPoint S => Fin.append y.1 y.2.1 i) x := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.left.count => ℂ) j).comp
        (ContinuousLinearMap.fst ℂ _ _)).analyticAt x
    simpa [Fin.append_left] using h
  · have h : AnalyticAt ℂ (fun y : MixedCoefficientPoint S => y.2.1 j) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S.right.count => ℂ) j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt x
    simpa [Fin.append_right] using h

private theorem analyticOnNhd_tsum_countable_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Countable ι] [Nonempty ι] {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  letI : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun N =>
    (Finset.range N).image (fun n => (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro N' hNN'
    change t ⊆ s N'
    intro i hi
    rw [Finset.mem_image]
    refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le
        (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
    · simp [s]
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro i
    exact (hf i).compContinuousLinearMap
      (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hpartial : ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro N
    exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
  have hnet : TendstoUniformlyOn
      (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    apply tendstoUniformlyOn_tsum hu
    intro i y hy
    exact hb i (e.symm y) hy
  have hconv : TendstoUniformlyOn
      (fun N y => ∑ i ∈ s N, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
  have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
    analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

private def fastTrueAnalyticBackgroundRoom
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  ⋂ l : Fin m, {z | AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2}

private def fastTrueAnalyticRoom
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (cutoff slot amplitude state parameter : ℝ) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  {z | z ∈ fastTrueAnalyticBackgroundRoom g E ∧
    ‖fastAmplitudes z.2‖ < 2 * amplitude ∧
    ‖z.2.2.2.1‖ < 2 * state ∧
    ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter ∧
    (∀ t, ‖z.1.1 t‖ < 2 * slot) ∧
    g.ratioUnit E z.1.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
    2048 * cutoff < ‖g.ratioUnit E z.1.2‖}

private theorem fastTrueAnalyticRoom_isOpen
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (E : FlagChartExtension D) (cutoff slot amplitude state parameter : ℝ) :
    IsOpen (fastTrueAnalyticRoom g E cutoff slot amplitude state parameter) := by
  classical
  let J := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  let O : Set J := fastTrueAnalyticBackgroundRoom g E
  let unit : J → ℂ := fun z => g.ratioUnit E z.1.2
  let numerator : J → ℂ := fun z =>
    1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t
  let denominator : J → ℂ := fun z => unit z * numerator z
  let ampRoom : Set J := {z | ‖fastAmplitudes z.2‖ < 2 * amplitude}
  let stateRoom : Set J := {z | ‖z.2.2.2.1‖ < 2 * state}
  let parameterRoom : Set J :=
    {z | ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter}
  let slotRoom : Set J := {z | ∀ t, ‖z.1.1 t‖ < 2 * slot}
  let nonzeroRoom : Set J := {z | denominator z ≠ 0}
  let unitRoom : Set J := {z | 2048 * cutoff < ‖unit z‖}
  let baseRoom : Set J := ampRoom ∩ stateRoom ∩ parameterRoom ∩ slotRoom
  have hOrdAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.2) z := by
    convert (analyticAt_snd.comp analyticAt_fst) using 1 <;> rfl
  have hSlotAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.1) z := by
    convert (analyticAt_fst.comp analyticAt_fst) using 1 <;> rfl
  have hSlotCoordinateAt (z : J) (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : J => w.1.1 t) z := by
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp (hSlotAt z)
  have hOrdinaryContinuous : Continuous (fun z : J => z.1.2) := by fun_prop
  have hBgCoordinateOpen (l : Fin m) : IsOpen
      {z : J | AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2} :=
    (isOpen_analyticAt ℂ (fun w : ComplexSpace n => E.background w l)).preimage hOrdinaryContinuous
  have hOOpen : IsOpen O := isOpen_iInter_of_finite hBgCoordinateOpen
  have hUnitO : AnalyticOnNhd ℂ unit O := by
    intro z hz
    have hBgOrdinary (l : Fin m) :
        AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2 := by
      exact Set.mem_iInter.mp hz l
    have hBg (l : Fin m) : AnalyticAt ℂ (fun w : J => E.background w.1.2 l) z := by
      have hbg : AnalyticAt ℂ (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
          ComplexSpace n => E.background w.2 l) z.1 :=
        (hBgOrdinary l).comp analyticAt_snd
      convert hbg.comp analyticAt_fst using 1 <;> rfl
    have hExponent : AnalyticAt ℂ (fun w : J =>
        E.background w.1.2 (g.leadingNode 1) -
          E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
          E.background w.1.2 g.ratioNode) z :=
      (hBg _ |>.sub (hBg _)).sub (hBg _)
    have hAnalytic : AnalyticAt ℂ (fun w : J =>
        ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
          Complex.exp (E.background w.1.2 (g.leadingNode 1) -
            E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
            E.background w.1.2 g.ratioNode)) z :=
      analyticAt_const.mul (analyticAt_cexp.comp hExponent)
    simpa [unit, MixedUnbalancedGeometry.ratioUnit] using hAnalytic
  have hNumeratorO : AnalyticOnNhd ℂ numerator O := by
    intro z hz
    unfold numerator
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ
        (fun w : J => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul (c := fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    simpa [fastPoleRatio, smul_eq_mul] using hscalar
  have hDenominatorO : AnalyticOnNhd ℂ denominator O := by
    intro z hz
    exact (hUnitO z hz).mul (hNumeratorO z hz)
  have hAmpContinuous : Continuous (fun z : J => fastAmplitudes z.2) := by
    fun_prop [fastAmplitudes]
  have hAmpOpen : IsOpen ampRoom :=
    isOpen_lt (continuous_norm.comp hAmpContinuous) continuous_const
  have hStateContinuous : Continuous (fun z : J => z.2.2.2.1) := by fun_prop
  have hStateOpen : IsOpen stateRoom := isOpen_lt (continuous_norm.comp hStateContinuous) continuous_const
  have hParameterContinuous : Continuous
      (fun z : J => z.2.2.2.2 - complexify S.parameterCenter) := by fun_prop
  have hParameterOpen : IsOpen parameterRoom :=
    isOpen_lt (continuous_norm.comp hParameterContinuous) continuous_const
  have hSlotCoordinateContinuous (t : Fin (Fintype.card (FastSlotIndex g))) :
      Continuous (fun z : J => z.1.1 t) := by fun_prop
  have hSlotOpen : IsOpen slotRoom := by
    have heq : slotRoom = ⋂ t : Fin (Fintype.card (FastSlotIndex g)),
        {z : J | ‖z.1.1 t‖ < 2 * slot} := by
      ext z
      simp [slotRoom]
    rw [heq]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuous_norm.comp (hSlotCoordinateContinuous t)) continuous_const
  have hUnitContinuous : ContinuousOn unit O := hUnitO.continuousOn
  have hUnitNormContinuous : ContinuousOn (fun z : J => ‖unit z‖) O :=
    continuous_norm.comp_continuousOn hUnitContinuous
  have hUnitRelativeOpen : IsOpen (O ∩ unitRoom) := by
    have h := hUnitNormContinuous.isOpen_inter_preimage hOOpen
      (isOpen_Ioi : IsOpen (Set.Ioi (2048 * cutoff)))
    convert h using 1 <;> ext z <;> simp [unitRoom]
  have hDenominatorContinuous : ContinuousOn denominator O := hDenominatorO.continuousOn
  have hNonzeroRelativeOpen : IsOpen (O ∩ nonzeroRoom) := by
    have hzeroOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have h := hDenominatorContinuous.isOpen_inter_preimage hOOpen hzeroOpen
    convert h using 1 <;> ext z <;> simp [nonzeroRoom]
  have hBaseOpen : IsOpen baseRoom :=
    (((hAmpOpen.inter hStateOpen).inter hParameterOpen).inter hSlotOpen)
  have hRoomEq : fastTrueAnalyticRoom g E cutoff slot amplitude state parameter =
      (((O ∩ nonzeroRoom) ∩ (O ∩ unitRoom)) ∩ baseRoom) := by
    ext z
    constructor
    · intro hz
      change z ∈ fastTrueAnalyticBackgroundRoom g E ∧
        ‖fastAmplitudes z.2‖ < 2 * amplitude ∧
        ‖z.2.2.2.1‖ < 2 * state ∧
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter ∧
        (∀ t, ‖z.1.1 t‖ < 2 * slot) ∧
        g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
        2048 * cutoff < ‖g.ratioUnit E z.1.2‖ at hz
      have hbg : z ∈ O := by change z ∈ fastTrueAnalyticBackgroundRoom g E; exact hz.1
      have hamp : z ∈ ampRoom := by change ‖fastAmplitudes z.2‖ < 2 * amplitude; exact hz.2.1
      have hstate : z ∈ stateRoom := by change ‖z.2.2.2.1‖ < 2 * state; exact hz.2.2.1
      have hparameter : z ∈ parameterRoom := by
        change ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter
        exact hz.2.2.2.1
      have hslot : z ∈ slotRoom := by
        change ∀ t, ‖z.1.1 t‖ < 2 * slot
        exact hz.2.2.2.2.1
      have hnz : z ∈ nonzeroRoom := by
        change denominator z ≠ 0
        exact hz.2.2.2.2.2.1
      have hunit : z ∈ unitRoom := by
        change 2048 * cutoff < ‖unit z‖
        exact hz.2.2.2.2.2.2
      change (((z ∈ O ∧ z ∈ nonzeroRoom) ∧ (z ∈ O ∧ z ∈ unitRoom)) ∧
        (((z ∈ ampRoom ∧ z ∈ stateRoom) ∧ z ∈ parameterRoom) ∧ z ∈ slotRoom))
      exact ⟨⟨⟨hbg, hnz⟩, ⟨hbg, hunit⟩⟩,
        ⟨⟨⟨hamp, hstate⟩, hparameter⟩, hslot⟩⟩
    · intro hz
      change (((z ∈ O ∧ z ∈ nonzeroRoom) ∧ (z ∈ O ∧ z ∈ unitRoom)) ∧
        (((z ∈ ampRoom ∧ z ∈ stateRoom) ∧ z ∈ parameterRoom) ∧ z ∈ slotRoom)) at hz
      rcases hz with ⟨⟨⟨hbg, hnz⟩, ⟨hbg', hunit⟩⟩,
        ⟨⟨⟨hamp, hstate⟩, hparameter⟩, hslot⟩⟩
      have hbg' : z ∈ fastTrueAnalyticBackgroundRoom g E := by
        change z ∈ O at hbg
        exact hbg
      have hnz' : g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 := by
        change denominator z ≠ 0 at hnz
        change g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0
        exact hnz
      have hfloor : 2048 * cutoff < ‖g.ratioUnit E z.1.2‖ := by
        change 2048 * cutoff < ‖unit z‖ at hunit
        change 2048 * cutoff < ‖g.ratioUnit E z.1.2‖
        exact hunit
      change z ∈ fastTrueAnalyticBackgroundRoom g E ∧
        ‖fastAmplitudes z.2‖ < 2 * amplitude ∧
        ‖z.2.2.2.1‖ < 2 * state ∧
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * parameter ∧
        (∀ t, ‖z.1.1 t‖ < 2 * slot) ∧
        g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
        2048 * cutoff < ‖g.ratioUnit E z.1.2‖
      exact ⟨hbg', hamp, hstate, hparameter, hslot, hnz', hfloor⟩
  rw [hRoomEq]
  exact (hNonzeroRelativeOpen.inter hUnitRelativeOpen).inter hBaseOpen

/- Proof sketch. Work on the open larger room `fastTrueAnalyticRoom`: each ordinary background coordinate is analytic there, and
`fastTrueAnalyticRoom_contains_jointWideRoom` includes the target joint wide room. Off the natural charges the value is the
constant `0`. At `ν = j`, it is `fastFullChargeTerm S Q j Dv LDv q h pt` with `Q = fastGevreyDegree κ.gevrey p` fixed,
`h = c⁻¹`, and a finite sum over `i < Q`.
(1) `h y = y_inv (1 + Σ den·y) / (unit (1 + Σ num·y))` (`inv_div` on `RationalPoleRatio.value`) is analytic: the denominator
`g.ratioUnit E y.2 * (1 + Σ num·y)` is nonzero by the room clause, `ratioUnit` is a constant times `exp` of the analytic
backgrounds, and the corrections are linear in `y.1` with constant coefficients. (2) `Dv`, `q`, and `LDv` are linear in `y.1`;
the free coefficient point is `pt = q.2`, so `hcoef` applies directly at `(q.2.2.2.1, q.2.2.2.2)`. (3) Each term of the inner
series over `(μ, ell)` is analytic and bounded by `κ.gevreyRate^i i! · maj μ ell · (2 κ.amplitude)^deg · R^ell`, with
`R = card slots + 1`, `‖Dv‖ ≤ 1`, and `‖LDv‖ ≤ R`. The majorant is summable over the product index. Rewrite the nested `tsum`
as a product `tsum` using `tsum_prod'`; the local `analyticOnNhd_tsum_countable_bound` lemma above gives analyticity of the sum.
Finite sums and products of analytic functions conclude. Consumer: `fastBaseValueAt_analytic_joint` (FastValueAnalytic.lean),
hence the word jets. -/
/-- On stage `true` the presentation values at a free coefficient point are holomorphic on the joint wide rooms, given
holomorphic endpoint coefficients on twice the state and parameter radii. Source: `08-mixed.tex:664–675,1073–1137,1175–1183`. -/
private theorem fastTrueAnalyticRoom_contains_jointWideRoom
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S)
    (cutoff slot amplitude state parameter ν : ℝ) (p : ℤ) :
    fastJointWideRoom g (fastChartData A) Φ cutoff slot amplitude state parameter ν true p ⊆
      fastTrueAnalyticRoom g (fastExtension D) cutoff slot amplitude state parameter := by
  let E := fastExtension D
  intro z hz
  have hraw := hz
  simp only [fastJointWideRoom] at hraw
  rcases hraw with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hstage, hfloor⟩
  have hE : z.1.2 ∈ E.domain := by
    have hOrd := hordinary
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at hOrd
    exact hOrd.1.1.1
  have hbackground : z ∈ fastTrueAnalyticBackgroundRoom g E := by
    apply Set.mem_iInter.mpr
    intro l
    simpa only [Set.mem_ofPred_eq] using E.background_analytic l z.1.2 hE
  change z ∈ fastTrueAnalyticRoom g E cutoff slot amplitude state parameter
  exact ⟨hbackground, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩

theorem fastBaseValueAt_true_analytic_joint {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ)
    (hcoef : ∀ (degree ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
      AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
        {v : FastEndpointOrdinaryPoint S | ‖v.1‖ < 2 * κ.state ∧ ‖v.2 - complexify S.parameterCenter‖ < 2 * κ.parameter}) :
    AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2)
      (fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p) := by
  classical
  let E := fastExtension D
  let Y := fastChartData A
  let J := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  let targetU := fastJointWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  let U := fastTrueAnalyticRoom g E κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
  have hUopen : IsOpen U := fastTrueAnalyticRoom_isOpen g E κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
  have roomFacts (z : J) (hz : z ∈ U) :
      z ∈ fastTrueAnalyticBackgroundRoom g E ∧
        ‖fastAmplitudes z.2‖ < 2 * κ.amplitude ∧
        ‖z.2.2.2.1‖ < 2 * κ.state ∧
        ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
        (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
        g.ratioUnit E z.1.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
        2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ := by
    change z ∈ fastTrueAnalyticBackgroundRoom g E ∧
      ‖fastAmplitudes z.2‖ < 2 * κ.amplitude ∧
      ‖z.2.2.2.1‖ < 2 * κ.state ∧
      ‖z.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
      (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
      2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ at hz
    exact hz
  have hTargetSub : targetU ⊆ U :=
    fastTrueAnalyticRoom_contains_jointWideRoom g Φ κ.cutoff κ.slot κ.amplitude
      κ.state κ.parameter ν p
  have hOrdAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.2) z := by
    convert (analyticAt_snd.comp analyticAt_fst) using 1 <;> rfl
  have hSlotsAt (z : J) : AnalyticAt ℂ (fun w : J => w.1.1) z := by
    convert (analyticAt_fst.comp analyticAt_fst) using 1 <;> rfl
  have hSlotCoordinateAt (z : J) (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun w : J => w.1.1 t) z := by
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t).analyticAt _).comp (hSlotsAt z)
  have hAmplitudeCoordinateAt (z : J) (t : Fin (S.left.count + S.right.count)) :
      AnalyticAt ℂ (fun w : J => fastAmplitudes w.2 t) z := by
    have h := (fastTrueAmplitudeCoordinate_analyticAt (S := S) t z.2).comp analyticAt_snd
    convert h using 1 <;> rfl
  have hShiftAt (z : J) :
      AnalyticAt ℂ (fun w : J => fastSlotAt g w.1.1 .shift trivial) z := by
    simpa [fastSlotAt] using hSlotCoordinateAt z
      (fastSlotEquiv g ⟨.shift, trivial⟩)
  have hChargeAt (z : J) :
      AnalyticAt ℂ (fun w : J => fastSlotAt g w.1.1 .charge trivial) z := by
    simpa [fastSlotAt] using hSlotCoordinateAt z
      (fastSlotEquiv g ⟨.charge, trivial⟩)
  have hLDAt (z : J) :
      AnalyticAt ℂ (fun w : J => fastLDValue g w.1.1) z := by
    unfold fastLDValue
    apply Finset.analyticAt_fun_sum Finset.univ
    intro s hs
    have hcoord := hSlotCoordinateAt z (fastSlotEquiv g s)
    rcases s with ⟨s, hsvalid⟩
    cases s with
    | shiftNode l => simpa using hcoord
    | shiftOrdinary => simpa using hcoord
    | charge => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | shift => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | inverse => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | thetaNode c l => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | thetaOrdinary c => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
    | leadInverse c => simpa using (analyticAt_const (x := z) :
        AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)
  have hCoefficientMapAt (z : J) :
      AnalyticAt ℂ (fun w : J => (w.2.2.2.1, w.2.2.2.2)) z := by
    have h := (fastTrueEndpointOrdinaryProjection_analyticAt (S := S) z.2).comp analyticAt_snd
    convert h using 1 <;> rfl
  have hUnitAt (z : J) (hz : z ∈ U) :
      AnalyticAt ℂ (fun w : J => g.ratioUnit E w.1.2) z := by
    have hBackground := (roomFacts z hz).1
    have hBackgroundAt (l : Fin m) :
        AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2 := by
      have h := Set.mem_iInter.mp hBackground l
      change AnalyticAt ℂ (fun w : ComplexSpace n => E.background w l) z.1.2 at h
      exact h
    have hBg (l : Fin m) : AnalyticAt ℂ (fun w : J => E.background w.1.2 l) z := by
      have hbg : AnalyticAt ℂ (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
          ComplexSpace n => E.background w.2 l) z.1 :=
        (hBackgroundAt l).comp analyticAt_snd
      convert hbg.comp analyticAt_fst using 1 <;> rfl
    have hExponent : AnalyticAt ℂ (fun w : J =>
        E.background w.1.2 (g.leadingNode 1) -
          E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
          E.background w.1.2 g.ratioNode) z :=
      (hBg _ |>.sub (hBg _)).sub (hBg _)
    have hAnalytic : AnalyticAt ℂ (fun w : J =>
        ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
          Complex.exp (E.background w.1.2 (g.leadingNode 1) -
            E.background w.1.2 (g.leadingNode (otherMixedClock 1)) -
            E.background w.1.2 g.ratioNode)) z :=
      analyticAt_const.mul (analyticAt_cexp.comp hExponent)
    simpa [MixedUnbalancedGeometry.ratioUnit] using hAnalytic
  have hNumeratorAt (z : J) : AnalyticAt ℂ
      (fun w : J => 1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ (fun w : J =>
        fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul (c := fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
    simpa [smul_eq_mul, fastPoleRatio] using hscalar
  have hDenominatorCorrectionAt (z : J) : AnalyticAt ℂ
      (fun w : J => 1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro t ht
    have hscalar : AnalyticAt ℂ (fun w : J =>
        fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 • w.1.1 t) z :=
      (hSlotCoordinateAt z t).const_smul
        (c := fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1)
    simpa [smul_eq_mul, fastPoleRatio] using hscalar
  have hInverseRatioEq :
      (fun z : J => ((fastPoleRatio g E).value z.1)⁻¹) =
        (fun z => z.1.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) /
          (g.ratioUnit E z.1.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t))) := by
    funext z
    simp [RationalPoleRatio.value, fastPoleRatio, inv_div]
  have hInverseRatioAt (z : J) (hz : z ∈ U) :
      AnalyticAt ℂ (fun w : J => ((fastPoleRatio g E).value w.1)⁻¹) z := by
    have hnonzero := (roomFacts z hz).2.2.2.2.2.1
    have hnumerator := (hSlotCoordinateAt z (fastPoleRatio g E).inverseSlot).mul
      (hDenominatorCorrectionAt z)
    have hdenominator := (hUnitAt z hz).mul (hNumeratorAt z)
    have hdenominatorNe : g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 := by
      exact hnonzero
    have halt : AnalyticAt ℂ (fun w : J =>
        w.1.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t w.1.2 * w.1.1 t) /
          (g.ratioUnit E w.1.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t w.1.2 * w.1.1 t))) z := by
      exact hnumerator.div hdenominator hdenominatorNe
    rw [hInverseRatioEq]
    exact halt
  let Index := (MixedFastIndex S × MixedFastIndex S) × ℕ
  let R : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (FastSlotIndex g))]
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  · let degree : ℕ := hν.choose
    let Q : ℕ := fastGevreyDegree κ.gevrey p
    obtain ⟨maj, hmaj0, hmajSummable, hcoefBound⟩ := κ.endpoint_gevrey degree R hR
    let G : Index → ℝ := fun w =>
      maj w.1 w.2 * (2 * κ.amplitude) ^
        (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) * R ^ w.2
    let alpha : ℕ → ℝ := fun i => κ.gevreyRate ^ i * (i.factorial : ℝ)
    have hGsum : Summable G := by
      simpa [G] using hmajSummable
    have hamp0 : 0 ≤ 2 * κ.amplitude := by linarith [κ.amplitude_pos]
    have hR0 : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 1) hR
    have hrate0 : 0 ≤ κ.gevreyRate := κ.gevreyRate_pos.le
    have hGnonneg (w : Index) : 0 ≤ G w := by
      dsimp [G]
      exact mul_nonneg (mul_nonneg (hmaj0 w.1 w.2)
        (pow_nonneg hamp0 _)) (pow_nonneg hR0 _)
    have halpha (i : ℕ) : 0 ≤ alpha i := by
      dsimp [alpha]
      exact mul_nonneg (pow_nonneg hrate0 _) (Nat.cast_nonneg _)
    let term : ℕ → J → Index → ℂ := fun i z w =>
      fastEndpointInfinityCoefficient S degree w.2 i w.1
          (z.2.2.2.1, z.2.2.2.2) *
        fastMonomial (fastAmplitudes z.2) (fun t => w.1.1 t + w.1.2 t) *
        (fastSlotAt g z.1.1 .shift trivial) ^ (fastPairSteps S w.1 - w.2) *
        (fastLDValue g z.1.1) ^ w.2
    have hTermAnalytic : ∀ i w, AnalyticOnNhd ℂ (fun z : J => term i z w) U := by
      intro i w z hz
      rcases roomFacts z hz with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩
      have hcoeffAt : AnalyticAt ℂ
          (fun q : J => fastEndpointInfinityCoefficient S degree w.2 i w.1
            (q.2.2.2.1, q.2.2.2.2)) z := by
        let point : FastEndpointOrdinaryPoint S := (z.2.2.2.1, z.2.2.2.2)
        have houter : AnalyticAt ℂ
            (fastEndpointInfinityCoefficient S degree w.2 i w.1) point :=
          hcoef degree w.2 i w.1 point ⟨hstate, hparameter⟩
        have h := houter.comp_of_eq (hCoefficientMapAt z) (by simp [point])
        convert h using 1 <;> ext q <;> rfl
      have hmonomialAt : AnalyticAt ℂ
          (fun q : J => fastMonomial (fastAmplitudes q.2)
            (fun t => w.1.1 t + w.1.2 t)) z := by
        unfold fastMonomial
        apply Finset.analyticAt_fun_prod Finset.univ
        intro t ht
        exact (hAmplitudeCoordinateAt z t).pow (w.1.1 t + w.1.2 t)
      have htermAt := ((hcoeffAt.mul hmonomialAt).mul
        ((hShiftAt z).pow (fastPairSteps S w.1 - w.2))).mul ((hLDAt z).pow w.2)
      convert htermAt using 1 <;> ext q <;> simp [term, Prod.eta]
    have hTermBound : ∀ i w z, z ∈ U → ‖term i z w‖ ≤ alpha i * G w := by
      intro i w z hz
      rcases roomFacts z hz with ⟨hordinary, hamp, hstate, hparameter, hslots, hnonzero, hfloor⟩
      have hsmall : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
          ‖z.1.1 t‖ ≤ 1 / 8 := by
        intro t
        have ht := hslots t
        linarith [κ.slot_le]
      have hDv : ‖fastSlotAt g z.1.1 .shift trivial‖ ≤ 1 := by
        have hs := hsmall (fastSlotEquiv g ⟨.shift, trivial⟩)
        have heq : fastSlotAt g z.1.1 .shift trivial =
            z.1.1 (fastSlotEquiv g ⟨.shift, trivial⟩) := rfl
        rw [heq]
        linarith
      have hLD : ‖fastLDValue g z.1.1‖ ≤ R := by
        unfold fastLDValue
        have hterm : ∀ s : FastSlotIndex g,
            ‖(match s.1 with
              | .shiftNode _ => 1
              | .shiftOrdinary => 1
              | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ ≤ 1 := by
          intro s
          rcases s with ⟨s1, hs1⟩
          cases s1 with
          | shiftNode l =>
              have h := hsmall (fastSlotEquiv g ⟨.shiftNode l, hs1⟩)
              simpa only [one_mul] using h.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)
          | shiftOrdinary =>
              have h := hsmall (fastSlotEquiv g ⟨.shiftOrdinary, hs1⟩)
              simpa only [one_mul] using h.trans (by norm_num : (1 / 8 : ℝ) ≤ 1)
          | _ => simp
        calc
          ‖∑ s : FastSlotIndex g,
              (match s.1 with
                | .shiftNode _ => 1
                | .shiftOrdinary => 1
                | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ ≤
              ∑ s : FastSlotIndex g,
                ‖(match s.1 with
                  | .shiftNode _ => 1
                  | .shiftOrdinary => 1
                  | _ => 0 : ℂ) * z.1.1 (fastSlotEquiv g s)‖ := norm_sum_le _ _
          _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) :=
            Finset.sum_le_sum fun s hs => hterm s
          _ = (Fintype.card (FastSlotIndex g) : ℝ) := by simp
          _ ≤ R := by dsimp [R]; linarith
      have hmonomial :
          ‖fastMonomial (fastAmplitudes z.2) (fun t => w.1.1 t + w.1.2 t)‖ ≤
            (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) := by
        unfold fastMonomial
        calc
          ‖∏ t, fastAmplitudes z.2 t ^ (w.1.1 t + w.1.2 t)‖ ≤
              ∏ t, ‖fastAmplitudes z.2 t ^ (w.1.1 t + w.1.2 t)‖ := Finset.norm_prod_le _ _
          _ = ∏ t, ‖fastAmplitudes z.2 t‖ ^ (w.1.1 t + w.1.2 t) := by simp
          _ ≤ ∏ t, (2 * κ.amplitude) ^ (w.1.1 t + w.1.2 t) := by
            refine Finset.prod_le_prod₀ (fun t ht => pow_nonneg (norm_nonneg _) _) ?_
            intro t ht
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_le_pi_norm _ t).trans hamp.le) _
          _ = (2 * κ.amplitude) ^ ∑ t, (w.1.1 t + w.1.2 t) := by
            rw [Finset.prod_pow_eq_pow_sum]
          _ = (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) := by
            simp [additiveFastDegree, Finset.sum_add_distrib]
      have hcoeff : ‖fastEndpointInfinityCoefficient S degree w.2 i w.1
          (z.2.2.2.1, z.2.2.2.2)‖ ≤ alpha i * maj w.1 w.2 := by
        simpa [alpha] using hcoefBound w.2 i w.1 z.2.2.2.1 z.2.2.2.2 hstate hparameter
      have hDpow : ‖(fastSlotAt g z.1.1 .shift trivial) ^
          (fastPairSteps S w.1 - w.2)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hDv
      have hLDpow : ‖(fastLDValue g z.1.1) ^ w.2‖ ≤ R ^ w.2 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hLD w.2
      have hbase0 : 0 ≤ alpha i * maj w.1 w.2 :=
        mul_nonneg (halpha i) (hmaj0 w.1 w.2)
      have hampow0 : 0 ≤ (2 * κ.amplitude) ^
          (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) :=
        pow_nonneg hamp0 _
      have hRpow0 : 0 ≤ R ^ w.2 := pow_nonneg hR0 _
      dsimp [term]
      rw [norm_mul, norm_mul, norm_mul]
      calc
        _ ≤ (alpha i * maj w.1 w.2) *
            (2 * κ.amplitude) ^
              (additiveFastDegree w.1.1 + additiveFastDegree w.1.2) * 1 * R ^ w.2 := by
              gcongr <;> try assumption <;> positivity
        _ = alpha i * G w := by
              simp only [G]
              ring
    have hProductSeriesAnalytic : ∀ i, AnalyticOnNhd ℂ
        (fun z : J => ∑' w : Index, term i z w) U := by
      intro i
      exact analyticOnNhd_tsum_countable_bound hUopen
        (f := fun w z => term i z w) (u := fun w => alpha i * G w)
        (hGsum.mul_left (alpha i)) (fun w => hTermAnalytic i w)
        (fun w z hz => hTermBound i w z hz)
    have hNestedSeriesAnalytic : ∀ i, AnalyticOnNhd ℂ
        (fun z : J => ∑' μ : MixedFastIndex S × MixedFastIndex S,
          ∑' ell : ℕ, term i z (μ, ell)) U := by
      intro i
      apply (hProductSeriesAnalytic i).congr hUopen
      intro z hz
      have hsum : Summable (fun w : Index => term i z w) :=
        Summable.of_norm_bounded (hGsum.mul_left (alpha i))
          (fun w => hTermBound i w z hz)
      exact hsum.tsum_prod
    have hFullAnalytic : AnalyticOnNhd ℂ
        (fun z : J => fastFullChargeTerm S Q degree
          (fastSlotAt g z.1.1 .shift trivial) (fastLDValue g z.1.1)
          (fastSlotAt g z.1.1 .charge trivial) ((fastPoleRatio g E).value z.1)⁻¹ z.2) U := by
      intro z hz
      have hfront : AnalyticAt ℂ
          (fun w : J => if degree = 0 then (1 : ℂ) else fastSlotAt g w.1.1 .charge trivial) z := by
        by_cases hdegree : degree = 0
        · simpa [hdegree] using (analyticAt_const (x := z) :
            AnalyticAt ℂ (fun _ : J => (1 : ℂ)) z)
        · simpa [hdegree] using hChargeAt z
      have hfinite : AnalyticAt ℂ (fun w : J =>
          ∑ i ∈ Finset.range Q, ((fastPoleRatio g E).value w.1)⁻¹ ^ i *
            ∑' μ : MixedFastIndex S × MixedFastIndex S,
              ∑' ell : ℕ, term i w (μ, ell)) z := by
        apply Finset.analyticAt_fun_sum (Finset.range Q)
        intro i hi
        exact (hInverseRatioAt z hz).pow i |>.mul (hNestedSeriesAnalytic i z hz)
      change AnalyticAt ℂ (fun w : J => fastFullChargeTerm S Q degree
        (fastSlotAt g w.1.1 .shift trivial) (fastLDValue g w.1.1)
        (fastSlotAt g w.1.1 .charge trivial) ((fastPoleRatio g E).value w.1)⁻¹ w.2) z
      simp only [fastFullChargeTerm]
      exact hfront.mul hfinite
    have hValueAnalytic : AnalyticOnNhd ℂ
        (fun z : J => fastBaseValueAt g E Φ κ.cutoff κ.gevrey ν true p z.1 z.2) U := by
      simpa [fastBaseValueAt, hν, Q, E] using hFullAnalytic
    have hValueTarget := hValueAnalytic.mono hTargetSub
    simpa [targetU, E] using hValueTarget
  · intro z hz
    simpa [fastBaseValueAt, hν] using (analyticAt_const (x := z) :
      AnalyticAt ℂ (fun _ : J => (0 : ℂ)) z)

end Hilbert16.MixedLayers
