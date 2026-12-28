import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.MixedPassagePieces
import Hilbert16.MixedLayers.Pending.SmallWeightRoomNorm
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallValue_analyticOnNhd_uniform_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {f : ι → ComplexSpace n → ℂ} {g : ComplexSpace n → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hfg : TendstoUniformlyOn f g l U) : AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hmap : MapsTo (fun y : ComplexSpace n => x + y) (Metric.closedBall 0 R) U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using
      (lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
        (by dsimp [R]; linarith : R < r))
  let affine : ComplexSpace n → ComplexSpace n :=
    (fun _ : ComplexSpace n => x) + (id : ComplexSpace n → ComplexSpace n)
  have haffine (y : ComplexSpace n) : affine y = x + y := by simp [affine]
  have hmapAffine : MapsTo affine (Metric.closedBall 0 R) U := by
    intro y hy
    rw [haffine]
    exact hmap hy
  have hgU : ContinuousOn g U :=
    hfg.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun i => (hf i).continuousOn))
  have htranslate_cont : ContinuousOn affine (Metric.closedBall 0 R) :=
    (continuous_const.add continuous_id).continuousOn
  have hgcont : ContinuousOn (g ∘ affine) (Metric.closedBall 0 R) :=
    hgU.comp htranslate_cont hmapAffine
  have hdiff (i : ι) := (hf i).differentiableOn.comp
    ((differentiable_const x).add differentiable_id).differentiableOn hmapAffine
  let Bk : ι → C((Fin n → Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) := fun i =>
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (f i ∘ affine) (hdiff i).continuousOn
  let B : C((Fin n → Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) :=
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le (g ∘ affine) hgcont
  have hB : Tendsto Bk l (nhds B) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hfg _ (Metric.dist_mem_uniformity hε)] with i hi
    have hnorm : ‖Bk i - B‖ < ε := by
      apply ContinuousMap.norm_lt_iff (Bk i - B) hε |>.2
      intro ζ
      have hzU : affine
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ) ∈ U :=
        hmapAffine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall hR.le ζ)
      have hz := hi (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) hzU
      change dist (g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)))
        (f i (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))) < ε at hz
      have hz' : ‖f i (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
          g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε := by
        simpa only [dist_comm, dist_eq_norm] using hz
      change ‖f i (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
        g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε
      exact hz'
    rw [dist_eq_norm]
    exact hnorm
  have hrep (i : ι) (y : ComplexSpace n) (hy : y ∈ Metric.ball 0 R) :
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk i) y =
        f i (affine y) := by
    simpa only [Bk, affine, Function.comp_apply] using
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq hR (hdiff i) hy)
  have hcauchy (y : ComplexSpace n) :
      Tendsto (fun i => Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk i) y)
        l (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) := by
    let K := ∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent (R := R) j y
    have hmul : Tendsto (fun i => Bk i * K) l (nhds (B * K)) := hB.mul_const K
    have hclm :=
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional R hR.le n).continuous
        |>.tendsto (B * K)
    have h := hclm.comp hmul
    simpa only [Function.comp_def,
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform, K] using h
  have hmap_ball : ∀ y ∈ Metric.ball 0 R, x + y ∈ U := by
    intro y hy
    exact hmap (Metric.ball_subset_closedBall hy)
  have hEq : ∀ y ∈ Metric.ball 0 R,
      g (x + y) = Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y := by
    intro y hy
    have htoG : Tendsto (fun i => f i (x + y)) l (nhds (g (x + y))) :=
      hfg.tendsto_at (hmap_ball y hy)
    have htoC := hcauchy y
    have htoF : Tendsto (fun i => f i (x + y)) l
        (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun i => by
        simpa [affine] using hrep i y hy) htoC
    exact tendsto_nhds_unique htoG htoF
  have hanalytic : AnalyticAt ℂ (fun y : ComplexSpace n => g (x + y)) 0 := by
    apply (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform hR B
      (Metric.mem_ball_self hR)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hEq y hy).symm
  have hanalytic' : AnalyticAt ℂ (fun y : ComplexSpace n => g (x + y)) (x - x) := by
    simpa only [sub_self] using hanalytic
  have hcomp := hanalytic'.comp (f := fun y : ComplexSpace n => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

private theorem smallValue_analyticOnNhd_uniform_limit_finiteDim {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {f : ι → E → ℂ} {g : E → ℂ} {l : Filter ι} [NeBot l]
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (hfg : TendstoUniformlyOn f g l U) :
    AnalyticOnNhd ℂ g U := by
  let q : ℕ := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin q → ℂ) := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin q → ℂ) := {z | e.symm z ∈ U}
  let f' : ι → (Fin q → ℂ) → ℂ := fun i z => f i (e.symm z)
  let g' : (Fin q → ℂ) → ℂ := fun z => g (e.symm z)
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (f' i) U' := by
    intro i z hz
    have hzU : e.symm z ∈ U := by simpa [U'] using hz
    have hsymm : AnalyticAt ℂ (fun w : Fin q → ℂ => e.symm w) z :=
      (e.symm.toContinuousLinearMap.analyticOnNhd Set.univ) z (Set.mem_univ _)
    change AnalyticAt ℂ (fun w : Fin q → ℂ => f i (e.symm w)) z
    exact (hf i (e.symm z) hzU).comp hsymm
  have hfg' : TendstoUniformlyOn f' g' l U' := by
    rw [Metric.tendstoUniformlyOn_iff] at hfg ⊢
    intro ε hε
    filter_upwards [hfg ε hε] with i hi z hz
    exact hi (e.symm z) (by simpa [U'] using hz)
  have hg' := smallValue_analyticOnNhd_uniform_limit hU' hf' hfg'
  intro x hx
  have hx' : e x ∈ U' := by simpa [U']
  have heanalytic : AnalyticAt ℂ (fun z : E => e z) x :=
    (e.toContinuousLinearMap.analyticOnNhd Set.univ) x (Set.mem_univ _)
  have hcomp := (hg' (e x) hx').comp heanalytic
  have heq : (fun z : E => g' (e z)) = g := by
    funext z
    simp [g']
  change AnalyticAt ℂ (fun z : E => g' (e z)) x at hcomp
  simpa [heq] using hcomp

private theorem smallValue_analytic_tsum_of_summable_bound {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ} {v : ι → ℝ}
    (hv : Summable v) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hbound : ∀ i x, x ∈ U → ‖f i x‖ ≤ v i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  let p : Finset ι → E → ℂ := fun s x => ∑ i ∈ s, f i x
  have hp : ∀ s, AnalyticOnNhd ℂ (p s) U := by
    intro s
    have hsum : AnalyticOnNhd ℂ (∑ i ∈ s, fun x : E => f i x) U := by
      apply Finset.analyticOnNhd_sum
      intro i hi
      exact hf i
    change AnalyticOnNhd ℂ (fun x => ∑ i ∈ s, f i x) U
    simpa only [← Finset.sum_fn] using hsum
  have hlimit : TendstoUniformlyOn p (fun x => ∑' i, f i x) atTop U :=
    tendstoUniformlyOn_tsum hv hbound
  exact smallValue_analyticOnNhd_uniform_limit_finiteDim hU hp hlimit

private theorem smallPoleLattices_separated_close {S : MixedSpec} (ν : ℝ) {z z' : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hsep : (smallPoleLattices S ν).Separated z δ)
    (hclose : ‖z' - z‖ < δ / (2 * (mixedRetainedLatticeBound S ν : ℝ))) :
    (smallPoleLattices S ν).Separated z' (δ / 2) := by
  let N := mixedRetainedLatticeBound S ν
  have hN : 0 < N := by dsimp [N, mixedRetainedLatticeBound]; omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  intro i q
  let d : ℝ := (i.val : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hdN : d ≤ (N : ℝ) := by
    dsimp [d]
    have hiLt : i.val < N := by simpa [N, smallPoleLattices] using i.isLt
    have hi : i.val + 1 ≤ N := Nat.succ_le_of_lt hiLt
    exact_mod_cast hi
  have hsep' : δ ≤ ‖(d : ℂ) * z - (q : ℂ)‖ := by
    simpa [smallPoleLattices, N, d] using hsep i q
  have hpert : ‖((d : ℂ) * z' - (q : ℂ)) - ((d : ℂ) * z - (q : ℂ))‖ < δ / 2 := by
    have heq : ((d : ℂ) * z' - (q : ℂ)) - ((d : ℂ) * z - (q : ℂ)) = (d : ℂ) * (z' - z) := by ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.le]
    calc
      d * ‖z' - z‖ < d * (δ / (2 * (N : ℝ))) := mul_lt_mul_of_pos_left hclose hd
      _ ≤ (N : ℝ) * (δ / (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right hdN (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt hNr]
  have htri : ‖(d : ℂ) * z - (q : ℂ)‖ ≤
      ‖(d : ℂ) * z' - (q : ℂ)‖ +
        ‖((d : ℂ) * z' - (q : ℂ)) - ((d : ℂ) * z - (q : ℂ))‖ := by
    calc
      ‖(d : ℂ) * z - (q : ℂ)‖ =
          ‖((d : ℂ) * z' - (q : ℂ)) -
            (((d : ℂ) * z' - (q : ℂ)) - ((d : ℂ) * z - (q : ℂ)))‖ := by congr 1 <;> ring
      _ ≤ _ := norm_sub_le _ _
  have htotal : δ < ‖(d : ℂ) * z' - (q : ℂ)‖ + δ / 2 := by
    have hle := hsep'.trans htri
    linarith
  have htarget : δ / 2 ≤ ‖(d : ℂ) * z' - (q : ℂ)‖ := by linarith
  simpa [smallPoleLattices, d] using htarget

private theorem smallPoleLattices_admissible_isOpen {S : MixedSpec} (ν : ℝ) :
    IsOpen {z : ℂ | (smallPoleLattices S ν).Admissible z} := by
  apply Metric.isOpen_iff.mpr
  intro z hz
  rcases hz with ⟨δ, hδ, hsep⟩
  let N := mixedRetainedLatticeBound S ν
  have hN : 0 < N := by dsimp [N, mixedRetainedLatticeBound]; omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨δ / (2 * (N : ℝ)), div_pos hδ (by positivity), ?_⟩
  intro z' hz'
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hzclose : ‖z' - z‖ < δ / (2 * (mixedRetainedLatticeBound S ν : ℝ)) := by
    simpa [N, Metric.mem_ball, dist_eq_norm] using hz'
  exact smallPoleLattices_separated_close ν hδ hsep hzclose

private theorem smallValue_analyticAt_mixedComplexLayout (y : ComplexSpace a) :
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

private theorem smallValue_analyticAt_eval_fst {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (t : Fin d)
    (x : (Fin d → ℂ) × X) : AnalyticAt ℂ (fun q => q.1 t) x := by
  let ev : (Fin d → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) t
  have hev : AnalyticAt ℂ ev (x.1) := ev.analyticAt _
  have hfst : AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1) x := analyticAt_fst
  have hcomp := hev.comp hfst
  change AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1 t) x at hcomp
  exact hcomp

private theorem smallValue_analyticAt_clockShift {d : ℕ} (c : Fin 2)
    (x : (Fin d → ℂ) × (ℂ × ℂ)) : AnalyticAt ℂ (fun q => fastClockShift q.2 c) x := by
  by_cases hc : c = 0
  · simpa [fastClockShift, hc, Function.comp_def] using (analyticAt_fst.comp analyticAt_snd)
  · simpa [fastClockShift, hc, Function.comp_def] using (analyticAt_snd.comp analyticAt_snd)

private theorem smallValue_analyticAt_slotAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (s : FastSlot m) (hs : s.Valid g)
    (x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun q => fastSlotAt g q.1 s hs) x := by
  unfold fastSlotAt
  let ev : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
      (fastSlotEquiv g ⟨s, hs⟩)
  have hev := ev.analyticAt (x.1)
  have hfst : AnalyticAt ℂ (fun q => q.1) x := analyticAt_fst
  have hcomp := hev.comp hfst
  change AnalyticAt ℂ (fun q => q.1 (fastSlotEquiv g ⟨s, hs⟩)) x at hcomp
  exact hcomp

private theorem smallValue_coefficientPoint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) {w : ComplexSpace n}
    (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => fastCoefficientPoint Y z) w := by
  have hbounded : AnalyticAt ℂ
      (fun z => fun j : Fin a => (Y.bounded j).value z) w := by
    rw [analyticAt_pi_iff]
    intro j
    have hj : w ∈ (Y.bounded j).domain := by
      have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
          ⋂ j, (Y.bounded j).domain := by simpa [MixedChartData.ordinaryDomain] using hw
      exact hw'.2 _ (Set.mem_range.mpr ⟨j, rfl⟩)
    exact (Y.bounded j).analytic w hj
  have hlayout : AnalyticAt ℂ
      (fun z => mixedComplexLayout C (fun j : Fin a => (Y.bounded j).value z)) w :=
    (smallValue_analyticAt_mixedComplexLayout (C := C) _).comp hbounded
  have hcoeff : AnalyticAt ℂ
      (fun z => (mixedComplexLayout C (fun j : Fin a => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  simpa [fastCoefficientPoint] using hcoeff

private theorem smallValue_ratioUnit_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
        ⋂ j, (Y.bounded j).domain := by simpa [MixedChartData.ordinaryDomain] using hw
    rcases hw' with ⟨⟨⟨hE, _⟩, _⟩, _⟩
    exact hE
  have h0 := (E.background_analytic (g.leadingNode 0)).mono hE
  have h1 := (E.background_analytic (g.leadingNode (otherMixedClock 0))).mono hE
  have hr := (E.background_analytic g.ratioNode).mono hE
  have hexp : AnalyticOnNhd ℂ (fun w => Complex.exp
      (E.background w (g.leadingNode 0) - E.background w (g.leadingNode (otherMixedClock 0)) -
        E.background w g.ratioNode)) Y.ordinaryDomain := by
    exact (h0.sub h1 |>.sub hr).cexp
  have hconst : AnalyticOnNhd ℂ
      (fun _ : ComplexSpace n => ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ))
      Y.ordinaryDomain := analyticOnNhd_const
  change AnalyticOnNhd ℂ (fun w : ComplexSpace n =>
    ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) *
      Complex.exp (E.background w (g.leadingNode 0) -
        E.background w (g.leadingNode (otherMixedClock 0)) - E.background w g.ratioNode))
    Y.ordinaryDomain
  exact hconst.mul hexp

private theorem smallValue_smallSlotShift_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (x : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × (ℂ × ℂ)) :
    AnalyticAt ℂ (fun q => smallSlotShift g ν q.2 q.1) x := by
  rw [analyticAt_pi_iff]
  intro t
  have hcoord : ∀ j, AnalyticAt ℂ (fun q => q.1 j) x :=
    fun j => smallValue_analyticAt_eval_fst j x
  have hclock : ∀ c, AnalyticAt ℂ (fun q => fastClockShift q.2 c) x :=
    fun c => smallValue_analyticAt_clockShift c x
  have hslot : ∀ (s : FastSlot m) (hs : s.Valid g),
      AnalyticAt ℂ (fun q => fastSlotAt g q.1 s hs) x :=
    fun s hs => smallValue_analyticAt_slotAt g s hs x
  have hzt : AnalyticAt ℂ (fun q => q.1 t) x := hcoord t
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [smallSlotShift, hs]
      have h0 := hclock 0
      have h1 := hclock 1
      fun_prop
  | shift =>
      simp only [smallSlotShift, hs, fastSlotShift]
      have h1 := hclock (otherMixedClock 0)
      fun_prop
  | shiftNode _ =>
      simp only [smallSlotShift, hs, fastSlotShift]
      have h1 := hclock (otherMixedClock 0)
      fun_prop
  | shiftOrdinary =>
      simp only [smallSlotShift, hs, fastSlotShift]
      have h1 := hclock (otherMixedClock 0)
      have hshift := hslot .shift trivial
      fun_prop
  | inverse =>
      simp only [smallSlotShift, hs, fastSlotShift]
      fun_prop
  | thetaNode _ _ =>
      simp only [smallSlotShift, hs, fastSlotShift]
      fun_prop
  | thetaOrdinary c =>
      simp only [smallSlotShift, hs, fastSlotShift]
      have hc := hclock c
      have hlead := hslot (.leadInverse c) trivial
      fun_prop
  | leadInverse _ =>
      simp only [smallSlotShift, hs, fastSlotShift]
      fun_prop

private theorem smallValue_inverseRatio_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ Y.ordinaryDomain)
    (hden : g.ratioUnit E y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0) :
    AnalyticAt ℂ (fun z => smallInverseRatio g E z) y := by
  have hunit : AnalyticAt ℂ (fun z => g.ratioUnit E z.2) y := by
    exact ((smallValue_ratioUnit_analyticOnNhd g Y) y.2 hy).comp
      (analyticAt_snd)
  have hnum : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2) y := by
        change AnalyticAt ℂ
          (fun z => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallValue_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have hden' : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2) y := by
        change AnalyticAt ℂ
          (fun z => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallValue_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have hinv : AnalyticAt ℂ
      (fun z => z.1 (fastPoleRatio g E).inverseSlot) y := by
    exact smallValue_analyticAt_eval_fst (fastPoleRatio g E).inverseSlot y
  have hnumDen : AnalyticAt ℂ
      (fun z => z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) y := hinv.mul hden'
  have hdivDen : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) y := hunit.mul hnum
  have hratio := hnumDen.div hdivDen hden
  have hratioPoint : AnalyticAt ℂ (fun z :
      (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      (z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
        (g.ratioUnit E z.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))) y := by
    have heq : (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
          (g.ratioUnit E z.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))) =
        (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
          (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
            g.ratioUnit E z.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
      funext z
      rfl
    exact heq ▸ hratio
  have heq : (fun z => smallInverseRatio g E z) = fun z =>
      (z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
        (g.ratioUnit E z.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
    funext z
    simp [smallInverseRatio, smallTheta, fastPoleRatio]
  exact heq ▸ hratioPoint

private theorem smallValue_chargeSet_nonneg {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : ν ∈ smallChargeSet S) : 0 ≤ ν := by
  by_cases hzero : ν = 0
  · simp [hzero]
  · have htree : ν ∈ mixedTreeChargeSet S 0 := by
      simpa [smallChargeSet, hzero] using hν
    rcases htree with ⟨T, hT⟩
    rcases Finset.mem_image.mp hT with ⟨j, -, hEq⟩
    have hmain := I.costs.main_nonnegative T j
    rw [hEq] at hmain
    exact hmain

private theorem smallValue_baseSlotAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (s : FastSlot m) (hs : s.Valid g)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S} :
    AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 s hs) q := by
  let proj₁ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj₂ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj := proj₂.comp proj₁
  let ev : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
      (fastSlotEquiv g ⟨s, hs⟩)
  have hcomp := (ev.comp proj).analyticAt q
  change AnalyticAt ℂ (fun z => z.1.1 (fastSlotEquiv g ⟨s, hs⟩)) q at hcomp
  exact hcomp

private theorem smallValue_analyticAt_baseCoord {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (t : Fin (Fintype.card (FastSlotIndex g)))
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S} :
    AnalyticAt ℂ (fun z => z.1.1 t) q := by
  let proj₁ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj₂ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj := proj₂.comp proj₁
  let ev : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t
  have hcomp := (ev.comp proj).analyticAt q
  change AnalyticAt ℂ (fun z => z.1.1 t) q at hcomp
  exact hcomp

private theorem smallValue_analyticAt_baseOrdinary {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S} : AnalyticAt ℂ (fun z => z.1.2) q := by
  have hfst : AnalyticAt ℂ (fun z => z.1) q := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => z.2) q.1 := analyticAt_snd
  have h := hsnd.comp hfst
  change AnalyticAt ℂ (fun z => z.1.2) q at h
  exact h

private theorem smallValue_numeratorCorrection_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :
    AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q := by
  have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q := by
    change AnalyticAt ℂ
      (fun z => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * z.1.1 t) q
    exact analyticAt_const.mul (smallValue_analyticAt_baseCoord g t)
  have hsum : AnalyticAt ℂ
      (fun z => ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q :=
    Finset.analyticAt_fun_sum _ fun t _ => hterm t
  exact analyticAt_const.add hsum

private theorem smallValue_denominatorCorrection_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :
    AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q := by
  have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q := by
    change AnalyticAt ℂ
      (fun z => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 * z.1.1 t) q
    exact analyticAt_const.mul (smallValue_analyticAt_baseCoord g t)
  have hsum : AnalyticAt ℂ
      (fun z => ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q :=
    Finset.analyticAt_fun_sum _ fun t _ => hterm t
  exact analyticAt_const.add hsum

private theorem smallValue_ratioValue_eq_inverse {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hnum : g.ratioUnit E y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0)
    (hinv : y.1 (fastPoleRatio g E).inverseSlot ≠ 0)
    (hden : 1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0) :
    (fastPoleRatio g E).value y = (smallInverseRatio g E y)⁻¹ := by
  let A₀ : ℂ := g.ratioUnit E y.2 *
    (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)
  let B₀ : ℂ := y.1 (fastPoleRatio g E).inverseSlot *
    (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)
  have hA₀ : A₀ ≠ 0 := hnum
  have hB₀ : B₀ ≠ 0 := mul_ne_zero hinv hden
  have hvalue : (fastPoleRatio g E).value y = A₀ / B₀ := by
    simp [RationalPoleRatio.value, fastPoleRatio, A₀, B₀]
  have hsmall : smallInverseRatio g E y = B₀ / A₀ := by
    simp [smallInverseRatio, smallTheta, fastPoleRatio, A₀, B₀]
  rw [hvalue, hsmall]
  field_simp [hA₀, hB₀]

private theorem smallValue_slotPolydisc_isOpen {d : ℕ} {R : ℝ} :
    IsOpen {z : Fin d → ℂ | ∀ i, ‖z i‖ < R} := by
  have heq : {z : Fin d → ℂ | ∀ i, ‖z i‖ < R} = ⋂ i, {z : Fin d → ℂ | ‖z i‖ < R} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_norm.comp (continuous_apply i))

theorem smallValue_false_local_room {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) :
    ∃ (ρ poleδ : ℝ), 0 < ρ ∧ 0 < poleδ ∧
      (smallPoleLattices S ν).Separated ((fastPoleRatio g E).value q.1) poleδ ∧
      ∀ q' ∈ Metric.ball q ρ,
        q' ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p ∧
          ‖smallInverseRatio g E q.1‖ / 2 < ‖smallInverseRatio g E q'.1‖ ∧
          (smallPoleLattices S ν).Separated ((fastPoleRatio g E).value q'.1) (poleδ / 2) := by
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, hstage, hfloor⟩
  rcases hstage rfl with ⟨hinvSlot, hHnorm, hHsector, hbudget, hadmissible⟩
  rcases hadmissible with ⟨poleδ, hpoleδ, hpole⟩
  let Q := (fastPoleRatio g E).value
  let H := fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S => smallInverseRatio g E z.1
  let Cfun := fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S => (H z)⁻¹
  have hnumAt := smallValue_numeratorCorrection_analyticAt (E := E) g q
  have hdenAt := smallValue_denominatorCorrection_analyticAt (E := E) g q
  have hunitY : AnalyticAt ℂ (fun y => g.ratioUnit E y.2) q.1 :=
    ((smallValue_ratioUnit_analyticOnNhd g Y) q.1.2 hordinary).comp analyticAt_snd
  have hunitAt : AnalyticAt ℂ (fun z => g.ratioUnit E z.1.2) q :=
    hunitY.comp analyticAt_fst
  have hprodAt : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t)) q := hunitAt.mul hnumAt
  have hinvAt : AnalyticAt ℂ
      (fun z => z.1.1 (fastPoleRatio g E).inverseSlot) q :=
    smallValue_analyticAt_baseCoord g (fastPoleRatio g E).inverseSlot
  have hHAtY := smallValue_inverseRatio_analyticAt g Y hordinary hnum
  have hHAt : AnalyticAt ℂ H q := by
    exact hHAtY.comp analyticAt_fst
  have hHne : H q ≠ 0 := by
    have hdenProd : q.1.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t q.1.2 * q.1.1 t) ≠ 0 :=
      mul_ne_zero hinvSlot hden
    have hQne : Q q.1 ≠ 0 := by
      change _ / _ ≠ 0
      exact div_ne_zero hnum hdenProd
    have hQeq : Q q.1 = (H q)⁻¹ :=
      smallValue_ratioValue_eq_inverse g hnum hinvSlot hden
    intro hzero
    apply hQne
    rw [hQeq, hzero]
    simp
  have hCAt : AnalyticAt ℂ Cfun q := hHAt.inv hHne
  have hQeq : Q q.1 = Cfun q :=
    smallValue_ratioValue_eq_inverse g hnum hinvSlot hden
  have hAdmC : (smallPoleLattices S ν).Admissible (Cfun q) := by
    rw [← hQeq]
    exact ⟨poleδ, hpoleδ, hpole⟩
  let poleRadius : ℝ := poleδ / (2 * (mixedRetainedLatticeBound S ν : ℝ))
  have hNR : 0 < (mixedRetainedLatticeBound S ν : ℝ) := by
    have hN : 0 < mixedRetainedLatticeBound S ν := by
      dsimp [mixedRetainedLatticeBound]
      omega
    exact_mod_cast hN
  have hpoleRadius : 0 < poleRadius := by dsimp [poleRadius]; positivity
  have hOrdAt : AnalyticAt ℂ (fun z => z.1.2) q := smallValue_analyticAt_baseOrdinary g
  have hordinaryEvent : ∀ᶠ z in nhds q, z.1.2 ∈ Y.ordinaryDomain :=
    hOrdAt.continuousAt.preimage_mem_nhds
      ((isOpen_mixedChartData_ordinaryDomain Y).mem_nhds hordinary)
  have hCoeffAt : AnalyticAt ℂ (fun z => z.2) q := analyticAt_snd
  have hcoeffEvent : ∀ᶠ z in nhds q,
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    hCoeffAt.continuousAt.preimage_mem_nhds
      (I.normal.room_open.mem_nhds hcoeff)
  have hSlotVecAt : AnalyticAt ℂ (fun z => z.1.1) q := by
    let p₁ : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
      ContinuousLinearMap.fst ℂ _ _
    let p₂ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) := ContinuousLinearMap.fst ℂ _ _
    change AnalyticAt ℂ (fun z => z.1.1) q
    exact (p₂.comp p₁).analyticAt q
  have hslotRoom : ∀ᶠ z in nhds q,
      ∀ t, ‖z.1.1 t‖ < 2 * κ.slot :=
    hSlotVecAt.continuousAt.preimage_mem_nhds
      ((smallValue_slotPolydisc_isOpen.mem_nhds hslots))
  have hnumEvent : ∀ᶠ z in nhds q,
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 :=
    hprodAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hnum)
  have hdenEvent : ∀ᶠ z in nhds q,
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 :=
    hdenAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hden)
  have hunitNormAt : ContinuousAt (fun z => ‖g.ratioUnit E z.1.2‖) q :=
    hunitAt.continuousAt.norm
  have hfloorEvent : ∀ᶠ z in nhds q, 2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ :=
    hunitNormAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfloor)
  have hInvSlotAt : AnalyticAt ℂ
      (fun z => z.1.1 (fastPoleRatio g E).inverseSlot) q := hinvAt
  have hinvSlotEvent : ∀ᶠ z in nhds q,
      z.1.1 (fastPoleRatio g E).inverseSlot ≠ 0 :=
    hInvSlotAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hinvSlot)
  have hnormAt : ContinuousAt (fun z => ‖H z‖) q := hHAt.continuousAt.norm
  have hnormEvent : ∀ᶠ z in nhds q, ‖H z‖ < mixedRetainedRadius S :=
    hnormAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hHnorm)
  have hHcont : ContinuousAt H q := hHAt.continuousAt
  have hnormPos : 0 < ‖H q‖ := norm_pos_iff.mpr hHne
  have hnormLower : ‖H q‖ / 2 < ‖H q‖ := by linarith
  have hnormLowerEvent : ∀ᶠ z in nhds q, ‖H q‖ / 2 < ‖H z‖ :=
    hnormAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hnormLower)
  let sectorFn : _ → ℝ := fun z => -‖H z‖ / 2 - (H z).re
  have hsectorAt : ContinuousAt sectorFn q := by
    dsimp [sectorFn]
    fun_prop
  have hsectorVal : sectorFn q < 0 := by dsimp [sectorFn]; linarith [hHsector]
  have hsectorEvent : ∀ᶠ z in nhds q, sectorFn z < 0 :=
    hsectorAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hsectorVal)
  let budgetFn : _ → ℝ := fun z =>
    4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) * ‖H z‖
  have hbudgetAt : ContinuousAt budgetFn q := by
    dsimp [budgetFn]
    fun_prop
  have hbudgetEvent : ∀ᶠ z in nhds q,
      budgetFn z < (mixedRateDenominator S : ℝ) :=
    hbudgetAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hbudget)
  have hCball : Cfun q ∈ Metric.ball (Cfun q) poleRadius := Metric.mem_ball_self hpoleRadius
  have hCEvent : ∀ᶠ z in nhds q, Cfun z ∈ Metric.ball (Cfun q) poleRadius :=
    hCAt.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hCball)
  let Good : _ → Prop := fun z =>
    z.1.2 ∈ Y.ordinaryDomain ∧
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
      (∀ t, ‖z.1.1 t‖ < 2 * κ.slot) ∧
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 ∧
      2048 * κ.cutoff < ‖g.ratioUnit E z.1.2‖ ∧
      z.1.1 (fastPoleRatio g E).inverseSlot ≠ 0 ∧
      ‖H z‖ < mixedRetainedRadius S ∧ sectorFn z < 0 ∧
      budgetFn z < (mixedRateDenominator S : ℝ) ∧
      Cfun z ∈ Metric.ball (Cfun q) poleRadius ∧
      ‖H q‖ / 2 < ‖H z‖
  have hGoodEvent : ∀ᶠ z in nhds q, Good z := by
    filter_upwards [hordinaryEvent, hcoeffEvent, hslotRoom, hnumEvent, hdenEvent,
      hfloorEvent, hinvSlotEvent, hnormEvent, hsectorEvent, hbudgetEvent, hCEvent,
      hnormLowerEvent] with z hO hC hS hN hD hF hInv hHnorm' hSector hBudget hCball' hHlower
    exact ⟨hO, hC, hS, hN, hD, hF, hInv, hHnorm', hSector, hBudget, hCball', hHlower⟩
  have hGoodSet : {z | Good z} ∈ nhds q := hGoodEvent
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hGoodSet
  refine ⟨ρ, poleδ, hρ, hpoleδ, hpole, ?_⟩
  intro q' hq'
  have hgood := hball hq'
  rcases hgood with ⟨hO, hC, hS, hN, hD, hF, hInv, hHnorm', hSector, hBudget,
    hCball', hHlower⟩
  have hCclose : ‖Cfun q' - Cfun q‖ < poleRadius := by
    simpa [Metric.mem_ball, dist_eq_norm] using hCball'
  have hpoleC : (smallPoleLattices S ν).Separated (Cfun q) poleδ := by
    rw [← hQeq]
    exact hpole
  have hsep' := smallPoleLattices_separated_close ν hpoleδ hpoleC hCclose
  have hvalueEq := smallValue_ratioValue_eq_inverse g hN hInv hD
  have hAdm' : (smallPoleLattices S ν).Separated ((fastPoleRatio g E).value q'.1)
      (poleδ / 2) := by
    simpa [Cfun, H, hvalueEq] using hsep'
  have hroom' : q' ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p := by
    change q'.1.2 ∈ Y.ordinaryDomain ∧
      q'.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
      (∀ t, ‖q'.1.1 t‖ < 2 * κ.slot) ∧
      (g.ratioUnit E q'.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t q'.1.2 * q'.1.1 t) ≠ 0) ∧
      1 + ∑ t, (fastPoleRatio g E).denominator t q'.1.2 * q'.1.1 t ≠ 0 ∧
      ((false : Bool) = false →
        q'.1.1 (fastPoleRatio g E).inverseSlot ≠ 0 ∧
        ‖smallInverseRatio g E q'.1‖ < mixedRetainedRadius S ∧
        -‖smallInverseRatio g E q'.1‖ / 2 < (smallInverseRatio g E q'.1).re ∧
        4 * ((fastCutoff κ.cutoff p : ℝ) + mixedSmallSlopeShift S ν) *
          ‖smallInverseRatio g E q'.1‖ < (mixedRateDenominator S : ℝ) ∧
        (smallPoleLattices S ν).Admissible ((fastPoleRatio g E).value q'.1)) ∧
      2048 * κ.cutoff < ‖g.ratioUnit E q'.1.2‖
    refine ⟨hO, hC, hS, hN, hD, ?_, hF⟩
    intro _
    refine ⟨hInv, hHnorm', ?_, hBudget, ?_⟩
    · dsimp [sectorFn] at hSector
      linarith
    · exact ⟨poleδ / 2, half_pos hpoleδ, hAdm'⟩
  exact ⟨hroom', hHlower, hAdm'⟩

private theorem smallValue_base_true_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : ν ∈ smallChargeSet S)
    (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν true p) :
    AnalyticAt ℂ
      (fun q => smallBaseValueAt g E κ.cutoff κ.gevrey ν true p q.1 q.2) q := by
  have hνnonneg := smallValue_chargeSet_nonneg I hν
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, -, -⟩
  have hbaseSlot (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 s hs) q :=
    smallValue_baseSlotAt_analyticAt g s hs
  have hD : AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 .shift trivial) q :=
    hbaseSlot .shift trivial
  have hchargeSlot : AnalyticAt ℂ
      (fun z => fastSlotAt g z.1.1 .charge trivial) q := hbaseSlot .charge trivial
  have htheta (c : Fin 2) : AnalyticAt ℂ (fun z => smallTheta g c z.1.1) q := by
    unfold smallTheta
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact analyticAt_const.mul (smallValue_analyticAt_baseCoord g t)
  have hnumCorr : 1 + smallTheta g 0 q.1.1 ≠ 0 := by
    have hcorr :
        1 + ∑ t, (fastPoleRatio g E).numerator t q.1.2 * q.1.1 t ≠ 0 := by
      intro hz
      apply hnum
      simp [hz]
    simpa [smallTheta, fastPoleRatio] using hcorr
  have hdenCorr : 1 + smallTheta g (otherMixedClock 0) q.1.1 ≠ 0 := by
    have hcorr :
        1 + ∑ t, (fastPoleRatio g E).denominator t q.1.2 * q.1.1 t ≠ 0 := hden
    simpa [smallTheta, fastPoleRatio] using hcorr
  have hlead_ne (c : Fin 2) : (g.leadingCoeff c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (by simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos c)
  have hfactor (c : Fin 2) : AnalyticAt ℂ
      (fun z => (g.leadingCoeff c : ℂ) * (1 + smallTheta g c z.1.1)) q := by
    exact analyticAt_const.mul (analyticAt_const.add (htheta c))
  have hleadInv (c : Fin 2) : AnalyticAt ℂ
      (fun z => fastSlotAt g z.1.1 (.leadInverse c) trivial) q :=
    hbaseSlot (.leadInverse c) trivial
  have hotherNe : (g.leadingCoeff (otherMixedClock 0) : ℂ) *
      (1 + smallTheta g (otherMixedClock 0) q.1.1) ≠ 0 :=
    mul_ne_zero (hlead_ne _) hdenCorr
  have hprefactor (l : ℕ) : AnalyticAt ℂ
      (fun z => smallClockPrefactor g ν l z.1.1) q := by
    have hthetaFactor : AnalyticAt ℂ
        (fun z => 1 + smallTheta g (otherMixedClock 0) z.1.1) q :=
      analyticAt_const.add (htheta (otherMixedClock 0))
    have hthetaInv := hthetaFactor.inv hdenCorr
    have hleadInvConst : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) q :=
      analyticAt_const
    have hother := hthetaInv.mul hleadInvConst |>.mul (hleadInv (otherMixedClock 0))
    have hleft := (hfactor 0).pow (l + mixedSmallInverseShift S ν)
    have hlead := (hleadInv 0).pow (smallLeadPower S ν - (l + mixedSmallInverseShift S ν))
    have hright := hother.pow (mixedSmallInverseShift S ν)
    let pref : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) → ℂ :=
      (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S => (g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z.1.1)) ^
          (l + mixedSmallInverseShift S ν) *
        (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => fastSlotAt g z.1.1 (.leadInverse 0) trivial) ^
          (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
        (((fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 + smallTheta g (otherMixedClock 0) z.1.1)⁻¹) *
            (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
              MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) *
          (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => fastSlotAt g z.1.1 (.leadInverse (otherMixedClock 0)) trivial)) ^
          mixedSmallInverseShift S ν)
    have hprod : AnalyticAt ℂ pref q := by
      dsimp [pref]
      exact (hleft.mul hlead).mul hright
    have heq : (fun z => smallClockPrefactor g ν l z.1.1) = pref := by
      funext z
      simp [pref, smallClockPrefactor, mul_inv, mul_assoc]
    exact heq ▸ hprod
  have hcharge : AnalyticAt ℂ (fun z => smallChargeFactor g ν z.1.1) q := by
    by_cases hzero : ν = 0
    · simpa [smallChargeFactor, hzero] using
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 : ℂ)) q)
    · simpa [smallChargeFactor, hzero] using hchargeSlot
  have hstate : AnalyticAt ℂ (fun z => z.2.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  have hfree : AnalyticAt ℂ
      (fun z => smallFreeTerm S ν (fastSlotAt g z.1.1 .shift trivial) z.2) q := by
    unfold smallFreeTerm
    by_cases hzero : ν = 0
    · simp only [if_pos hzero]
      by_cases hd : S.damped = true
      · simp only [if_pos hd]
        exact (hD.pow (mixedRateDenominator S)).mul hstate
      · simp only [if_neg hd, one_mul]
        exact hstate
    · simp only [if_neg hzero]
      exact analyticAt_const
  have harg : AnalyticAt ℂ
      (fun z => (smallInverseRatio g E z.1,
        (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
    have hInvY := smallValue_inverseRatio_analyticAt g Y hordinary hnum
    have hInv := hInvY.comp analyticAt_fst
    exact hInv.prod (hD.prod analyticAt_snd)
  have hDsmall : ‖fastSlotAt g q.1.1 .shift trivial‖ < 1 / 2 := by
    have hslot := hslots (fastSlotEquiv g ⟨.shift, trivial⟩)
    have hbound : 2 * κ.slot ≤ 1 / 8 := by nlinarith [κ.slot_le]
    calc
      ‖fastSlotAt g q.1.1 .shift trivial‖ < 2 * κ.slot := hslot
      _ ≤ 1 / 8 := hbound
      _ < 1 / 2 := by norm_num
  have hpolyRoom :
      (fastSlotAt g q.1.1 .shift trivial, q.2) ∈
        mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    exact ⟨hDsmall, hcoeff⟩
  have hpoly (l : ℕ) : AnalyticAt ℂ
      (fun z => mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
        (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
    have hpolyNhd := I.charges.polynomial_analytic ν hνnonneg l (fastGevreyDegree κ.gevrey p)
    exact (hpolyNhd _ hpolyRoom).comp harg
  have hsum : AnalyticAt ℂ (fun z =>
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1.1 *
          mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
            (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
    apply Finset.analyticAt_fun_sum
    intro l hl
    exact (hprefactor l).mul (hpoly l)
  have hformula := hfree.add (hcharge.mul hsum)
  have heq : (fun z :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
      smallBaseValueAt g E κ.cutoff κ.gevrey ν true p z.1 z.2) =
      (fun z :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
        smallFreeTerm S ν (fastSlotAt g z.1.1 .shift trivial) z.2 +
        smallChargeFactor g ν z.1.1 *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z.1.1 *
              mixedSmallFullPolynomial S ν l (fastGevreyDegree κ.gevrey p)
                (smallInverseRatio g E z.1,
                  (fastSlotAt g z.1.1 .shift trivial, z.2))) := by
    funext z
    simp [smallBaseValueAt, hν]
  exact heq ▸ hformula

theorem smallValue_low_pole_denominator_bound {a b D δ d : ℝ} {h C : ℂ} {z : ℤ}
    (hD : 0 < D) (hd : 0 < d) (hh : h ≠ 0) (hC : C = h⁻¹)
    (ha : |a| = d / D) (hb : b = -a * ((z : ℝ) / d))
    (hsep : δ ≤ ‖(d : ℂ) * C - (z : ℂ)‖) :
    δ * ‖h‖ / D ≤ ‖(a : ℂ) + (b : ℂ) * h‖ := by
  have hdC : ‖(d : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hCdist : ‖C - (z : ℂ) / (d : ℂ)‖ =
      ‖(d : ℂ) * C - (z : ℂ)‖ / d := by
    have heq : C - (z : ℂ) / (d : ℂ) =
        ((d : ℂ) * C - (z : ℂ)) / (d : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
    rw [heq, norm_div, hdC]
  have hCdist' : δ / d ≤ ‖C - (z : ℂ) / (d : ℂ)‖ := by
    rw [hCdist]
    exact div_le_div_of_nonneg_right hsep hd.le
  have hbC : (b : ℂ) = -(a : ℂ) * ((z : ℂ) / (d : ℂ)) := by
    exact_mod_cast hb
  have hfactor : (a : ℂ) + (b : ℂ) * h =
      (a : ℂ) * h * (C - (z : ℂ) / (d : ℂ)) := by
    rw [hbC, hC]
    field_simp [hh, Complex.ofReal_ne_zero.mpr hd.ne']
    ring
  have hnorm : ‖(a : ℂ) + (b : ℂ) * h‖ = |a| * ‖h‖ *
      ‖C - (z : ℂ) / (d : ℂ)‖ := by
    rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hscale : 0 ≤ (d / D) * ‖h‖ := mul_nonneg (div_nonneg hd.le hD.le) (norm_nonneg _)
  calc
    δ * ‖h‖ / D = (d / D) * ‖h‖ * (δ / d) := by field_simp [ne_of_gt hD, ne_of_gt hd]
    _ ≤ (d / D) * ‖h‖ * ‖C - (z : ℂ) / (d : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hCdist' hscale
    _ = ‖(a : ℂ) + (b : ℂ) * h‖ := by rw [hnorm, ha]

private theorem smallValue_admissible_low_margin {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (m : ℕ)
    (hgroup : (mixedSlopeGroup T.cost 0 ν (mixedSmallSlopeIndex S ν m)).Nonempty)
    (h : ℂ) (hh : h ≠ 0) (poleδ : ℝ) (hpoleδ : 0 < poleδ)
    (hpole : (smallPoleLattices S ν).Separated h⁻¹ poleδ) :
    MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) h
      (poleδ * ‖h‖ / (mixedRateDenominator S : ℝ)) := by
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by exact_mod_cast I.costs.denominator_positive
  obtain ⟨j₀, hj₀mem⟩ := hgroup
  have hj₀data := Finset.mem_filter.mp hj₀mem
  have hj₀cost : mixedMainCost T.cost 0 j₀ = ν := by
    simpa [mixedCollisionCluster] using hj₀data.1
  let B := mixedSmallSlopeIndex S ν m
  let nB : ℤ := (m : ℤ) - (mixedSmallSlopeShift S ν : ℤ)
  have hBq : B = (nB : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [B, nB, mixedSmallSlopeIndex]
  obtain ⟨u, hu⟩ := (I.costs.lattice T j₀).1
  have hνcast : ν = ((T.cost j₀).1 : ℝ) := by
    simpa [mixedMainCost] using hj₀cost.symm
  let N := mixedRetainedLatticeBound S ν
  have hNpos : 0 < N := by dsimp [N, mixedRetainedLatticeBound]; omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  intro j hj hweak
  have hjne : mixedMainCost T.cost 0 j ≠ ν := by
    intro heq
    apply hj
    simpa [mixedCollisionCluster, heq]
  obtain ⟨v, hv⟩ := (I.costs.lattice T j).1
  obtain ⟨w, hw⟩ := (I.costs.lattice T j).2
  let n : ℤ := v - u
  let r : ℤ := w - nB
  let aQ : ℚ := (T.cost j).1 - (T.cost j₀).1
  let bQ : ℚ := (T.cost j).2 - B
  have haQ : aQ = (n : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [aQ, n]
    rw [hv, hu]
    field_simp [show (mixedRateDenominator S : ℚ) ≠ 0 by exact_mod_cast I.costs.denominator_positive.ne']
    push_cast
    ring
  have hbQ : bQ = (r : ℚ) / (mixedRateDenominator S : ℚ) := by
    dsimp [bQ, r]
    rw [hw, hBq]
    field_simp [show (mixedRateDenominator S : ℚ) ≠ 0 by exact_mod_cast I.costs.denominator_positive.ne']
    push_cast
    ring
  have hmainJ : mixedMainCost T.cost 0 j = ((T.cost j).1 : ℝ) := by
    simp [mixedMainCost]
  have hmainJ₀ : mixedMainCost T.cost 0 j₀ = ((T.cost j₀).1 : ℝ) := by
    simp [mixedMainCost]
  have haR : mixedMainCost T.cost 0 j - ν = (aQ : ℝ) := by
    rw [hmainJ, hνcast]
    dsimp [aQ]
    push_cast
    ring_nf
  have hbR : ((T.cost j).2 : ℝ) - (B : ℝ) = (bQ : ℝ) := by
    dsimp [bQ]
    push_cast
    ring_nf
  have ha : mixedMainCost T.cost 0 j - ν = (n : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [haR]
    exact_mod_cast haQ
  have hb : ((T.cost j).2 : ℝ) - (B : ℝ) = (r : ℝ) / (mixedRateDenominator S : ℝ) := by
    rw [hbR]
    exact_mod_cast hbQ
  have hn : n ≠ 0 := by
    intro hn0
    have hzero : mixedMainCost T.cost 0 j - ν = 0 := by rw [ha, hn0]; simp
    exact hjne (sub_eq_zero.mp hzero)
  have hmainNonneg := I.costs.main_nonnegative T j
  have hweakAbs : |mixedMainCost T.cost 0 j - ν| ≤ ν + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hweak, hmainNonneg, hν]
  have hratioAbs : |(n : ℝ)| / (mixedRateDenominator S : ℝ) ≤ ν + 1 := by
    simpa [ha, abs_div, abs_of_pos hDpos] using hweakAbs
  let d := n.natAbs
  have hdInt : (d : ℤ) = |n| := by
    dsimp [d]
    exact Int.natCast_natAbs n
  have hdAbs : (d : ℝ) = |(n : ℝ)| := by exact_mod_cast hdInt
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hdR : 0 < (d : ℝ) := by
    rw [hdAbs]
    exact abs_pos.mpr hnR
  have hdNat : 0 < d := by exact_mod_cast hdR
  have hdBoundR : (d : ℝ) ≤ (mixedRateDenominator S : ℝ) * (ν + 1) := by
    rw [hdAbs]
    simpa [mul_comm] using (div_le_iff₀ hDpos).mp hratioAbs
  have hdBoundCeil : d ≤ ⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ := by
    have hceil : (mixedRateDenominator S : ℝ) * (ν + 1) ≤
        (⌈(mixedRateDenominator S : ℝ) * (ν + 1)⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast hdBoundR.trans hceil
  have hdN : d ≤ N := by
    dsimp [N, mixedRetainedLatticeBound]
    omega
  let z : ℤ := -(n.sign * r)
  have hratioPole : -((r : ℝ) / (mixedRateDenominator S : ℝ)) /
      ((n : ℝ) / (mixedRateDenominator S : ℝ)) = (z : ℝ) / (d : ℝ) := by
    by_cases hnpos : 0 < n
    · have hsign : n.sign = 1 := Int.sign_eq_one_of_pos hnpos
      have hnposR : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hdval : (d : ℝ) = (n : ℝ) := by rw [hdAbs, abs_of_pos hnposR]
      simp [z, hsign, hdval]
      field_simp [ne_of_gt hDpos, hnR]
    · have hnneg : n < 0 := by omega
      have hsign : n.sign = -1 := Int.sign_eq_neg_one_of_neg hnneg
      have hnnegR : (n : ℝ) < 0 := by exact_mod_cast hnneg
      have hdval : (d : ℝ) = -(n : ℝ) := by rw [hdAbs, abs_of_neg hnnegR]
      simp [z, hsign, hdval]
      field_simp [ne_of_gt hDpos, hnR]
  have hratioLow : -(((T.cost j).2 : ℝ) - (B : ℝ)) /
      (mixedMainCost T.cost 0 j - ν) = (z : ℝ) / (d : ℝ) := by
    rw [ha, hb]
    exact hratioPole
  let aR := mixedMainCost T.cost 0 j - ν
  let bR := ((T.cost j).2 : ℝ) - (B : ℝ)
  have haAbs : |aR| = (d : ℝ) / (mixedRateDenominator S : ℝ) := by
    dsimp [aR]
    rw [ha, abs_div, abs_of_pos hDpos, hdAbs]
  have haNe : aR ≠ 0 := by
    intro hz
    have hn' : (n : ℝ) = 0 := by
      have hzero : (n : ℝ) / (mixedRateDenominator S : ℝ) = 0 := by
        rw [← ha]
        exact hz
      exact (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    exact hn (by exact_mod_cast hn')
  have hratioLow' : -bR / aR = (z : ℝ) / (d : ℝ) := by
    simpa [aR, bR] using hratioLow
  have hbPole : bR = -aR * ((z : ℝ) / (d : ℝ)) := by
    have h := hratioLow'
    field_simp [haNe, ne_of_gt hdR] at h
    have hbd : bR * (d : ℝ) = -aR * (z : ℝ) := by linarith
    calc
      bR = (bR * (d : ℝ)) / (d : ℝ) := by field_simp [ne_of_gt hdR]
      _ = (-aR * (z : ℝ)) / (d : ℝ) := by rw [hbd]
      _ = -aR * ((z : ℝ) / (d : ℝ)) := by ring
  have hCsep : poleδ ≤ ‖(d : ℂ) * h⁻¹ - (z : ℂ)‖ := by
    let i : Fin N := ⟨d - 1, by omega⟩
    have hs := hpole i z
    have hi : i.val = d - 1 := rfl
    have hmultiple : ((i.val : ℝ) + 1) = (d : ℝ) := by
      rw [hi]
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    simpa [smallPoleLattices, i, hmultiple] using hs
  have hbound := smallValue_low_pole_denominator_bound (a := aR) (b := bR)
    (D := (mixedRateDenominator S : ℝ)) (δ := poleδ) (d := (d : ℝ))
    (h := h) (C := h⁻¹) (z := z) hDpos hdR hh rfl haAbs hbPole hCsep
  simpa [MixedRetainedLowMargin, mixedRetainedDenominator, aR, bR] using hbound

private theorem smallValue_slope_product_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) (ν : ℝ) (M m : ℕ) (h : ℂ)
    (hm : m ≤ M)
    (hbudget : 4 * ((M : ℝ) + mixedSmallSlopeShift S ν) * ‖h‖ <
      (mixedRateDenominator S : ℝ)) :
    ‖(mixedSmallSlopeIndex S ν m : ℂ) * h‖ ≤ 1 / 4 := by
  have hD : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast I.costs.denominator_positive
  have hnum : |(m : ℝ) - (mixedSmallSlopeShift S ν : ℝ)| ≤
      (m : ℝ) + mixedSmallSlopeShift S ν := by
    rw [abs_le]
    constructor <;> nlinarith
  have hB : (mixedSmallSlopeIndex S ν m : ℝ) =
      ((m : ℝ) - mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) := by
    dsimp [mixedSmallSlopeIndex]
    push_cast
    ring
  have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  have habs : |(mixedSmallSlopeIndex S ν m : ℝ)| ≤
      ((M : ℝ) + mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) := by
    rw [hB, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hnum.trans (by nlinarith)) hD.le
  have hscaled : ((M : ℝ) + mixedSmallSlopeShift S ν) /
      (mixedRateDenominator S : ℝ) * ‖h‖ < 1 / 4 := by
    calc
      ((M : ℝ) + mixedSmallSlopeShift S ν) / (mixedRateDenominator S : ℝ) * ‖h‖ =
          (((M : ℝ) + mixedSmallSlopeShift S ν) * ‖h‖) /
            (mixedRateDenominator S : ℝ) := by ring
      _ < 1 / 4 := (div_lt_iff₀ hD).2 (by nlinarith [hbudget])
  have hnormB : ‖(mixedSmallSlopeIndex S ν m : ℂ)‖ =
      |(mixedSmallSlopeIndex S ν m : ℝ)| := by norm_cast
  rw [norm_mul, hnormB]
  exact (mul_le_mul_of_nonneg_right habs (norm_nonneg h)).trans hscaled.le

private theorem smallValue_fastMonomial_scale {S : MixedSpec} (z : ℂ)
    (xL : ComplexSpace S.left.count) (xR : ComplexSpace S.right.count)
    (μ : MixedFastIndex S) :
    fastMonomial (Fin.append (z • xL) (z • xR)) μ =
      z ^ additiveFastDegree μ * fastMonomial (Fin.append xL xR) μ := by
  simp only [fastMonomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  simp only [additiveFastDegree, Fin.sum_univ_add]
  ring

private theorem smallValue_tree_eventCount_le_fastDegree {S : MixedSpec}
    (T : OrderedMixedTree S) : T.eventCount ≤ ∑ p, additiveFastDegree (T.index p) := by
  have hdegree : ∀ p : Fin T.eventCount, 1 ≤ additiveFastDegree (T.index p) := by
    intro p
    rcases T.fast_event p with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
    · have hsingle : T.index p (Fin.castAdd S.right.count j) ≤
          additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      exact (Nat.succ_le_iff.mpr hpos).trans hsingle
    · have hsingle : T.index p (Fin.natAdd S.left.count j) ≤
          additiveFastDegree (T.index p) := by
        unfold additiveFastDegree
        exact Finset.single_le_sum (f := T.index p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      exact (Nat.succ_le_iff.mpr hpos).trans hsingle
  calc
    T.eventCount = ∑ _p : Fin T.eventCount, 1 := by simp
    _ ≤ ∑ p, additiveFastDegree (T.index p) :=
      Finset.sum_le_sum fun p _ => hdegree p

private theorem smallValue_tree_weight_scale {S : MixedSpec} (T : OrderedMixedTree S)
    (z : ℂ) (x : MixedCoefficientPoint S) :
    T.weight (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2) =
      z ^ (∑ p, additiveFastDegree (T.index p)) * T.weight x := by
  let xs : MixedCoefficientPoint S := (z • x.1, z • x.2.1, x.2.2.1, x.2.2.2)
  have hcoeff (p : Fin T.eventCount) :
      mixedEventCoefficient S (T.index p) (T.children p).length xs =
        mixedEventCoefficient S (T.index p) (T.children p).length x := by
    rfl
  have hmonomial (p : Fin T.eventCount) :
      fastMonomial (Fin.append (xs.1) (xs.2.1)) (T.index p) =
        z ^ additiveFastDegree (T.index p) *
          fastMonomial (Fin.append x.1 x.2.1) (T.index p) := by
    simpa [xs] using smallValue_fastMonomial_scale z x.1 x.2.1 (T.index p)
  let coeff : Fin T.eventCount → ℂ := fun p =>
    mixedEventCoefficient S (T.index p) (T.children p).length x
  let mono : Fin T.eventCount → ℂ := fun p =>
    fastMonomial (Fin.append x.1 x.2.1) (T.index p)
  let degree : Fin T.eventCount → ℕ := fun p => additiveFastDegree (T.index p)
  have hprod : ∏ p, coeff p * (z ^ degree p * mono p) =
      (∏ p, z ^ degree p) * (∏ p, coeff p * mono p) := by
    calc
      ∏ p, coeff p * (z ^ degree p * mono p) =
          (∏ p, coeff p) * ∏ p, z ^ degree p * mono p := Finset.prod_mul_distrib
      _ = (∏ p, coeff p) * ((∏ p, z ^ degree p) * ∏ p, mono p) := by
        rw [Finset.prod_mul_distrib]
      _ = (∏ p, z ^ degree p) * ((∏ p, coeff p) * ∏ p, mono p) := by ring
      _ = (∏ p, z ^ degree p) * ∏ p, coeff p * mono p := by
        rw [Finset.prod_mul_distrib]
  have hpow : (∏ p, z ^ degree p) = z ^ (∑ p, degree p) := by
    rw [Finset.prod_pow_eq_pow_sum]
  change x.2.2.1 ^ T.inputCount *
      (∏ p, mixedEventCoefficient S (T.index p) (T.children p).length xs *
        fastMonomial (Fin.append xs.1 xs.2.1) (T.index p)) =
    z ^ (∑ p, additiveFastDegree (T.index p)) *
      (x.2.2.1 ^ T.inputCount *
        (∏ p, mixedEventCoefficient S (T.index p) (T.children p).length x *
          fastMonomial (Fin.append x.1 x.2.1) (T.index p)) )
  simp_rw [hcoeff, hmonomial]
  rw [hprod, hpow]
  ring

private theorem smallValue_actual_term_norm_bound {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν δ : ℝ}
    (i : MixedSmallActualIndex S) (x : MixedCoefficientPoint S) (z f : ℂ)
    (hweight : ‖i.2.weight x‖ ≤ G.majorant i.2 /
      (64 * (1 + 4 / S.fastLower)) ^ i.2.eventCount)
    (hregularized : ‖f‖ ≤ (mixedSmallClusterBound S ν : ℝ) *
      (mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (i.2.eventCount + 1) /
          (i.2.eventCount.factorial : ℝ))))
    (hslow : ‖z‖ ≤ 1 / 2) :
    ‖(i.2.weight x * f) * z ^ i.1‖ ≤
      max 1 (mixedRetainedComponentPrefactor S ν δ / mixedSmallComponentPrefactor S ν) *
        mixedSmallActualMajorant G ν i := by
  let r : ℝ := mixedSmallResidueBase S
  let k : ℝ := 1 + 4 / S.fastLower
  let a : ℝ := 64 * k
  let c : ℝ := mixedSmallClusterBound S ν
  let P : ℝ := mixedSmallComponentPrefactor S ν
  let R : ℝ := mixedRetainedComponentPrefactor S ν δ
  let F : ℝ := (i.2.eventCount.factorial : ℝ)
  let M : ℝ := G.majorant i.2
  let C : ℝ := max 1 (R / P)
  change ‖(i.2.weight x * f) * z ^ i.1‖ ≤ C * (c * P * r * (M / F) * (1 / 2 : ℝ) ^ i.1)
  have hk : 0 < k := by dsimp [k]; have := S.fastLower_positive; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := by dsimp [r]; unfold mixedSmallResidueBase mixedSmallProductBase pairProductBase; positivity
  have hpaid : r ≤ a := by
    dsimp [a, r, k]
    calc
      mixedSmallResidueBase S ≤ 4 * (1 + 4 / S.fastLower) := I.coefficients.base_paid
      _ ≤ 64 * (1 + 4 / S.fastLower) := by
        have hk' : 0 ≤ 1 + 4 / S.fastLower := by positivity
        exact mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 64) hk'
  have hq0 : 0 ≤ r / a := div_nonneg hr ha.le
  have hq1 : r / a ≤ 1 := (div_le_one ha).2 hpaid
  have hM : 0 ≤ M := by dsimp [M]; exact G.majorant_nonnegative _
  have hc : 0 ≤ c := by dsimp [c]; exact Nat.cast_nonneg _
  have hP : 0 < P := by dsimp [P]; exact I.coefficients.prefactor_positive ν
  have hR : 0 ≤ R := by dsimp [R]; unfold mixedRetainedComponentPrefactor mixedRetainedWeakPrefactor pairProductPrefactor; positivity
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos i.2.eventCount
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRle : R ≤ C * P := by
    dsimp [C]
    have hdiv : R / P ≤ max 1 (R / P) := le_max_right _ _
    calc
      R = (R / P) * P := by field_simp [ne_of_gt hP]
      _ ≤ max 1 (R / P) * P := mul_le_mul_of_nonneg_right hdiv hP.le
  have hweight' : ‖i.2.weight x‖ ≤ M / a ^ i.2.eventCount := by
    simpa [M, a, k] using hweight
  have hreg' : ‖f‖ ≤ c * (R * (r ^ (i.2.eventCount + 1) / F)) := by
    simpa [c, R, r, F, mul_assoc] using hregularized
  have hregnonneg : 0 ≤ c * (R * (r ^ (i.2.eventCount + 1) / F)) := by positivity
  have hratioPow : (r / a) ^ i.2.eventCount ≤ 1 := pow_le_one₀ hq0 hq1
  have hfactorEq : M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) =
      (c * R * (r * (M / F))) * (r / a) ^ i.2.eventCount := by
    rw [div_pow, pow_succ]
    field_simp [ne_of_gt ha, ne_of_gt hF]
    <;> ring
  have hfactor : M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) ≤
      C * (c * P * r * (M / F)) := by
    rw [hfactorEq]
    have hbase : c * R * (r * (M / F)) ≤ c * (C * P) * (r * (M / F)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRle hc) (mul_nonneg hr (div_nonneg hM hF.le))
    have hpaidR : c * (C * P) * (r * (M / F)) ≤
        C * (c * P * r * (M / F)) := by
      have : c * (C * P) * (r * (M / F)) = C * (c * P * r * (M / F)) := by ring
      exact this.le
    calc
      (c * R * (r * (M / F))) * (r / a) ^ i.2.eventCount ≤
          (c * R * (r * (M / F))) * 1 :=
        mul_le_mul_of_nonneg_left hratioPow
          (mul_nonneg (mul_nonneg hc hR) (mul_nonneg hr (div_nonneg hM hF.le)))
      _ = c * R * (r * (M / F)) := by rw [mul_one]
      _ ≤ c * (C * P) * (r * (M / F)) := hbase
      _ ≤ C * (c * P * r * (M / F)) := hpaidR
  have hslowpow : ‖z‖ ^ i.1 ≤ (1 / 2 : ℝ) ^ i.1 :=
    pow_le_pow_left₀ (norm_nonneg _) hslow _
  have hscaleNonneg : 0 ≤ M / a ^ i.2.eventCount *
      (c * (R * (r ^ (i.2.eventCount + 1) / F))) := by
    exact mul_nonneg (div_nonneg hM (pow_nonneg ha.le _)) hregnonneg
  have hmajNonneg : 0 ≤ mixedSmallActualMajorant G ν i := by
    exact I.actual.majorant_nonnegative ν i
  calc
    ‖(i.2.weight x * f) * z ^ i.1‖ =
        (‖i.2.weight x‖ * ‖f‖) * ‖z‖ ^ i.1 := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ (M / a ^ i.2.eventCount *
        (c * (R * (r ^ (i.2.eventCount + 1) / F)))) * ‖z‖ ^ i.1 := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul hweight' hreg' (norm_nonneg _) (div_nonneg hM (pow_nonneg ha.le _))
      · exact pow_nonneg (norm_nonneg _) _
    _ ≤ (M / a ^ i.2.eventCount *
        (c * (R * (r ^ (i.2.eventCount + 1) / F)))) * (1 / 2 : ℝ) ^ i.1 :=
      mul_le_mul_of_nonneg_left hslowpow hscaleNonneg
    _ ≤ (C * (c * P * r * (M / F))) * (1 / 2 : ℝ) ^ i.1 :=
      mul_le_mul_of_nonneg_right hfactor (pow_nonneg (by norm_num) _)
    _ = C * mixedSmallActualMajorant G ν i := by
      simp [C, c, P, r, F, M, mixedSmallActualMajorant, mixedSmallActualScale, mul_assoc, mul_left_comm, mul_comm]

private theorem smallValue_regularized_bound_of_low_margin {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : 0 ≤ ν) (T : OrderedMixedTree S) (B : ℚ)
    (h : ℂ) (δ : ℝ) (hδ : 0 < δ) (hsector : MixedRetainedSector S B h)
    (hmargin : MixedRetainedLowMargin T ν B h δ)
    (hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty) (l : ℕ) :
    ‖mixedSmallRegularized S ν T B l h‖ ≤
      (mixedSmallClusterBound S ν : ℝ) * mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
  have hrad : mixedRetainedRadius S ≤ 1 := by
    have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
      unfold mixedNegativeSlopeConstant
      positivity
    unfold mixedRetainedRadius
    apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + mixedNegativeSlopeConstant S))).2
    nlinarith
  have hhnorm : ‖h‖ ≤ 1 := hsector.2.1.trans hrad
  have hfactorNonneg :
      0 ≤ mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
    unfold mixedRetainedComponentPrefactor mixedRetainedWeakPrefactor pairProductPrefactor
      mixedSmallResidueBase mixedSmallProductBase pairProductBase
    positivity
  have hterm : ∀ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
      ‖h ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
        mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
    intro k hk
    have hk' : k < (mixedSlopeGroup T.cost 0 ν B).card - l := Finset.mem_range.mp hk
    have hcomponent := I.meromorphic.component ν hν T B h δ hδ hsector hmargin hgroup l k hk'
    have hpownonneg : 0 ≤
        mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k) :=
      Nat.cast_nonneg _
    have hpow : ‖h‖ ^
        (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) ≤ 1 := by
      exact pow_le_one₀ (norm_nonneg h) hhnorm
    calc
      ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ =
        ‖h‖ ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          ‖mixedSmallResidueComponent T.cost 0 ν B l k h‖ := by simp [norm_mul, norm_pow]
      _ ≤ 1 * (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :=
        mul_le_mul hpow hcomponent (norm_nonneg _) (by positivity)
      _ = mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by ring
  have hsum := norm_sum_le
      (Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l))
      (fun k => h ^ (mixedSmallInverseShift S ν -
        ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
        mixedSmallResidueComponent T.cost 0 ν B l k h)
  have hcard : (mixedSlopeGroup T.cost 0 ν B).card ≤ mixedSmallClusterBound S ν := by
    have hsub : mixedSlopeGroup T.cost 0 ν B ⊆ mixedCollisionCluster T.cost 0 ν := by
      intro j hj
      exact (Finset.mem_filter.mp hj).1
    exact (Finset.card_le_card hsub).trans (I.components.orders.cluster_card ν hν T)
  have hrange : ((Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card : ℝ) ≤
      (mixedSmallClusterBound S ν : ℝ) := by
    have hNat : (Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card ≤
        (mixedSmallClusterBound S ν) := by simp; omega
    exact_mod_cast hNat
  have hconst : 0 ≤
      mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := hfactorNonneg
  unfold mixedSmallRegularized
  calc
    ‖∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ ≤
      ∑ k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        ‖h ^ (mixedSmallInverseShift S ν -
          ((mixedCollisionCluster T.cost 0 ν \ mixedSlopeGroup T.cost 0 ν B).card + k)) *
          mixedSmallResidueComponent T.cost 0 ν B l k h‖ := hsum
    _ ≤ ∑ _k ∈ Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l),
        mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hterm k hk
    _ = ((Finset.range ((mixedSlopeGroup T.cost 0 ν B).card - l)).card : ℝ) *
        (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) := by simp
    _ ≤ (mixedSmallClusterBound S ν : ℝ) *
        (mixedRetainedComponentPrefactor S ν δ *
          (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_right hrange hconst
    _ = (mixedSmallClusterBound S ν : ℝ) * mixedRetainedComponentPrefactor S ν δ *
        (mixedSmallResidueBase S ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) := by ring

private theorem smallValue_actualTerm_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ) (l : ℕ) (i : MixedSmallActualIndex S)
    (hi : i.1 ≤ fastCutoff κ.cutoff p)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : 0 ≤ ν) (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) :
    AnalyticAt ℂ (fun z => mixedSmallActualTerm S ν l i
      (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, hstage, hfloor⟩
  rcases hstage rfl with ⟨hinvSlot, hHnorm, hHsector, hbudget, hadmissible⟩
  rcases i with ⟨m, T⟩
  by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
  · let B := mixedSmallSlopeIndex S ν m
    by_cases hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty
    · have hQeq : (fastPoleRatio g E).value q.1 = (smallInverseRatio g E q.1)⁻¹ :=
        smallValue_ratioValue_eq_inverse g hnum hinvSlot hden
      have hQne : (fastPoleRatio g E).value q.1 ≠ 0 := by
        change _ / _ ≠ 0
        exact div_ne_zero hnum (mul_ne_zero hinvSlot hden)
      have hHne : smallInverseRatio g E q.1 ≠ 0 := by
        intro hzero
        apply hQne
        rw [hQeq, hzero]
        exact inv_zero
      rcases hadmissible with ⟨poleδ, hpoleδ, hpole⟩
      have hsep : (smallPoleLattices S ν).Separated
          (smallInverseRatio g E q.1)⁻¹ poleδ := by
        rw [← hQeq]
        exact hpole
      have hlow := smallValue_admissible_low_margin I hν T m hgroup
        (smallInverseRatio g E q.1) hHne poleδ hpoleδ hsep
      have hsector : MixedRetainedSector S B (smallInverseRatio g E q.1) := by
        refine ⟨hHne, le_of_lt hHnorm, le_of_lt hHsector, ?_⟩
        exact smallValue_slope_product_bound I ν (fastCutoff κ.cutoff p) m
          (smallInverseRatio g E q.1) (by simpa using hi) hbudget
      have hpoleRoom : smallInverseRatio g E q.1 ∈ mixedSmallPoleRoom T.cost 0 ν B := by
        intro j hj
        by_cases hhigh : 2 * ν + 1 < mixedMainCost T.cost 0 j
        · have hhighMargin := I.meromorphic.high_margin ν hν T B
            (smallInverseRatio g E q.1) hsector j hhigh
          have hpositive : 0 < ‖mixedRetainedDenominator T ν B
              (smallInverseRatio g E q.1) j‖ := by
            have hcost : 0 < mixedMainCost T.cost 0 j := by linarith [hν]
            have hquarter : 0 < mixedMainCost T.cost 0 j / 4 := by positivity
            exact lt_of_lt_of_le hquarter hhighMargin
          intro hz
          have hz' : mixedRetainedDenominator T ν B (smallInverseRatio g E q.1) j = 0 := by
            simpa [mixedRetainedDenominator] using hz
          rw [hz', norm_zero] at hpositive
          exact (lt_irrefl 0) hpositive
        · have hweak : mixedMainCost T.cost 0 j ≤ 2 * ν + 1 := le_of_not_gt hhigh
          have hlowMargin := hlow j hj hweak
          have hlowMargin' : poleδ * ‖smallInverseRatio g E q.1‖ /
              (mixedRateDenominator S : ℝ) ≤
              ‖mixedRetainedDenominator T ν B (smallInverseRatio g E q.1) j‖ := by
            simpa [B] using hlowMargin
          have hnormPos : 0 < ‖smallInverseRatio g E q.1‖ := norm_pos_iff.mpr hHne
          have hDpos : 0 < (mixedRateDenominator S : ℝ) := by
            exact_mod_cast I.costs.denominator_positive
          have hmarginPos : 0 < poleδ * ‖smallInverseRatio g E q.1‖ /
              (mixedRateDenominator S : ℝ) := by positivity
          have hpositive : 0 < ‖mixedRetainedDenominator T ν B
              (smallInverseRatio g E q.1) j‖ := lt_of_lt_of_le hmarginPos hlowMargin'
          intro hz
          have hz' : mixedRetainedDenominator T ν B (smallInverseRatio g E q.1) j = 0 := by
            simpa [mixedRetainedDenominator] using hz
          rw [hz', norm_zero] at hpositive
          exact (lt_irrefl 0) hpositive
      have hHAtY := smallValue_inverseRatio_analyticAt g Y hordinary hnum
      have hregY : AnalyticAt ℂ
          (fun y => mixedSmallRegularized S ν T B l (smallInverseRatio g E y)) q.1 :=
        (I.components.analytic ν T B l (smallInverseRatio g E q.1) hpoleRoom).comp hHAtY
      have hregAt : AnalyticAt ℂ
          (fun z => mixedSmallRegularized S ν T B l (smallInverseRatio g E z.1)) q :=
        hregY.comp analyticAt_fst
      have hweightAt : AnalyticAt ℂ (fun z => T.weight z.2) q :=
        (G.analytic T q.2 (I.normal.room_inside hcoeff)).comp analyticAt_snd
      have hDAt : AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 .shift trivial) q :=
        smallValue_baseSlotAt_analyticAt g .shift trivial
      have hprod := (hweightAt.mul hregAt).mul (hDAt.pow m)
      have hEq : (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => mixedSmallActualTerm S ν l (m, T)
          (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) =
          (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => (T.weight z.2 * mixedSmallRegularized S ν T B l
            (smallInverseRatio g E z.1)) * (fastSlotAt g z.1.1 .shift trivial) ^ m) := by
        funext z
        simp [mixedSmallActualTerm, hcharge, B]
      exact hEq ▸ hprod
    · have hgroupEmpty : mixedSlopeGroup T.cost 0 ν B = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hgroup
      have hzero : ∀ z, mixedSmallRegularized S ν T B l z = 0 := by
        intro z
        simp [mixedSmallRegularized, hgroupEmpty]
      simpa [mixedSmallActualTerm, hcharge, B, hzero] using
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (0 : ℂ)) q)
  · simpa [mixedSmallActualTerm, hcharge] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => (0 : ℂ)) q)

private theorem smallValue_retainedSum_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ) (l : ℕ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : 0 ≤ ν) (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) :
    AnalyticAt ℂ (fun z => smallRetainedSum S ν l (fastCutoff κ.cutoff p)
      (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
  let M := fastCutoff κ.cutoff p
  let H : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n → ℂ :=
    fun y => smallInverseRatio g E y
  let Dv : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S) → ℂ := fun z => fastSlotAt g z.1.1 .shift trivial
  obtain ⟨ρ, poleRadius, hρ, hpoleRadius, hsep, hball⟩ :=
    smallValue_false_local_room G g I κ Y ν p hq
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, hstage, hfloor⟩
  rcases hstage rfl with ⟨hinvSlot, hHnorm, hHsector, hbudget, _hadmissible⟩
  have hQeq : (fastPoleRatio g E).value q.1 = (smallInverseRatio g E q.1)⁻¹ :=
    smallValue_ratioValue_eq_inverse g hnum hinvSlot hden
  have hQne : (fastPoleRatio g E).value q.1 ≠ 0 := by
    change _ / _ ≠ 0
    exact div_ne_zero hnum (mul_ne_zero hinvSlot hden)
  have hHne : H q.1 ≠ 0 := by
    intro hzero
    apply hQne
    rw [hQeq, show smallInverseRatio g E q.1 = H q.1 from rfl, hzero]
    exact inv_zero
  have hDpos : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast I.costs.denominator_positive
  let marginδ : ℝ := (poleRadius * ‖H q.1‖ / 4) / (mixedRateDenominator S : ℝ)
  have hHnormPos : 0 < ‖H q.1‖ := norm_pos_iff.mpr hHne
  have hmarginδ : 0 < marginδ := by dsimp [marginδ]; positivity
  have hmarginAll : ∀ z, z ∈ Metric.ball q ρ → ∀ (T : OrderedMixedTree S) (m : ℕ),
      (mixedSlopeGroup T.cost 0 ν (mixedSmallSlopeIndex S ν m)).Nonempty →
      MixedRetainedLowMargin T ν (mixedSmallSlopeIndex S ν m) (H z.1) marginδ := by
    intro z hz T m hgroup
    rcases hball z hz with ⟨hzroom, hnormLower, hsepZ⟩
    rcases hzroom with ⟨hordinaryZ, hcoeffZ, hslotsZ, hnumZ, hdenZ, hstageZ, hfloorZ⟩
    rcases hstageZ rfl with ⟨hinvSlotZ, hHnormZ, hHsectorZ, hbudgetZ, hadmissibleZ⟩
    have hQeqZ : (fastPoleRatio g E).value z.1 = (smallInverseRatio g E z.1)⁻¹ :=
      smallValue_ratioValue_eq_inverse g hnumZ hinvSlotZ hdenZ
    have hQneZ : (fastPoleRatio g E).value z.1 ≠ 0 := by
      change _ / _ ≠ 0
      exact div_ne_zero hnumZ (mul_ne_zero hinvSlotZ hdenZ)
    have hHneZ : H z.1 ≠ 0 := by
      intro hzero
      apply hQneZ
      rw [hQeqZ, show smallInverseRatio g E z.1 = H z.1 from rfl, hzero]
      exact inv_zero
    have hsepInv : (smallPoleLattices S ν).Separated (H z.1)⁻¹ (poleRadius / 2) := by
      rw [show H z.1 = smallInverseRatio g E z.1 from rfl, ← hQeqZ]
      exact hsepZ
    have hlocal := smallValue_admissible_low_margin I hν T m hgroup (H z.1) hHneZ
      (poleRadius / 2) (half_pos hpoleRadius) hsepInv
    have hmarginCompare : marginδ ≤
        (poleRadius / 2 * ‖H z.1‖) / (mixedRateDenominator S : ℝ) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      calc
        poleRadius * ‖H q.1‖ / 4 = (poleRadius / 2) * (‖H q.1‖ / 2) := by ring
        _ ≤ (poleRadius / 2) * ‖H z.1‖ :=
          mul_le_mul_of_nonneg_left (le_of_lt hnormLower) (by positivity)
    intro j hj hweak
    exact hmarginCompare.trans (hlocal j hj hweak)
  have hweightRoom := mixedTree_weight_small_room_bound G
    (64 * mixedContourBase (mixedRoomData S)) I.normal.factor_large
    smallValue_tree_weight_scale smallValue_tree_eventCount_le_fastDegree
  let Cret : ℝ := max 1
    (mixedRetainedComponentPrefactor S ν marginδ / mixedSmallComponentPrefactor S ν)
  have hCret : 0 ≤ Cret := by dsimp [Cret]; positivity
  let term : MixedSmallActualIndex S →
      (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) → ℂ :=
    fun i z => if i.1 ≤ M then mixedSmallActualTerm S ν l i
      (H z.1, (Dv z, z.2)) else 0
  have htermAnalytic : ∀ i, AnalyticOnNhd ℂ (term i) (Metric.ball q ρ) := by
    intro i z hz
    by_cases hi : i.1 ≤ M
    · have hactual := smallValue_actualTerm_analyticAt G g I κ Y ν p l i
        (by simpa [M] using hi) hν (hball z hz |>.1)
      simpa [term, hi, H, Dv] using hactual
    · have hzero : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => (0 : ℂ)) z := analyticAt_const
      simpa [term, hi] using hzero
  have htermBound : ∀ i z, z ∈ Metric.ball q ρ →
      ‖term i z‖ ≤ Cret * mixedSmallActualMajorant G ν i := by
    intro i z hz
    by_cases hi : i.1 ≤ M
    · rcases i with ⟨m, T⟩
      have hm : m ≤ M := hi
      rcases hball z hz with ⟨hzroom, hnormLower, hsepZ⟩
      rcases hzroom with ⟨hordinaryZ, hcoeffZ, hslotsZ, hnumZ, hdenZ, hstageZ, hfloorZ⟩
      rcases hstageZ rfl with ⟨hinvSlotZ, hHnormZ, hHsectorZ, hbudgetZ, hadmissibleZ⟩
      by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
      · let B := mixedSmallSlopeIndex S ν m
        by_cases hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty
        · have hQeqZ : (fastPoleRatio g E).value z.1 = (smallInverseRatio g E z.1)⁻¹ :=
            smallValue_ratioValue_eq_inverse g hnumZ hinvSlotZ hdenZ
          have hQneZ : (fastPoleRatio g E).value z.1 ≠ 0 := by
            change _ / _ ≠ 0
            exact div_ne_zero hnumZ (mul_ne_zero hinvSlotZ hdenZ)
          have hHneZ : H z.1 ≠ 0 := by
            intro hzero
            apply hQneZ
            rw [hQeqZ, show smallInverseRatio g E z.1 = H z.1 from rfl, hzero]
            exact inv_zero
          have hsector : MixedRetainedSector S B (H z.1) := by
            refine ⟨hHneZ, le_of_lt hHnormZ, le_of_lt hHsectorZ, ?_⟩
            exact smallValue_slope_product_bound I ν M m (H z.1) hm hbudgetZ
          have hmargin := hmarginAll z hz T m hgroup
          have hregularized := smallValue_regularized_bound_of_low_margin I hν T B
            (H z.1) marginδ hmarginδ hsector hmargin hgroup l
          have hregularized' : ‖mixedSmallRegularized S ν T B l (H z.1)‖ ≤
              (mixedSmallClusterBound S ν : ℝ) *
                (mixedRetainedComponentPrefactor S ν marginδ *
                  (mixedSmallResidueBase S ^ (T.eventCount + 1) /
                    (T.eventCount.factorial : ℝ))) := by
            simpa [mul_assoc] using hregularized
          have hweightActual := hweightRoom T z.2 hcoeffZ
          have hweight : ‖T.weight z.2‖ ≤ G.majorant T /
              (64 * (1 + 4 / S.fastLower)) ^ T.eventCount := by
            let k : ℝ := 1 + 4 / S.fastLower
            have hk : 0 < k := by dsimp [k]; have := S.fastLower_positive; positivity
            have hscale : 64 ≤ 64 * mixedContourBase (mixedRoomData S) := by
              exact I.normal.factor_large
            have hden : 64 * k ≤
                (64 * mixedContourBase (mixedRoomData S)) * k :=
              mul_le_mul_of_nonneg_right hscale hk.le
            have hpow : (64 * k) ^ T.eventCount ≤
                ((64 * mixedContourBase (mixedRoomData S)) * k) ^ T.eventCount :=
              pow_le_pow_left₀ (by positivity) hden _
            have hbound := div_le_div_of_nonneg_left (G.majorant_nonnegative T)
              (pow_pos (mul_pos (by norm_num) hk) _) hpow
            change ‖T.weight z.2‖ ≤ G.majorant T /
              (64 * mixedContourBase (mixedRoomData S) *
                (1 + 4 / S.fastLower)) ^ T.eventCount at hweightActual
            dsimp [k] at hpow hbound ⊢
            exact hweightActual.trans hbound
          have hshiftSlot := hslotsZ (fastSlotEquiv g ⟨.shift, trivial⟩)
          have hslotRadius : 2 * κ.slot ≤ 1 / 8 := by nlinarith [κ.slot_le]
          have hslow : ‖Dv z‖ ≤ 1 / 2 := by
            dsimp [Dv]
            calc
              ‖fastSlotAt g z.1.1 .shift trivial‖ ≤ 1 / 8 :=
                le_of_lt (lt_of_lt_of_le hshiftSlot hslotRadius)
              _ ≤ 1 / 2 := by norm_num
          have hactual := smallValue_actual_term_norm_bound (ν := ν) (δ := marginδ) I
            (i := (m, T)) (x := z.2) (z := Dv z)
            (f := mixedSmallRegularized S ν T B l (H z.1))
            hweight hregularized' hslow
          have hactualBound : ‖mixedSmallActualTerm S ν l (m, T)
              (H z.1, (Dv z, z.2))‖ ≤ Cret * mixedSmallActualMajorant G ν (m, T) := by
            simpa [mixedSmallActualTerm, hcharge, B, H, Dv, Cret] using hactual
          simpa [term, hi] using hactualBound
        · have hgroupEmpty : mixedSlopeGroup T.cost 0 ν B = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hgroup
          have hzero : mixedSmallRegularized S ν T B l (H z.1) = 0 := by
            simp [mixedSmallRegularized, hgroupEmpty]
          have hactualZero : mixedSmallActualTerm S ν l (m, T)
              (H z.1, (Dv z, z.2)) = 0 := by
            simp [mixedSmallActualTerm, hcharge, B, hzero]
          rw [show term (m, T) z = mixedSmallActualTerm S ν l (m, T)
              (H z.1, (Dv z, z.2)) by simp [term, hi]]
          rw [hactualZero, norm_zero]
          exact mul_nonneg hCret (I.actual.majorant_nonnegative ν (m, T))
      · have hactualZero : mixedSmallActualTerm S ν l (m, T)
            (H z.1, (Dv z, z.2)) = 0 := by
          simp [mixedSmallActualTerm, hcharge]
        rw [show term (m, T) z = mixedSmallActualTerm S ν l (m, T)
            (H z.1, (Dv z, z.2)) by simp [term, hi]]
        rw [hactualZero, norm_zero]
        exact mul_nonneg hCret (I.actual.majorant_nonnegative ν (m, T))
    · simpa [term, hi] using
        (mul_nonneg hCret (I.actual.majorant_nonnegative ν i))
  have hmajorantSummable : Summable (fun i : MixedSmallActualIndex S =>
      Cret * mixedSmallActualMajorant G ν i) :=
    (I.actual.majorant_summable ν).mul_left Cret
  have hballOpen : IsOpen (Metric.ball q ρ) := Metric.isOpen_ball
  have hsumAnalytic := smallValue_analytic_tsum_of_summable_bound hballOpen
    hmajorantSummable htermAnalytic htermBound
  have hvalueEq : (fun z => smallRetainedSum S ν l M (H z.1, (Dv z, z.2))) =
      fun z => ∑' i, term i z := by
    funext z
    simp [smallRetainedSum, term]
  have hsumAt := hsumAnalytic q (Metric.mem_ball_self hρ)
  simpa [M, H, Dv] using hvalueEq ▸ hsumAt

private theorem smallValue_base_false_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hν : ν ∈ smallChargeSet S)
    (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) :
    AnalyticAt ℂ
      (fun q => smallBaseValueAt g E κ.cutoff κ.gevrey ν false p q.1 q.2) q := by
  have hνnonneg := smallValue_chargeSet_nonneg I hν
  have hretained (l : ℕ) : AnalyticAt ℂ
      (fun z => smallRetainedSum S ν l (fastCutoff κ.cutoff p)
        (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q :=
    smallValue_retainedSum_analyticAt G g I κ Y ν p l hνnonneg hq
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, hstage, hfloor⟩
  have hbaseSlot (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 s hs) q :=
    smallValue_baseSlotAt_analyticAt g s hs
  have hD : AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 .shift trivial) q :=
    hbaseSlot .shift trivial
  have hchargeSlot : AnalyticAt ℂ
      (fun z => fastSlotAt g z.1.1 .charge trivial) q := hbaseSlot .charge trivial
  have htheta (c : Fin 2) : AnalyticAt ℂ (fun z => smallTheta g c z.1.1) q := by
    unfold smallTheta
    apply Finset.analyticAt_fun_sum
    intro t ht
    exact analyticAt_const.mul (smallValue_analyticAt_baseCoord g t)
  have hnumCorr : 1 + smallTheta g 0 q.1.1 ≠ 0 := by
    have hcorr :
        1 + ∑ t, (fastPoleRatio g E).numerator t q.1.2 * q.1.1 t ≠ 0 := by
      intro hz
      apply hnum
      simp [hz]
    simpa [smallTheta, fastPoleRatio] using hcorr
  have hdenCorr : 1 + smallTheta g (otherMixedClock 0) q.1.1 ≠ 0 := by
    have hcorr :
        1 + ∑ t, (fastPoleRatio g E).denominator t q.1.2 * q.1.1 t ≠ 0 := hden
    simpa [smallTheta, fastPoleRatio] using hcorr
  have hlead_ne (c : Fin 2) : (g.leadingCoeff c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (by simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos c)
  have hfactor (c : Fin 2) : AnalyticAt ℂ
      (fun z => (g.leadingCoeff c : ℂ) * (1 + smallTheta g c z.1.1)) q := by
    exact analyticAt_const.mul (analyticAt_const.add (htheta c))
  have hleadInv (c : Fin 2) : AnalyticAt ℂ
      (fun z => fastSlotAt g z.1.1 (.leadInverse c) trivial) q :=
    hbaseSlot (.leadInverse c) trivial
  have hotherNe : (g.leadingCoeff (otherMixedClock 0) : ℂ) *
      (1 + smallTheta g (otherMixedClock 0) q.1.1) ≠ 0 :=
    mul_ne_zero (hlead_ne _) hdenCorr
  have hprefactor (l : ℕ) : AnalyticAt ℂ
      (fun z => smallClockPrefactor g ν l z.1.1) q := by
    have hthetaFactor : AnalyticAt ℂ
        (fun z => 1 + smallTheta g (otherMixedClock 0) z.1.1) q :=
      analyticAt_const.add (htheta (otherMixedClock 0))
    have hthetaInv := hthetaFactor.inv hdenCorr
    have hleadInvConst : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) q :=
      analyticAt_const
    have hother := hthetaInv.mul hleadInvConst |>.mul (hleadInv (otherMixedClock 0))
    have hleft := (hfactor 0).pow (l + mixedSmallInverseShift S ν)
    have hlead := (hleadInv 0).pow (smallLeadPower S ν - (l + mixedSmallInverseShift S ν))
    have hright := hother.pow (mixedSmallInverseShift S ν)
    let pref : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) → ℂ :=
      (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S => (g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z.1.1)) ^
          (l + mixedSmallInverseShift S ν) *
        (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => fastSlotAt g z.1.1 (.leadInverse 0) trivial) ^
          (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
        (((fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 + smallTheta g (otherMixedClock 0) z.1.1)⁻¹) *
            (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
              MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) *
          (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => fastSlotAt g z.1.1
              (.leadInverse (otherMixedClock 0)) trivial)) ^ mixedSmallInverseShift S ν)
    have hprod : AnalyticAt ℂ pref q := by
      dsimp [pref]
      exact (hleft.mul hlead).mul hright
    have heq : (fun z => smallClockPrefactor g ν l z.1.1) = pref := by
      funext z
      simp [pref, smallClockPrefactor, mul_inv, mul_assoc]
    exact heq ▸ hprod
  have hcharge : AnalyticAt ℂ (fun z => smallChargeFactor g ν z.1.1) q := by
    by_cases hzero : ν = 0
    · simpa [smallChargeFactor, hzero] using
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 : ℂ)) q)
    · simpa [smallChargeFactor, hzero] using hchargeSlot
  have hstate : AnalyticAt ℂ (fun z => z.2.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  have hfree : AnalyticAt ℂ
      (fun z => smallFreeTerm S ν (fastSlotAt g z.1.1 .shift trivial) z.2) q := by
    unfold smallFreeTerm
    by_cases hzero : ν = 0
    · simp only [if_pos hzero]
      by_cases hd : S.damped = true
      · simp only [if_pos hd]
        exact (hD.pow (mixedRateDenominator S)).mul hstate
      · simp only [if_neg hd, one_mul]
        exact hstate
    · simp only [if_neg hzero]
      exact analyticAt_const
  have hsum : AnalyticAt ℂ (fun z =>
      ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1.1 *
          smallRetainedSum S ν l (fastCutoff κ.cutoff p)
            (smallInverseRatio g E z.1, (fastSlotAt g z.1.1 .shift trivial, z.2))) q := by
    apply Finset.analyticAt_fun_sum
    intro l hl
    exact (hprefactor l).mul (hretained l)
  have hformula := hfree.add (hcharge.mul hsum)
  have heq : (fun z :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
      smallBaseValueAt g E κ.cutoff κ.gevrey ν false p z.1 z.2) =
      (fun z :
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
        smallFreeTerm S ν (fastSlotAt g z.1.1 .shift trivial) z.2 +
        smallChargeFactor g ν z.1.1 *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z.1.1 *
              smallRetainedSum S ν l (fastCutoff κ.cutoff p)
                (smallInverseRatio g E z.1,
                  (fastSlotAt g z.1.1 .shift trivial, z.2))) := by
    funext z
    simp [smallBaseValueAt, hν]
  exact heq ▸ hformula

private theorem smallJointWideRoom_true_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (Y : MixedChartData A E)
    (ε r ν : ℝ) (p : ℤ) :
    IsOpen (smallJointWideRoom G g Y ε r ν true p) := by
  apply Metric.isOpen_iff.mpr
  intro q hq
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, -, hfloor⟩
  have hOrdAt : AnalyticAt ℂ (fun z => z.1.2) q := smallValue_analyticAt_baseOrdinary g
  have hCoeffAt : AnalyticAt ℂ (fun z => z.2) q := analyticAt_snd
  have hSlotVecAt : AnalyticAt ℂ (fun z => z.1.1) q := by
    let p₁ : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
      ContinuousLinearMap.fst ℂ _ _
    let p₂ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) := ContinuousLinearMap.fst ℂ _ _
    change AnalyticAt ℂ (fun z => z.1.1) q
    exact (p₂.comp p₁).analyticAt q
  have hNumAt := smallValue_numeratorCorrection_analyticAt (E := E) g q
  have hDenAt := smallValue_denominatorCorrection_analyticAt (E := E) g q
  have hunitY := (smallValue_ratioUnit_analyticOnNhd g Y) q.1.2 hordinary
  have hunitAtY : AnalyticAt ℂ (fun y => g.ratioUnit E y.2) q.1 :=
    hunitY.comp analyticAt_snd
  have hunitAt : AnalyticAt ℂ (fun z => g.ratioUnit E z.1.2) q :=
    hunitAtY.comp analyticAt_fst
  have hnumAt : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t)) q :=
    hunitAt.mul hNumAt
  have hOrdEvent : ∀ᶠ z in nhds q, z.1.2 ∈ Y.ordinaryDomain :=
    hOrdAt.continuousAt.preimage_mem_nhds
      ((isOpen_mixedChartData_ordinaryDomain Y).mem_nhds hordinary)
  have hCoeffEvent : ∀ᶠ z in nhds q,
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    hCoeffAt.continuousAt.preimage_mem_nhds
      (I.normal.room_open.mem_nhds hcoeff)
  have hSlotEvent : ∀ᶠ z in nhds q, ∀ t, ‖z.1.1 t‖ < 2 * r :=
    hSlotVecAt.continuousAt.preimage_mem_nhds (smallValue_slotPolydisc_isOpen.mem_nhds hslots)
  have hNumEvent : ∀ᶠ z in nhds q,
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 :=
    hnumAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hnum)
  have hDenEvent : ∀ᶠ z in nhds q,
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 :=
    hDenAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hden)
  have hunitNormAt : ContinuousAt (fun z => ‖g.ratioUnit E z.1.2‖) q :=
    hunitAt.continuousAt.norm
  have hFloorEvent : ∀ᶠ z in nhds q, 2048 * ε < ‖g.ratioUnit E z.1.2‖ :=
    hunitNormAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfloor)
  let Good : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S) → Prop := fun z =>
    z.1.2 ∈ Y.ordinaryDomain ∧
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
      (∀ t, ‖z.1.1 t‖ < 2 * r) ∧
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit E z.1.2‖
  have hGoodEvent : ∀ᶠ z in nhds q, Good z := by
    filter_upwards [hOrdEvent, hCoeffEvent, hSlotEvent, hNumEvent, hDenEvent, hFloorEvent]
      with z hO hC hS hN hD hF
    exact ⟨hO, hC, hS, hN, hD, hF⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hGoodEvent
  refine ⟨ρ, hρ, ?_⟩
  intro z hz
  rcases hball hz with ⟨hO, hC, hS, hN, hD, hF⟩
  change z.1.2 ∈ Y.ordinaryDomain ∧
    z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
    (∀ t, ‖z.1.1 t‖ < 2 * r) ∧
    g.ratioUnit E z.1.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 ∧
    (true = false → _) ∧ 2048 * ε < ‖g.ratioUnit E z.1.2‖
  refine ⟨hO, hC, hS, hN, hD, ?_, hF⟩
  intro hfalse
  cases hfalse

private theorem smallJointWideRoom_false_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (p : ℤ) :
    IsOpen (smallJointWideRoom G g Y κ.cutoff κ.slot ν false p) := by
  apply Metric.isOpen_iff.mpr
  intro q hq
  obtain ⟨ρ, poleδ, hρ, hpoleδ, hsep, hball⟩ :=
    smallValue_false_local_room G g I κ Y ν p hq
  exact ⟨ρ, hρ, fun q' hq' => (hball q' hq').1⟩

private theorem smallJointWideRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (s : Bool) (p : ℤ) :
    IsOpen (smallJointWideRoom G g Y κ.cutoff κ.slot ν s p) := by
  cases s
  · exact smallJointWideRoom_false_isOpen G g I κ Y ν p
  · exact smallJointWideRoom_true_isOpen G g I Y κ.cutoff κ.slot ν p

theorem smallBaseValueAt_analyticOnNhd_joint {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (s : Bool) (p : ℤ) :
    AnalyticOnNhd ℂ (fun q => smallBaseValueAt g E κ.cutoff κ.gevrey ν s p q.1 q.2)
      (smallJointWideRoom G g Y κ.cutoff κ.slot ν s p) := by
  intro q hq
  by_cases hcharge : ν ∈ smallChargeSet S
  · cases s with
    | false => exact smallValue_base_false_analyticAt G g I κ Y ν p hcharge hq
    | true => exact smallValue_base_true_analyticAt G g I κ Y ν p hcharge hq
  · simpa [smallBaseValueAt, hcharge] using
      (analyticAt_const : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => (0 : ℂ)) q)

private theorem smallValue_smallSlotShift_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν 0 z = z := by
  funext t
  cases h : ((fastSlotEquiv g).symm t).1 <;>
    simp [smallSlotShift, h, fastClockShift, fastSlotShift_zero]

theorem smallValue_shiftPoint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0)
    (Y : MixedChartData A E) (ν : ℝ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S)}
    (hordinary : q.1.2 ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z =>
      ((smallSlotShift g ν z.2.1 z.1.1, z.1.2),
        fastCoefficientPoint Y z.1.2 + z.2.2)) q := by
  have hfst : AnalyticAt ℂ (fun z => z.1) q := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun z => z.2) q := analyticAt_snd
  have hslotX : AnalyticAt ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => y.1) q.1 :=
    analyticAt_fst
  have hclockV : AnalyticAt ℂ
      (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => v.1) q.2 := analyticAt_fst
  have hslotAt : AnalyticAt ℂ (fun z => z.1.1) q := hslotX.comp hfst
  have hclockAt : AnalyticAt ℂ (fun z => z.2.1) q := hclockV.comp hsnd
  have hshiftAt : AnalyticAt ℂ (fun z => smallSlotShift g ν z.2.1 z.1.1) q :=
    AnalyticAt.comp₂ (smallValue_smallSlotShift_analyticAt g ν (q.1.1, q.2.1))
      hslotAt hclockAt
  have hOrdAtY : AnalyticAt ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => y.2) q.1 :=
    analyticAt_snd
  have hOrdAt : AnalyticAt ℂ (fun z => z.1.2) q := hOrdAtY.comp hfst
  have hcoeffPointAtY : AnalyticAt ℂ
      (fun y => fastCoefficientPoint Y y.2) q.1 :=
    (smallValue_coefficientPoint_analyticAt Y hordinary).comp hOrdAtY
  have hcoeffPointAt : AnalyticAt ℂ (fun z => fastCoefficientPoint Y z.1.2) q :=
    hcoeffPointAtY.comp hfst
  have hcoeffShiftAt : AnalyticAt ℂ (fun z => z.2.2) q :=
    (analyticAt_snd : AnalyticAt ℂ
      (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => v.2) q.2).comp hsnd
  exact (hshiftAt.prod hOrdAt).prod (hcoeffPointAt.add hcoeffShiftAt)

/-- The word jets of the small-damping presentation values are holomorphic on the wide rooms.
Source: `08-mixed.tex:529–565,664–675,691–705,1130–1135`. -/
theorem smallValue_analytic_wide {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (s : Bool) (p : ℤ) :
    AnalyticOnNhd ℂ (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν s p)
      (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν s p) := by
  let Y := fastChartData A
  let V := (ℂ × ℂ) × MixedCoefficientPoint S
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Ψ : X × V → X × MixedCoefficientPoint S := fun q =>
    ((smallSlotShift g ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint Y q.1.2 + q.2.2)
  let O : Set (X × V) := {q | q.1.2 ∈ Y.ordinaryDomain}
  let U : Set (X × V) := {q | q.1.2 ∈ Y.ordinaryDomain ∧
    Ψ q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν s p}
  have hOopen : IsOpen O := by
    dsimp [O]
    exact (isOpen_mixedChartData_ordinaryDomain Y).preimage
      (continuous_snd.comp continuous_fst)
  have hPsiAt : ∀ q, q.1.2 ∈ Y.ordinaryDomain → AnalyticAt ℂ Ψ q := by
    intro q hq
    have h := smallValue_shiftPoint_analyticAt g Y ν hq
    simpa [Ψ] using h
  have hPsiCont : ContinuousOn Ψ O := by
    intro q hq
    exact (hPsiAt q hq).continuousAt.continuousWithinAt
  have hJointOpen := smallJointWideRoom_isOpen G g I κ Y ν s p
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hPsiCont.isOpen_inter_preimage hOopen hJointOpen
  have hbase := smallBaseValueAt_analyticOnNhd_joint G g I κ Y ν s p
  have hF : AnalyticOnNhd ℂ
      (fun q => smallValueShift g Y κ.cutoff κ.gevrey ν s p q.1 q.2) U := by
    intro q hq
    rcases hq with ⟨hOrd, hroom⟩
    have hbaseAt := hbase (Ψ q) hroom
    have hcomp : AnalyticAt ℂ
        (fun z => smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν s p
          (Ψ z).1 (Ψ z).2) q := by
      exact AnalyticAt.comp
        (g := fun w : X × MixedCoefficientPoint S =>
          smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν s p w.1 w.2)
        (f := Ψ) hbaseAt (hPsiAt q hOrd)
    simpa [smallValueShift, Ψ] using hcomp
  have hjet := analyticOnNhd_mixedOutputJet_param (C := C) word hUopen hF
  intro y hy
  have hordinary : y.2 ∈ Y.ordinaryDomain := by
    simpa [Y] using hy.1
  have hjoint : (y, fastCoefficientPoint Y y.2) ∈
      smallJointWideRoom G g Y κ.cutoff κ.slot ν s p := by
    simp only [smallPresWideRoom, Set.mem_setOf_eq] at hy
    simp only [smallJointWideRoom, Set.mem_setOf_eq]
    exact hy
  have hzeroShift := smallValue_smallSlotShift_zero g ν y.1
  have hPsiZero : Ψ (y, (0 : V)) = (y, fastCoefficientPoint Y y.2) := by
    dsimp [Ψ]
    simp [hzeroShift]
  have hUmem : (y, (0 : V)) ∈ U := by
    change y.2 ∈ Y.ordinaryDomain ∧
      Ψ (y, (0 : V)) ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν s p
    exact ⟨hordinary, by rw [hPsiZero]; exact hjoint⟩
  have hjetAt : AnalyticAt ℂ
      (fun q : X × V =>
        mixedOutputJet C (fun v => smallValueShift g Y κ.cutoff κ.gevrey ν s p q.1 v)
          word q.2) (y, (0 : V)) := hjet (y, (0 : V)) hUmem
  have hzeroMap : AnalyticAt ℂ (fun z : X => (z, (0 : V))) y :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      (fun z : X => mixedOutputJet C
        (fun v => smallValueShift g Y κ.cutoff κ.gevrey ν s p z v) word 0) y := by
    exact AnalyticAt.comp
      (g := fun q : X × V => mixedOutputJet C
        (fun v => smallValueShift g Y κ.cutoff κ.gevrey ν s p q.1 v) word q.2)
      (f := fun z : X => (z, (0 : V))) hjetAt hzeroMap
  have hEqJet : (fun z : X => mixedOutputJet C
      (fun v => smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p z v) word 0) =
      (fun z : X => mixedOutputJet C
        (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p z) word 0) := by
    funext z
    congr 1
  rw [hEqJet] at hcomp
  change AnalyticAt ℂ
    (fun z => mixedOutputJet C
      (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν s p z) word 0) y
  exact hcomp

end Hilbert16.MixedLayers
