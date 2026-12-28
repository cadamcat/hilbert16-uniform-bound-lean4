import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
/-!
# Taylor coefficients of a charge value after the leading node
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma mixed_flagFirstIndex_le_of_ne_zero {ν : Space m} (i : Fin m) (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex]
    exact dif_pos hex
  rw [hfind]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩

private def mixedTaylorSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem mixedTaylorSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    mixedTaylorSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [mixedTaylorSliceDirs]

private theorem mixedTaylorSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (mixedTaylorSliceDirs (n := n) (i :: w)) = mixedTaylorSliceDirs w := by
  funext r
  change mixedTaylorSliceDirs (n := n) (i :: w) r.succ = mixedTaylorSliceDirs (n := n) w r
  simp [mixedTaylorSliceDirs]

private theorem mixedTaylor_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    Elimination.complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (mixedTaylorSliceDirs word) := by
  induction word generalizing X with
  | nil =>
      simp [Elimination.complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
        (hv (X, c) hX).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : Elimination.complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
          fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (mixedTaylorSliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hX] with Z hZ
        exact ih hZ
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length v y (mixedTaylorSliceDirs rest)
      have hg : DifferentiableAt ℂ g (X, c) :=
        hdiff.continuousMultilinear_apply_const (mixedTaylorSliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
        have heq : (fun Z : ComplexSpace p => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
              ((0 : ComplexSpace p), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
          ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
        have heq : (fun Z : ComplexSpace p => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
              ((0 : ComplexSpace p), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
          fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := X) hg hincl
        rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left' (m := mixedTaylorSliceDirs (n := n) (i :: rest))
      rw [mixedTaylorSliceDirs_cons_zero, mixedTaylorSliceDirs_cons_tail] at hsucc
      dsimp only [g] at hchain
      rw [hchain]
      exact hsucc.symm

private theorem mixedSmallTaylorCoeff_eq_profileJet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      Elimination.complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := mixedTaylor_profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β)
    (hyeta.symm ▸ hy)
  unfold mixedTaylorSliceDirs at h
  rw [← h]

private theorem mixedSmallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y₀ : (Fin p → ℂ) × ComplexSpace n} {ρ M : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ y : (Fin p → ℂ) × ComplexSpace n, y.2 = y₀.2 →
      (∀ t, ‖y.1 t - y₀.1 t‖ ≤ ρ) → y ∈ room ∧ ‖v y‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v y₀ β‖ ≤ M * ρ⁻¹ ^ (∑ t, β t) := by
  have hy₀ : y₀ ∈ room ∧ ‖v y₀‖ ≤ M := by
    apply hpoly y₀ rfl
    intro t
    simpa using hρ.le
  let g : ComplexSpace p → ℂ := fun X => v (X, y₀.2)
  let U : Set (ComplexSpace p) := {X | (X, y₀.2) ∈ room}
  have hUopen : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hg : AnalyticOnNhd ℂ g U := by
    intro X hX
    exact (hv (X, y₀.2) hX).comp₂ analyticAt_id analyticAt_const
  have hUp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y₀.1 i‖ ≤ ρ) → Y ∈ U := by
    intro Y hY
    exact (hpoly (Y, y₀.2) rfl hY).1
  have hMp : ∀ Y : ComplexSpace p, (∀ i, ‖Y i - y₀.1 i‖ ≤ ρ) → ‖g Y‖ ≤ M := by
    intro Y hY
    exact (hpoly (Y, y₀.2) rfl hY).2
  have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (c := y₀.1) (r := fun _ : Fin p => ρ) hg (fun _ => hρ) hUp hMp β
  have hpow : (∏ i, ρ ^ β i)⁻¹ = ρ⁻¹ ^ ∑ i, β i := by
    rw [Finset.prod_pow_eq_pow_sum, inv_pow]
  rw [mixedSmallTaylorCoeff_eq_profileJet hroom hv hy₀.1 β]
  simpa [g, hpow, multiIndexList] using hjet

/- Proof sketch. For `t.val ≤ P` either the slot is early (`pointAt` sets it to `0`) or, at charge zero, its factor is
`0` (`mixedFactor`, first branch), so `argument = flagShiftFrom … * 0 = 0`. At positive charge every such slot is early
at `j > lead`: its exponent `ν • c - p • F_i` (`mixedExponent`, `c := (mixedPrimary A).coefficient`,
`i := mixedLeadNode A`) vanishes below `i` (`(mixedPrimary A).positive_leading.choose_spec.2`, `F.triangular`) and
equals `ν A_L > 0` at `i` (`F.triangular i i`), so `flagFirstIndex = i < j`. -/
/-- After the leading node the clock-weighted slots of the evaluation point of a charge presentation vanish. -/
theorem mixedPointAt_clockSlot (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : ℕ) (hl : (mixedLeadNode A).val < j) (x : ComplexSpace (n + k)) (t : Fin (X.rooms.size ν + m + 2))
    (ht : t.val ≤ X.rooms.size ν) : ((X.rooms.presentation ν hν).pointAt j x).1 t = 0 := by
  by_cases hν0 : ν = 0
  · by_cases hearly : (X.rooms.presentation ν hν).Early j t
    · simp [FlagPresentation.pointAt, hearly]
    · have hfac : (X.rooms.presentation ν hν).factor t (complexOrdinaryPart x) = 0 := by
        change mixedFactor X.data ν (X.rooms.size ν) t (complexOrdinaryPart x) = 0
        unfold mixedFactor
        rw [if_pos ht, if_pos hν0]
      simp [FlagPresentation.pointAt, FlagPresentation.argument, hearly, hfac]
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    have hcoord :
        mixedExponent A ν (X.rooms.size ν) t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
      simp [mixedExponent, ht, hν0, mixedLeadCoeff, F.triangular]
    have hne : mixedExponent A ν (X.rooms.size ν) t (mixedLeadNode A) ≠ 0 := by
      rw [hcoord]
      exact ne_of_gt (mul_pos hνpos (mixedLeadCoeff_pos A))
    have hearly : (X.rooms.presentation ν hν).Early j t := by
      change flagFirstIndex (mixedExponent A ν (X.rooms.size ν) t) < j
      exact (mixed_flagFirstIndex_le_of_ne_zero (mixedLeadNode A) hne).trans_lt hl
    simp [FlagPresentation.pointAt, hearly]

/- Proof sketch. As `layerValue_smallTaylorCoeff_bound` (OneRateLayers/Pending/LayerTaylorBound.lean), with
`Pr := X.rooms.presentation ν hν`, `P := X.rooms.size ν`, `ρ := X.rooms.radius ν > 0` (`X.rooms.radius_pos`),
`Hb := X.rooms.detuningBound > 0`. `K₀` from `X.exists_clock_bound` bounds `‖o_L(y.2)‖`
(`o_L := (X.data.clock 0).value`). Let `r := min (1 / 2) (min (ρ / 4) (1 / (16 * (1 + ∑ l, |mixedRatioCoeff A l| + |K₀|))))`
(the clock term `o_L · h₀` has no division by `A_L`). On the polydisc `{y + (v, 0) : ‖v‖ ≤ r}` the second component is
fixed and `Θ` (`mixedTheta`, linear in the slots) changes by at most `1/16`, so `‖Θ‖ ≤ 7/16 < 1/2`; the `h₀` slot is
`≤ 3/2 ρ + ρ/4 < 2ρ`; `‖H‖ ≤ 3/2 Hb < 2 Hb`; the clock-weighted slots are `≤ r ≤ 1`; the coefficient point is unchanged.
So the polydisc lies in the wide room of the base data, `‖Pr.value‖ ≤ M₁` there (`X.baseRooms.wide_bounded ν hν`;
`Pr.value = mixedRecipeChargeValue X.data … = mixedRecipeChargeValue X.baseData …` definitionally) and the value is analytic
on a neighbourhood (`X.baseRooms.wide_analytic ν hν`, `X.baseRooms.wide_open ν`). Cauchy estimates for `iteratedFDeriv ℂ` along the coordinate
directions (as `complexIndependentJet_bound_of_ball`, `Hilbert16/ExactZeroCharts/ComplexJetCauchy.lean`;
`smallTaylorCoeff` is the iterated derivative along the coordinate directions over `β!`) give
`‖smallTaylorCoeff Pr.value y β‖ ≤ max 0 M₁ * ((|β| + 1) / r)^{|β|}`. -/
/-- The small Taylor coefficients of a charge value are bounded at points whose clock-weighted slots vanish, whose
ordinary part lies in the inner chart ball with coefficient point in the doubled box, and where `|Θ| ≤ 3/8`,
`|h₀| ≤ 3/2 ρ` and the detuning is at most `3/2` its bound. -/
theorem mixedValue_smallTaylorCoeff_bound (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν)
    (β : Fin (X.rooms.size ν + m + 2) → ℕ) :
    ∃ M : ℝ, ∀ y : (Fin (X.rooms.size ν + m + 2) → ℂ) × ComplexSpace n,
      y.2 ∈ X.baseData.ordinaryDomain → y.2 ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) →
      (mixedComplexLayout C (fun i => (X.data.bounded i).value y.2)).2 ∈
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) →
      (∀ t : Fin (X.rooms.size ν + m + 2), t.val ≤ X.rooms.size ν → y.1 t = 0) →
      ‖mixedTheta X.data (X.rooms.size ν) y‖ ≤ 3 / 8 →
      ‖y.1 ⟨X.rooms.size ν + 1, by omega⟩‖ ≤ 3 / 2 * X.rooms.radius ν →
      ‖mixedDetuning X.data c₀ y.2‖ ≤ 3 / 2 * X.rooms.detuningBound →
      ‖smallTaylorCoeff (X.rooms.presentation ν hν).value y β‖ ≤ M := by
  let P : ℕ := X.rooms.size ν
  let ρ : ℝ := X.rooms.radius ν
  let Hb : ℝ := X.rooms.detuningBound
  let Pr := X.baseRooms.widePresentation ν hν
  obtain ⟨K₀, hK₀⟩ := X.exists_clock_bound
  obtain ⟨M₀, hM₀⟩ := X.baseRooms.wide_bounded ν hν
  let θsum : ℝ := ∑ l : Fin m, |mixedRatioCoeff A l| + |K₀|
  let r : ℝ := min (1 / 2) (min (ρ / 4) (1 / (16 * (1 + θsum))))
  have hρ : 0 < ρ := X.rooms.radius_pos ν
  have hHb : 0 < Hb := X.rooms.detuningBound_pos
  have hθsum : 0 ≤ θsum := by
    dsimp only [θsum]
    positivity
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by norm_num) (lt_min (by linarith) (div_pos one_pos (by linarith)))
  have hrhalf : r ≤ 1 / 2 := by
    dsimp only [r]
    exact min_le_left _ _
  have hrradius : r ≤ ρ / 4 := by
    dsimp only [r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrrecip : r ≤ 1 / (16 * (1 + θsum)) := by
    dsimp only [r]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hrθ : r * θsum ≤ 1 / 16 := by
    have hbase : 0 < 1 + θsum := by linarith
    have hbase' : 1 + θsum ≠ 0 := hbase.ne'
    calc
      r * θsum ≤ r * (1 + θsum) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ ≤ (1 / (16 * (1 + θsum))) * (1 + θsum) := mul_le_mul_of_nonneg_right hrrecip hbase.le
      _ = 1 / 16 := by field_simp
  refine ⟨max M₀ 0 * r⁻¹ ^ ∑ t, β t, ?_⟩
  intro y hyOrd hyBall hyBox hyZero hyTheta hyH₀ hyDet
  let h₀ : Fin (P + m + 2) := ⟨P + 1, by omega⟩
  let ratioSlot : Fin m → Fin (P + m + 2) := fun l => ⟨P + 2 + l.val, by omega⟩
  have hyBoxBase :
      (mixedComplexLayout C (fun i => (X.baseData.bounded i).value y.2)).2 ∈
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := hyBox
  have hyThetaBase : ‖mixedTheta X.baseData P y‖ ≤ 3 / 8 := hyTheta
  have hyDetBase : ‖mixedDetuning X.baseData c₀ y.2‖ ≤ 3 / 2 * Hb := hyDet
  have hclock : ‖(X.baseData.clock 0).value y.2‖ ≤ |K₀| :=
    (hK₀ y.2 hyBall 0).trans (le_abs_self K₀)
  have hpoly : ∀ z : (Fin (P + m + 2) → ℂ) × ComplexSpace n,
      z.2 = y.2 → (∀ t, ‖z.1 t - y.1 t‖ ≤ r) →
      z ∈ mixedWideRoom G X.baseData c₀ P ρ Hb ∧ ‖Pr.value z‖ ≤ max M₀ 0 := by
    intro z hz hclose
    have hzBox :
        (mixedComplexLayout C (fun i => (X.baseData.bounded i).value z.2)).2 ∈
          mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
            (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) := by
      rw [hz]
      exact hyBoxBase
    -- The clock term now contributes `o_L · (z₀ - y₀)` with no division by `A_L`.
    have hthetaDiff : mixedTheta X.baseData P z - mixedTheta X.baseData P y =
        (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (z.1 (ratioSlot l) - y.1 (ratioSlot l))) +
          (X.baseData.clock 0).value y.2 * (z.1 h₀ - y.1 h₀) := by
      unfold mixedTheta
      rw [hz]
      simp only [ratioSlot, h₀, mul_sub, Finset.sum_sub_distrib]
      ring
    have hthetaMove : ‖mixedTheta X.baseData P z - mixedTheta X.baseData P y‖ ≤ r * θsum := by
      rw [hthetaDiff]
      have hratio : ∀ l : Fin m,
          ‖(mixedRatioCoeff A l : ℂ) * (z.1 (ratioSlot l) - y.1 (ratioSlot l))‖ ≤
            |mixedRatioCoeff A l| * r := by
        intro l
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hclose (ratioSlot l)) (abs_nonneg _)
      have hclockTerm :
          ‖(X.baseData.clock 0).value y.2 * (z.1 h₀ - y.1 h₀)‖ ≤ |K₀| * r := by
        rw [norm_mul]
        exact mul_le_mul hclock (hclose h₀) (norm_nonneg _) (abs_nonneg _)
      calc
        _ ≤ ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (z.1 (ratioSlot l) - y.1 (ratioSlot l))‖ +
              ‖(X.baseData.clock 0).value y.2 * (z.1 h₀ - y.1 h₀)‖ := norm_add_le _ _
        _ ≤ (∑ l : Fin m, ‖(mixedRatioCoeff A l : ℂ) * (z.1 (ratioSlot l) - y.1 (ratioSlot l))‖) +
              ‖(X.baseData.clock 0).value y.2 * (z.1 h₀ - y.1 h₀)‖ :=
            add_le_add (norm_sum_le _ _) le_rfl
        _ ≤ (∑ l : Fin m, |mixedRatioCoeff A l| * r) + |K₀| * r :=
            add_le_add (Finset.sum_le_sum fun l _ => hratio l) hclockTerm
        _ = r * θsum := by
            dsimp only [θsum]
            rw [← Finset.sum_mul]
            ring
    have hthetaWide : ‖mixedTheta X.baseData P z‖ < 1 / 2 := by
      have heq : mixedTheta X.baseData P z =
          mixedTheta X.baseData P y + (mixedTheta X.baseData P z - mixedTheta X.baseData P y) := by
        ring
      rw [heq]
      calc
        _ ≤ ‖mixedTheta X.baseData P y‖ +
              ‖mixedTheta X.baseData P z - mixedTheta X.baseData P y‖ := norm_add_le _ _
        _ ≤ 3 / 8 + 1 / 16 := add_le_add hyThetaBase (hthetaMove.trans hrθ)
        _ < 1 / 2 := by norm_num
    have hh₀Wide : ‖z.1 h₀‖ < 2 * ρ := by
      have hyH₀' : ‖y.1 h₀‖ ≤ 3 / 2 * ρ := hyH₀
      calc
        ‖z.1 h₀‖ = ‖(z.1 h₀ - y.1 h₀) + y.1 h₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z.1 h₀ - y.1 h₀‖ + ‖y.1 h₀‖ := norm_add_le _ _
        _ ≤ r + 3 / 2 * ρ := add_le_add (hclose h₀) hyH₀'
        _ ≤ ρ / 4 + 3 / 2 * ρ := add_le_add hrradius le_rfl
        _ < 2 * ρ := by linarith
    have hdetWide : ‖mixedDetuning X.baseData c₀ z.2‖ < 2 * Hb := by
      rw [hz]
      linarith [hyDetBase]
    have hzOrd : z.2 ∈ X.baseData.ordinaryDomain := by
      rw [hz]
      exact hyOrd
    have hwide : z ∈ mixedWideRoom G X.baseData c₀ P ρ Hb :=
      ⟨hzOrd, hzBox, hthetaWide, hh₀Wide, hdetWide⟩
    have hslots : ∀ t : Fin (X.baseRooms.size ν + m + 2),
        t.val ≤ X.baseRooms.size ν → ‖z.1 t‖ ≤ 1 := by
      intro t ht
      have hyzero : y.1 t = 0 := hyZero t ht
      calc
        ‖z.1 t‖ = ‖z.1 t - y.1 t‖ := by rw [hyzero, sub_zero]
        _ ≤ r := hclose t
        _ ≤ 1 := hrhalf.trans (by norm_num)
    exact ⟨hwide, (hM₀ z hwide hslots).trans (le_max_left _ _)⟩
  have hcoeff : ‖smallTaylorCoeff Pr.value y β‖ ≤ max M₀ 0 * r⁻¹ ^ ∑ t, β t :=
    mixedSmallTaylorCoeff_norm_le (X.baseRooms.wide_open ν)
      (X.baseRooms.wide_analytic ν hν) hr hpoly β
  have hPrValue : (X.rooms.presentation ν hν).value = Pr.value := rfl
  rw [hPrValue]
  exact hcoeff

end Hilbert16.MixedLayers
