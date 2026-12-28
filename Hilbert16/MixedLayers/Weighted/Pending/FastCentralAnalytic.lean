import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksOpen
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Inner clocks sit in the outer clocks. On the straight region the real-part thresholds only drop
from `T` to `T / 2` and the cone `‖L‖ < 3 Re L` is inside `‖L‖ < 19 Re L`. On the polygon region the
offset `K` drops to `K / 2` and the slack `δ` grows from `1` to `17`, so each strict inequality
weakens; when `log ‖L‖ + 1` is negative the outer monotone inequality is immediate from `Re W > 0`. -/
private theorem mixedFastClocks_inner_subset {T K : ℝ} (hK : 1 ≤ K) (hT : 0 < T) :
    mixedFastClocks T K 1 ⊆ mixedFastClocks (T / 2) (K / 2) 17 := by
  intro p hp
  rcases hp with hst | hpoly
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · linarith [hst.1]
    · have hlt : ‖p.1‖ < (2 + (1 : ℝ)) * p.1.re := hst.2.1
      have hle : (2 + (1 : ℝ)) * p.1.re ≤ (2 + (17 : ℝ)) * p.1.re := by
        have hre : 0 ≤ p.1.re := by linarith [hst.1, hT]
        nlinarith
      exact lt_of_lt_of_le hlt hle
    · linarith [hst.2.2]
  · obtain ⟨hTL, hTW, hlog, harg, hmon⟩ := hpoly
    refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · by_cases hpos : 0 ≤ Real.log ‖p.1‖ + 1
      · have hhalf : (K / 2) * (Real.log ‖p.1‖ + 1) ≤ K * (Real.log ‖p.1‖ + 1) := by
          have hcoef : K / 2 ≤ K := by linarith
          exact mul_le_mul_of_nonneg_right hcoef hpos
        linarith
      · have hneg : Real.log ‖p.1‖ + 1 < 0 := lt_of_not_ge hpos
        have hprod : (K / 2) * (Real.log ‖p.1‖ + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ K / 2) (le_of_lt hneg)
        linarith
    · have hδ : -(17 : ℝ) * (‖p.1‖ + ‖p.2‖) ≤ -(1 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
        have hs : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
        nlinarith
      exact lt_of_le_of_lt hδ harg
    · by_cases hpos : 0 ≤ Real.log ‖p.1‖ + 1
      · have hhalf : (K / 2) * (Real.log ‖p.1‖ + 1) * ‖p.2‖ ≤
            K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith : K / 2 ≤ K)
            (mul_nonneg hpos (norm_nonneg _))
        have hrhs : ‖p.1‖ * p.2.re + (1 : ℝ) * (‖p.1‖ + ‖p.2‖) ≤
            ‖p.1‖ * p.2.re + (17 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
          have hs : 0 ≤ ‖p.1‖ + ‖p.2‖ := by positivity
          nlinarith
        linarith
      · have hneg : Real.log ‖p.1‖ + 1 < 0 := lt_of_not_ge hpos
        have hL : 0 < ‖p.1‖ := by
          by_contra h
          have h0 : ‖p.1‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
          rw [h0, Real.log_zero] at hneg
          linarith
        have hLHS : (K / 2) * (Real.log ‖p.1‖ + 1) * ‖p.2‖ ≤ 0 := by
          have hprod : (K / 2) * (Real.log ‖p.1‖ + 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ K / 2) (le_of_lt hneg)
          exact mul_nonpos_of_nonpos_of_nonneg hprod (norm_nonneg _)
        have hRHS : 0 < ‖p.1‖ * p.2.re + (17 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
          have hW : 0 < p.2.re := by linarith
          have h1 : 0 < ‖p.1‖ * p.2.re := mul_pos hL hW
          have h2 : 0 ≤ (17 : ℝ) * (‖p.1‖ + ‖p.2‖) := by positivity
          linarith
        linarith

/- The inner coefficient box is cut by half the outer radii. -/
private theorem mixedFastInnerBox_subset_outer (S : MixedSpec) :
    mixedFastInnerBox S ⊆ mixedFastOuterBox S := by
  intro x hx
  have hA : 0 < mixedFastPassageAmplitude (mixedRoomData S) := mixedFastPassageAmplitude_pos S
  have hS : 0 < S.stateRadius := S.stateRadius_positive
  have hP : 0 < S.parameterRadius := S.parameterRadius_positive
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_trans hx.1 (by nlinarith)
  · exact lt_trans hx.2.1 (by nlinarith)
  · exact lt_trans hx.2.2.1 (by nlinarith)
  · exact lt_trans hx.2.2.2 (by nlinarith)

private theorem analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_complexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

/-- A free node of one triangular scale step reads the corresponding free coordinate. -/
private theorem flagScaleStep_free (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = X (Classical.choose h) := by
  classical
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := rfl
  rw [hstep, dif_pos h]

/-- A dependent node of one triangular scale step is an exponential of a linear form. -/
private theorem flagScaleStep_dependent (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i) := by
  classical
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := rfl
  rw [hstep, dif_neg h]

private theorem analyticAt_flagScaleStep {Z : ComplexSpace (n + k) → Fin m → ℂ}
    {x : ComplexSpace (n + k)} (hZ : AnalyticAt ℂ Z x) {E : FlagChartExtension D}
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
      (complexFreePart z) (Z z)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
        (complexFreePart z) (Z z) i) =
        fun z => complexFreePart z (Classical.choose hi) := by
      funext z
      exact flagScaleStep_free (E.background (complexOrdinaryPart z)) (complexFreePart z) (Z z) hi
    rw [heq]
    exact (analyticAt_pi_iff.mp (analyticAt_complexFreePart x)) (Classical.choose hi)
  · have hprev := analyticAt_pi_iff.mp hZ
    have hsum : AnalyticAt ℂ (fun z => ∑ j : Fin m, (F.coefficient i j : ℂ) * Z z j) x :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hprev j)
    have hB : AnalyticAt ℂ (fun z => E.background (complexOrdinaryPart z) i) x :=
      (E.background_analytic i (complexOrdinaryPart x) hx).comp (analyticAt_complexOrdinaryPart x)
    have hexp : AnalyticAt ℂ (fun z => Complex.exp
        (∑ j : Fin m, (F.coefficient i j : ℂ) * Z z j + E.background (complexOrdinaryPart z) i)) x :=
      (hsum.add hB).cexp'
    have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
        (complexFreePart z) (Z z) i) =
        fun z => Complex.exp (∑ j : Fin m, (F.coefficient i j : ℂ) * Z z j +
          E.background (complexOrdinaryPart z) i) := by
      funext z
      exact flagScaleStep_dependent (E.background (complexOrdinaryPart z)) (complexFreePart z)
        (Z z) hi
    rw [heq]
    exact hexp

private theorem analyticAt_flagScaleIter (E : FlagChartExtension D) (r : ℕ)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z =>
      (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
        (0 : Fin m → ℂ)) x := by
  induction r with
  | zero =>
      simp only [Function.iterate_zero]
      exact analyticAt_const
  | succ r ih =>
      have hstep : AnalyticAt ℂ (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
          (complexFreePart z)
          ((flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
            (0 : Fin m → ℂ))) x :=
        analyticAt_flagScaleStep ih hx
      have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
          (complexFreePart z)
          ((flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
            (0 : Fin m → ℂ))) =
          (fun z =>
            (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r.succ]
              (0 : Fin m → ℂ)) := by
        funext z
        exact (Function.iterate_succ_apply'
          (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z)) r
          (0 : Fin m → ℂ)).symm
      exact heq ▸ hstep

private theorem analyticAt_flagScales (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  simpa [flagScales, flagScaleVector] using analyticAt_flagScaleIter E m x hx

private theorem analyticAt_flagComplexClock {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) (j : Fin 2)
    (x : ComplexSpace (n + k)) (hE : complexOrdinaryPart x ∈ E.domain)
    (hclock : complexOrdinaryPart x ∈ (Y.clock j).domain) :
    AnalyticAt ℂ (fun z => flagComplexClock E (A.clockExpression j) (Y.clock j) z) x := by
  have hscales := analyticAt_flagScales E x hE
  have hsum : AnalyticAt ℂ (fun z => ∑ l : Fin m,
      (clockCoefficients (A.clockExpression j) l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hrest : AnalyticAt ℂ (fun z => (Y.clock j).value (complexOrdinaryPart z)) x :=
    ((Y.clock j).analytic (complexOrdinaryPart x) hclock).comp (analyticAt_complexOrdinaryPart x)
  have hjoined := hsum.add hrest
  have heq :
      ((fun z => ∑ l : Fin m, (clockCoefficients (A.clockExpression j) l : ℂ) * flagScales E z l) +
        fun z => (Y.clock j).value (complexOrdinaryPart z)) =
      fun z => flagComplexClock E (A.clockExpression j) (Y.clock j) z := by
    funext z
    simp [flagComplexClock, Pi.add_apply]
  exact heq ▸ hjoined

private theorem analyticAt_mixedComplexLayout (y : ComplexSpace a) :
    AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

private theorem analyticAt_fastChartPoint {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  rcases hx with ⟨⟨⟨hE, hclock0⟩, hclock1⟩, hbounded⟩
  have hclocks0 := analyticAt_flagComplexClock Y 0 x hE hclock0
  have hclocks1 := analyticAt_flagComplexClock Y 1 x hE hclock1
  have hboundedValues : AnalyticAt ℂ
      (fun z => fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    rw [analyticAt_pi_iff]
    intro j
    exact ((Y.bounded j).analytic (complexOrdinaryPart x) (Set.mem_iInter.mp hbounded j)).comp
      (analyticAt_complexOrdinaryPart x)
  have hlayout : AnalyticAt ℂ (fun z =>
      mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    (analyticAt_mixedComplexLayout _).comp hboundedValues
  have hcoeff : AnalyticAt ℂ (fun z =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  simpa [MixedChartData.point] using (hclocks0.prod hclocks1).prod hcoeff

private theorem analyticAt_mixedOutputJet (P : MixedFastPassage S) (word : List (Fin a))
    {p : (ℂ × ℂ) × MixedCoefficientPoint S}
    (hp : p ∈ mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S) :
    AnalyticAt ℂ (mixedOutputJet C (Function.uncurry P.output) word) p := by
  induction word with
  | nil =>
      simpa [mixedOutputJet] using P.analytic p hp
  | cons j rest ih =>
      change AnalyticAt ℂ (fun z =>
        fderiv ℂ (mixedOutputJet C (Function.uncurry P.output) rest) z
          (mixedDirection (C.layout (Pi.single j 1)))) p
      exact ((ContinuousLinearMap.apply ℂ ℂ
        (mixedDirection (C.layout (Pi.single j 1)))).analyticAt _).comp ih.fderiv

/- Proof sketch. As `analyticOnNhd_mixedCentral` (`MixedLayers/Pending/MixedCentralFacts.lean`). (1) The jet
`mixedOutputJet C (Function.uncurry P.output) word` is analytic on the open set
`mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S` (`P.analytic`; induction on `word` with
`AnalyticOnNhd.fderiv` and evaluation at a fixed vector; openness: `isOpen_mixedFastClocks` with `0 < P.threshold / 2`,
the box is open). (2) The point map `(fastChartData A).point` is analytic on the ordinary ball (as in
`isOpen_fastCentralDomain`: flag scales, clock and bounded extensions; `mixedComplexLayout` is linear).
(3) It maps the central domain into that set: clocks by `mixedFastClocks_margin P.offset_large P.threshold_large` at
the centre of the unit ball; coefficient point `((fastChartData A).point x).2 = fastCoefficientPoint (fastChartData A)
(complexOrdinaryPart x)` (definitional) lies in `mixedFastInnerBox S ⊆ mixedFastOuterBox S` by `hbox` (ordinary part
in the ball of radius `κ.radius ≤ 2 κ.radius`). Compose (`AnalyticAt.comp`). -/
/-- The central value is holomorphic on the central domain. Source: `08-mixed.tex:209–305,1140–1151`. -/
theorem analyticOnNhd_fastCentralValue (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S) :
    AnalyticOnNhd ℂ (fastCentralValue P A word) (fastCentralDomain P κ) := by
  intro x hx
  rcases hx with ⟨hball, hclocks⟩
  have hT : 0 < P.threshold := by linarith [P.threshold_large, P.offset_large]
  have houterClocks : ((fastChartData A).point x).1 ∈
      mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 :=
    mixedFastClocks_inner_subset P.offset_large hT hclocks
  have hwide : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) := by
    rw [Metric.mem_ball] at hball ⊢
    exact lt_trans hball (by nlinarith [κ.radius_pos])
  have hord : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain := by
    apply κ.ball_inside
    rw [Metric.mem_ball] at hball ⊢
    exact lt_trans hball (by nlinarith [κ.radius_pos])
  have houterBox : ((fastChartData A).point x).2 ∈ mixedFastOuterBox S := by
    have hpt : ((fastChartData A).point x).2 =
        fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) := rfl
    rw [hpt]
    exact mixedFastInnerBox_subset_outer S (hbox _ hwide)
  have hpoint := analyticAt_fastChartPoint (fastChartData A) x hord
  have hjet := analyticAt_mixedOutputJet (C := C) (K := K) P word ⟨houterClocks, houterBox⟩
  have hcomp := hjet.comp hpoint
  have heq :
      (mixedOutputJet C (Function.uncurry P.output) word ∘ (fastChartData A).point) =
        fastCentralValue P A word := by
    funext z
    simp [fastCentralValue, Function.comp_apply]
  exact heq ▸ hcomp

end Hilbert16.MixedLayers
