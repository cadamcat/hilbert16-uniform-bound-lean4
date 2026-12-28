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
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Analyticity of the complex passage point and word jet

Holomorphicity of the complex passage point `(fastChartData A).point` on the chart ball of a
small-damping pre-chart, and holomorphicity of `mixedOutputJet` along layout directions.
Source: `08-mixed.tex:209–325,1140–1151`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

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

private theorem flagScaleStep_free (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = X (Classical.choose h) := by
  classical
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := rfl
  rw [hstep, dite_eq_left h]

private theorem flagScaleStep_dependent (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i) := by
  classical
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := rfl
  rw [hstep, dite_eq_right h]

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
        fun z => Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z z j +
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

private theorem analyticAt_complexFlagClock {A : PrimitiveFlagMap (.mixed S C) D}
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
  have hclocks0 := analyticAt_complexFlagClock Y 0 x hE hclock0
  have hclocks1 := analyticAt_complexFlagClock Y 1 x hE hclock1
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

/-- The complex passage point is holomorphic at every point whose ordinary part lies in the ball of
radius `4 κ.radius`. -/
theorem analyticAt_smallChartData_point {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) :
    AnalyticAt ℂ (fastChartData A).point x :=
  analyticAt_fastChartPoint (fastChartData A) x (κ.ball_inside hx)

/-- The word jet of an analytic function along layout directions is analytic. -/
theorem analyticAt_mixedOutputJet_of_analyticAt
    (C : MixedCertificate K S) (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ)
    {q : (ℂ × ℂ) × MixedCoefficientPoint S} (hf : AnalyticAt ℂ f q)
    (word : List (Fin a)) :
    AnalyticAt ℂ (mixedOutputJet C f word) q := by
  induction word with
  | nil => simpa [mixedOutputJet] using hf
  | cons j rest ih =>
      change AnalyticAt ℂ (fun z =>
        fderiv ℂ (mixedOutputJet C f rest) z
          (mixedDirection (C.layout (Pi.single j 1)))) q
      exact ((ContinuousLinearMap.apply ℂ ℂ
        (mixedDirection (C.layout (Pi.single j 1)))).analyticAt _).comp ih.fderiv

end Hilbert16.MixedLayers
