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
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem flagScaleStep_late_eq (F : FlagSignature m k) (j : Fin m)
    (B : ComplexSpace m) (X X' : ComplexSpace k) (Z Z' : Fin m → ℂ)
    (hX : ∀ s, j.val ≤ (F.freeNode s).val → X s = X' s)
    (hZ : ∀ i, j.val ≤ i.val → Z i = Z' i) :
    ∀ i, j.val ≤ i.val → flagScaleStep F B X Z i = flagScaleStep F B X' Z' i := by
  classical
  intro i hi
  by_cases hfree : i ∈ Set.range F.freeNode
  · let s : Fin k := Classical.choose hfree
    have hs : F.freeNode s = i := Classical.choose_spec hfree
    have hXs : X s = X' s := hX s (by rw [hs]; exact hi)
    simpa [flagScaleStep, hfree, s] using hXs
  · have hsum :
        (∑ l : Fin m, (F.coefficient i l : ℂ) * Z l) =
          ∑ l : Fin m, (F.coefficient i l : ℂ) * Z' l := by
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hzero : F.coefficient i l = 0
      · simp [hzero]
      · have hil : i.val < l.val := by
          by_contra hn
          have hli : l ≤ i :=
            Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hn)
          exact hzero (F.triangular i l hli)
        rw [hZ l (hi.trans (Nat.le_of_lt hil))]
    simp [flagScaleStep, hfree, hsum]

private theorem flagScaleVector_late_eq (F : FlagSignature m k) (j : Fin m)
    (B : ComplexSpace m) (X X' : ComplexSpace k)
    (hX : ∀ s, j.val ≤ (F.freeNode s).val → X s = X' s) :
    ∀ i, j.val ≤ i.val → flagScaleVector F B X i = flagScaleVector F B X' i := by
  intro i hi
  have hiter : ∀ r, ∀ i, j.val ≤ i.val →
      (flagScaleStep F B X)^[r] 0 i = (flagScaleStep F B X')^[r] 0 i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        rfl
    | succ r ih =>
        intro i hi
        simp only [Function.iterate_succ_apply']
        exact flagScaleStep_late_eq F j B X X' _ _ hX
          (fun l hl => ih l hl) i hi
  simpa [flagScaleVector] using hiter m i hi

private theorem smallCentralPoint_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    {x y : ComplexSpace (n + k)}
    (hordinary : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ (s : Fin k), (g.leadingNode 0).val ≤ (F.freeNode s).val →
      complexFreePart x s = complexFreePart y s) :
    (fastChartData A).point x = (fastChartData A).point y := by
  let E : FlagChartExtension D := fastExtension D
  let Y : MixedChartData A E := fastChartData A
  have hscale : ∀ l : Fin m, g.leadingNode 0 ≤ l →
      flagScales E x l = flagScales E y l := by
    intro l hl
    change flagScaleVector F (E.background (complexOrdinaryPart x)) (complexFreePart x) l =
      flagScaleVector F (E.background (complexOrdinaryPart y)) (complexFreePart y) l
    rw [hordinary]
    exact flagScaleVector_late_eq F (g.leadingNode 0)
      (E.background (complexOrdinaryPart y)) (complexFreePart x) (complexFreePart y)
      hfree l (Fin.le_iff_val_le_val.mp hl)
  have hclock (i : Fin 2) :
      flagComplexClock E (A.clockExpression i) (Y.clock i) x =
        flagComplexClock E (A.clockExpression i) (Y.clock i) y := by
    unfold flagComplexClock
    rw [hordinary]
    apply congrArg (fun z : ℂ => z + (Y.clock i).value (complexOrdinaryPart y))
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hlt : l < g.leadingNode 0
    · have hzero : clockCoefficients (A.clockExpression i) l = 0 := by
        rw [g.primary_eq i]
        simp only [clockCoefficients]
        by_cases hi : i = 0
        · subst i
          exact g.leading_before 0 l hlt
        · have h10 : i = 1 := by
            fin_cases i <;> simp_all
          subst i
          have horder : g.leadingNode 0 < g.leadingNode 1 := by
            simpa [otherMixedClock] using g.dominant_earlier
          exact g.leading_before 1 l (hlt.trans horder)
      simp [hzero]
    · have hle : g.leadingNode 0 ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hlt)
      rw [hscale l hle]
  unfold MixedChartData.point
  rw [hclock 0, hclock 1, hordinary]

/- Proof sketch. As `fastCentral_independent` (`FastCentralIndependent.lean`) with the roles of the clocks exchanged: the
central value depends on `x` only through `(fastChartData A).point x`; the clock coefficients vanish below each clock's
leading node, which is `≥ g.leadingNode 0` for both clocks (`g.dominant_earlier`: `leadingNode 0 < leadingNode 1`); the
flag scale at node `l` uses only the ordinary part and free coordinates at free nodes `≥ l`. -/
/-- The central value uses no free input preceding the leading clock. Source: `08-mixed.tex:65–95,1140–1151`. -/
theorem smallCentral_independent {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) :
    ∀ j ≤ g.leadingNode 0,
      ∀ x ∈ smallCentralDomain P κ,
        ∀ y ∈ smallCentralDomain P κ,
          complexOrdinaryPart x = complexOrdinaryPart y →
            (∀ (s : Fin k), j.val ≤ (F.freeNode s).val → complexFreePart x s = complexFreePart y s) →
              smallCentralValue G A word x = smallCentralValue G A word y := by
  intro j hj x hx y hy hordinary hfree
  have hpoint := smallCentralPoint_eq g hordinary (by
    intro s hs
    exact hfree s (by omega))
  change mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word ((fastChartData A).point x) =
    mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word ((fastChartData A).point y)
  rw [hpoint]

end Hilbert16.MixedLayers
