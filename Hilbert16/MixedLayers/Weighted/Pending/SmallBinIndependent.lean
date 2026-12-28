import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallBin_flagScaleStep_free (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F B X Z i = X (Classical.choose h) := by
  have hstep : flagScaleStep F B X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) := by
    classical
    rfl
  rw [hstep, dif_pos h]

private theorem smallBin_flagScaleStep_dependent (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  have hstep : flagScaleStep F B X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) := by
    classical
    rfl
  rw [hstep, dif_neg h]

private theorem smallBin_flagScaleIter_eq (σ : Fin m) (B : ComplexSpace m)
    {X Y : ComplexSpace k}
    (hXY : ∀ s, σ ≤ F.freeNode s → X s = Y s) (r : ℕ) :
    ∀ i, σ ≤ i →
      (flagScaleStep F B X)^[r] (0 : Fin m → ℂ) i =
        (flagScaleStep F B Y)^[r] (0 : Fin m → ℂ) i := by
  induction r with
  | zero =>
      intro i hi
      rfl
  | succ r ih =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hfree : i ∈ Set.range F.freeNode
      · rw [smallBin_flagScaleStep_free B X _ hfree,
            smallBin_flagScaleStep_free B Y _ hfree]
        apply hXY
        rw [Classical.choose_spec hfree]
        exact hi
      · rw [smallBin_flagScaleStep_dependent B X _ hfree,
            smallBin_flagScaleStep_dependent B Y _ hfree]
        apply congrArg Complex.exp
        have hsum :
            (∑ j : Fin m, (F.coefficient i j : ℂ) *
              ((flagScaleStep F B X)^[r] (0 : Fin m → ℂ)) j) =
            (∑ j : Fin m, (F.coefficient i j : ℂ) *
              ((flagScaleStep F B Y)^[r] (0 : Fin m → ℂ)) j) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hσj : σ ≤ j
          · rw [ih j hσj]
          · have hjσ : j < σ := lt_of_not_ge hσj
            have hji : j ≤ i := le_trans (le_of_lt hjσ) hi
            simp [F.triangular i j hji]
        rw [hsum]

private theorem smallBin_flagScales_ratio_eq
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 0)
    {x y : ComplexSpace (n + k)}
    (hOrd : complexOrdinaryPart x = complexOrdinaryPart y)
    (hFree : ∀ s : Fin k,
      g.retirementNode.val + 1 ≤ (F.freeNode s).val + 1 →
        complexFreePart x s = complexFreePart y s) :
    flagScales E x g.ratioNode = flagScales E y g.ratioNode := by
  have hBg : E.background (complexOrdinaryPart x) =
      E.background (complexOrdinaryPart y) := congrArg E.background hOrd
  have hXY : ∀ s, g.retirementNode ≤ F.freeNode s →
      complexFreePart x s = complexFreePart y s := by
    intro s hs
    apply hFree s
    have hsval : g.retirementNode.val ≤ (F.freeNode s).val := Fin.le_def.mp hs
    omega
  have hm : m - 1 + 1 = m := by
    have hpos : 0 < m := by
      have hlt := g.ratioNode.isLt
      omega
    omega
  have hiterX :
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[m]
          (0 : Fin m → ℂ) =
        flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
          ((flagScaleStep F (E.background (complexOrdinaryPart x))
            (complexFreePart x))^[m - 1] (0 : Fin m → ℂ)) := by
    let T := flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
    change T^[m] (0 : Fin m → ℂ) = T (T^[m - 1] (0 : Fin m → ℂ))
    calc
      _ = T^[m - 1 + 1] (0 : Fin m → ℂ) :=
        congrArg (fun r : ℕ => T^[r] (0 : Fin m → ℂ)) hm.symm
      _ = T (T^[m - 1] (0 : Fin m → ℂ)) :=
        Function.iterate_succ_apply' T (m - 1) (0 : Fin m → ℂ)
  have hiterY :
      (flagScaleStep F (E.background (complexOrdinaryPart y)) (complexFreePart y))^[m]
          (0 : Fin m → ℂ) =
        flagScaleStep F (E.background (complexOrdinaryPart y)) (complexFreePart y)
          ((flagScaleStep F (E.background (complexOrdinaryPart y))
            (complexFreePart y))^[m - 1] (0 : Fin m → ℂ)) := by
    let T := flagScaleStep F (E.background (complexOrdinaryPart y)) (complexFreePart y)
    change T^[m] (0 : Fin m → ℂ) = T (T^[m - 1] (0 : Fin m → ℂ))
    calc
      _ = T^[m - 1 + 1] (0 : Fin m → ℂ) :=
        congrArg (fun r : ℕ => T^[r] (0 : Fin m → ℂ)) hm.symm
      _ = T (T^[m - 1] (0 : Fin m → ℂ)) :=
        Function.iterate_succ_apply' T (m - 1) (0 : Fin m → ℂ)
  change flagScaleVector F (E.background (complexOrdinaryPart x))
      (complexFreePart x) g.ratioNode =
    flagScaleVector F (E.background (complexOrdinaryPart y))
      (complexFreePart y) g.ratioNode
  unfold flagScaleVector
  rw [hiterX, hiterY, hBg]
  rw [smallBin_flagScaleStep_dependent
        (E.background (complexOrdinaryPart y)) (complexFreePart x) _ g.ratio_dependent,
      smallBin_flagScaleStep_dependent
        (E.background (complexOrdinaryPart y)) (complexFreePart y) _ g.ratio_dependent]
  let Zx := (flagScaleStep F (E.background (complexOrdinaryPart y))
    (complexFreePart x))^[m - 1] (0 : Fin m → ℂ)
  let Zy := (flagScaleStep F (E.background (complexOrdinaryPart y))
    (complexFreePart y))^[m - 1] (0 : Fin m → ℂ)
  have htail : ∀ j, g.retirementNode ≤ j → Zx j = Zy j := by
    intro j hj
    dsimp [Zx, Zy]
    exact smallBin_flagScaleIter_eq g.retirementNode
      (E.background (complexOrdinaryPart y)) hXY (m - 1) j hj
  have hsum :
      (∑ j : Fin m, (F.coefficient g.ratioNode j : ℂ) * Zx j) =
        (∑ j : Fin m, (F.coefficient g.ratioNode j : ℂ) * Zy j) := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjret : g.retirementNode ≤ j
    · rw [htail j hjret]
    · have hzero := g.retirement_before j (lt_of_not_ge hjret)
      simp [Zx, Zy, hzero]
  change
    Complex.exp (∑ j : Fin m, (F.coefficient g.ratioNode j : ℂ) * Zx j +
      E.background (complexOrdinaryPart y) g.ratioNode) =
    Complex.exp (∑ j : Fin m, (F.coefficient g.ratioNode j : ℂ) * Zy j +
      E.background (complexOrdinaryPart y) g.ratioNode)
  rw [hsum]

/-- Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
theorem smallPreChart_bin_independent {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (x y : ComplexSpace (n + k)),
      complexOrdinaryPart x = complexOrdinaryPart y →
        (∀ (s : Fin k),
            g.retirementNode.val + 1 ≤ (F.freeNode s).val + 1 →
              complexFreePart x s = complexFreePart y s) →
          binModulus (fastExtension D) g.ratioNode x = binModulus (fastExtension D) g.ratioNode y := by
  intro x y hOrd hFree
  change ‖flagScales (fastExtension D) x g.ratioNode‖ =
    ‖flagScales (fastExtension D) y g.ratioNode‖
  exact congrArg norm (smallBin_flagScales_ratio_eq g hOrd hFree)

end Hilbert16.MixedLayers
