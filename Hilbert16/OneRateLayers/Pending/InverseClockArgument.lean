import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
import Hilbert16.OneRateLayers.Pending.LayerRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerValueAnalytic
/-!
# The inverse-clock argument is the inverse leading clock
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. `(layerPresentation …).argument 2 x = flagShiftFrom E 0 (F.coefficient i) x * (exp (-B_i) / A₀)` with `i := layerLeadNode A` (`layerExponent`, `layerFactor`: the index-2 branches, `B_i := E.background (complexOrdinaryPart x) i`). The lead node is dependent (`(layerPrimary A).primary_logs`, as in the sketch of `layerExponent_positive`), so the fixed-point identity of the triangular scale system (`flagScaleVector F B X = flagScaleStep F B X (flagScaleVector F B X)`: the `r`-th iterate is stable at nodes `≥ m - r`, see the sketch of `flagScaleVector_perturb`) gives `Z_i = exp (∑_l F_il Z_l + B_i)`; `flagShiftFrom E 0 ν x = exp (-∑ ν_l Z_l)`; combine with `Complex.exp_add`, `Complex.exp_neg`. -/
/-- The `m`-th iterate of the triangular scale step is stable at every node:
from step `d` on, nodes at or after `m - d` no longer move. -/
private theorem flagScaleStep_iterate_stable'
    {m k : ℕ} (F : FlagSignature m k) (Bc : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F Bc X)^[d + 1] 0 i = (flagScaleStep F Bc X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F Bc X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F Bc X (T^[d + 1] 0) i =
        flagScaleStep F Bc X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + Bc i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

/-- The fixed-point identity of the triangular scale system at a dependent node:
`Z_i = exp (∑_j c_ij Z_j + B_i)`. -/
private theorem flagScaleVector_dependent'
    {m k : ℕ} (F : FlagSignature m k) (Bc : ComplexSpace m) (X : ComplexSpace k)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F Bc X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F Bc X j + Bc i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F Bc X)^[m + 1] 0 j = (flagScaleStep F Bc X)^[m] 0 j := by
    intro j
    exact flagScaleStep_iterate_stable' F Bc X m j (by omega)
  have hfixed : flagScaleStep F Bc X (flagScaleVector F Bc X) = flagScaleVector F Bc X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

/-- The inverse-clock argument of the layer presentation is `1 / (A₀ Z_i)`. -/
theorem layerArgument_two_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y 0 0).argument (2 : Fin (m + 3)) x =
      1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) := by
  classical
  have hcoeff : (layerPrimary A).coefficient (layerLeadNode A) ≠ 0 :=
    ne_of_gt (layerLeadCoeff_pos A)
  have hdep : layerLeadNode A ∉ Set.range F.freeNode :=
    (layerPrimary A).primary_logs _ hcoeff
  have hZi : flagScales E x (layerLeadNode A) =
      Complex.exp (∑ j, (F.coefficient (layerLeadNode A) j : ℂ) * flagScales E x j +
        E.background (complexOrdinaryPart x) (layerLeadNode A)) := by
    simpa only [flagScales] using
      flagScaleVector_dependent' F (E.background (complexOrdinaryPart x))
        (complexFreePart x) hdep
  have h2 : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  have harg : (layerPresentation X C word Y 0 0).argument (2 : Fin (m + 3)) x =
      Complex.exp (-∑ l : Fin m, (F.coefficient (layerLeadNode A) l : ℂ) * flagScales E x l) *
        (Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A)) /
          (layerLeadCoeff A : ℂ)) := by
    simp [layerPresentation, FlagPresentation.argument, layerExponent, layerFactor, flagShiftFrom,
      h2]
  rw [harg, hZi, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have hA : (layerLeadCoeff A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (layerLeadCoeff_pos A))
  field_simp [hA]

end Hilbert16.OneRateLayers
