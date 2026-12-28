import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastPoleInverse_flagScaleVector_fixed (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val →
      ((flagScaleStep F B X)^[r + 1] 0) i = ((flagScaleStep F B X)^[r] 0) i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        conv_lhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) (r + 1) 0]
        conv_rhs => rw [Function.iterate_succ_apply' (flagScaleStep F B X) r 0]
        change (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r + 1] 0) j + B i)) =
               (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
                else Complex.exp (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F B X)^[r] 0) j + B i))
        by_cases hfree : i ∈ Set.range F.freeNode
        · rw [dif_pos hfree, dif_pos hfree]
        · rw [dif_neg hfree, dif_neg hfree]
          apply congrArg Complex.exp
          apply congrArg (· + B i)
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hzero : F.coefficient i j = 0
          · simp [hzero]
          · have hlt : i.val < j.val := by
              by_contra hnot
              exact hzero (F.triangular i j (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot)))
            have hmj : m ≤ r + j.val := by omega
            rw [ih j hmj]
  funext i
  have hstep : flagScaleStep F B X (flagScaleVector F B X) =
      (flagScaleStep F B X)^[m + 1] 0 :=
    (Function.iterate_succ_apply' (flagScaleStep F B X) m 0).symm
  rw [congrFun hstep i]
  exact hiterate m i (by omega)

private theorem fastPoleInverse_flagScaleStep_fixed (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) :
    flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (flagScales E x) = flagScales E x := by
  simpa [flagScales] using fastPoleInverse_flagScaleVector_fixed
    (F := F) (E.background (complexOrdinaryPart x)) (complexFreePart x)

private theorem fastPoleInverse_flagScale_dependent (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp
      (∑ j, (F.coefficient i j : ℂ) * flagScales E x j + E.background (complexOrdinaryPart x) i) := by
  have h := congrFun (fastPoleInverse_flagScaleStep_fixed (F := F) E x) i
  simpa [flagScaleStep, hi] using h.symm

private theorem fastPoleInverse_flagShiftFrom_zero (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (ν : Space m) :
    flagShiftFrom E 0 ν x = Complex.exp
      (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  congr 1

private theorem fastPoleInverse_dependent_scale_inverse (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Complex.exp (-∑ j : Fin m, (F.coefficient i j : ℂ) * flagScales E x j) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) =
        (flagScales E x i)⁻¹ := by
  let Z := flagScales E x
  let B := E.background (complexOrdinaryPart x)
  have hscale : Z i = Complex.exp
      (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
    simpa [Z, B] using fastPoleInverse_flagScale_dependent (F := F) E x i hi
  have hsum : (∑ j : Fin m, (F.coefficient i j : ℂ) * Z j) =
      ∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j := rfl
  have hExp : Complex.exp
      (-∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j) *
      Complex.exp (-B i) = (Z i)⁻¹ := by
    rw [← Complex.exp_add]
    have hcombine :
        -(∑ j : Fin m, ((F.coefficient i j : ℝ) : ℂ) * Z j) + -B i =
          -((∑ j : Fin m, (F.coefficient i j : ℂ) * Z j) + B i) := by
      rw [hsum]
      ring
    rw [hcombine, Complex.exp_neg, ← hscale]
  simpa [Z, B] using hExp

private theorem fastPoleInverse_argument_slot {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) (s : FastSlot m) (hs : s.Valid g) :
    (fastBasePres g Y hω ν hν).argument (fastSlotEquiv g ⟨s, hs⟩) x =
      flagShiftFrom E 0 (fastSlotExponent g ω ν s) x *
        fastSlotFactor g Y ω ν s (complexOrdinaryPart x) := by
  change flagShiftFrom E 0 (fastSlotExponent g ω ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1) x *
    fastSlotFactor g Y ω ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1 (complexOrdinaryPart x) = _
  have heq : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩) = ⟨s, hs⟩ :=
    (fastSlotEquiv g).symm_apply_apply ⟨s, hs⟩
  rw [heq]

/-- The selected argument is the inverse primary scale on the actual independent chart. Source: `08-mixed.tex:1170–1175`. -/
theorem fastPreChart_pole_inverse_value {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)),
      complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain →
        (∀ (t : Fin k), complexFreePart x t ≠ 0) →
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument (fastPoleRatio g (fastExtension D)).inverseSlot
              x =
            (flagScales (fastExtension D) x g.ratioNode)⁻¹ := by
  intro ν hν x hxOrd hfree
  have harg := fastPoleInverse_argument_slot g (fastChartData A) (fastOmega_pos S)
    ν hν x FastSlot.inverse trivial
  rw [show (fastPoleRatio g (fastExtension D)).inverseSlot =
      fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩ by rfl]
  rw [harg]
  simp only [fastSlotExponent, fastSlotFactor]
  rw [fastPoleInverse_flagShiftFrom_zero (F := F) (fastExtension D) x
    (F.coefficient g.ratioNode)]
  exact fastPoleInverse_dependent_scale_inverse (F := F) (fastExtension D) x
    g.ratioNode g.ratio_dependent

end Hilbert16.MixedLayers
