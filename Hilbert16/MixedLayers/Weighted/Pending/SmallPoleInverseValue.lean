import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem small_flagScaleVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  classical
  unfold flagScaleVector
  funext i
  let T := flagScaleStep F B X
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      (T^[d] 0) ⟨v, hv⟩ = (T^[d + 1] 0) ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply' T d' 0,
          Function.iterate_succ_apply' T (d' + 1) 0]
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · simp [T, flagScaleStep, hfree]
        · have hsum :
            (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d'] 0) j)) =
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * ((T^[d' + 1] 0) j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hmeasure' : m - j.val < μ := by omega
              have hstep : m - j.val ≤ d' := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          simpa [T, flagScaleStep, hfree, hsum]
  have hstable := hcoord (m - i.val) i.val i.isLt rfl m (by omega)
  rw [Function.iterate_succ_apply' T m 0] at hstable
  exact hstable.symm

private theorem small_flagScales_dependent_eq {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
        E.background (complexOrdinaryPart x) i) := by
  have hfixed := congrFun (small_flagScaleVector_fixed F
    (E.background (complexOrdinaryPart x)) (complexFreePart x)) i
  simpa [flagScales, flagScaleStep, hi] using hfixed.symm

private theorem small_dependent_scale_inverse {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) (i : Fin m) (hi : i ∉ Set.range F.freeNode) :
    Complex.exp (-∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) =
        (flagScales E x i)⁻¹ := by
  let Z : Fin m → ℂ := flagScales E x
  let B : Fin m → ℂ := E.background (complexOrdinaryPart x)
  have hscale : Z i = Complex.exp
      (∑ l, (F.coefficient i l : ℂ) * Z l + B i) := by
    simpa [Z, B] using small_flagScales_dependent_eq x hi
  have hsum : (∑ l : Fin m, ((F.coefficient i l : ℝ) : ℂ) * Z l) =
      ∑ l : Fin m, (F.coefficient i l : ℂ) * Z l := rfl
  have hExp : Complex.exp
      (-∑ l : Fin m, ((F.coefficient i l : ℝ) : ℂ) * Z l) * Complex.exp (-B i) =
        (Z i)⁻¹ := by
    rw [← Complex.exp_add]
    have hcombine :
        -(∑ l : Fin m, ((F.coefficient i l : ℝ) : ℂ) * Z l) + -B i =
          -((∑ l : Fin m, (F.coefficient i l : ℂ) * Z l) + B i) := by
      rw [hsum]
      ring
    rw [hcombine, Complex.exp_neg, ← hscale]
  simpa [Z, B] using hExp

/-- The selected argument is the inverse primary scale on the actual independent chart. Source: `08-mixed.tex:1170–1175`. -/
theorem smallPreChart_pole_inverse_value {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (x : ComplexSpace (n + k)),
      complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain →
        (∀ (t : Fin k), complexFreePart x t ≠ 0) →
          (smallBasePres g (fastChartData A) ν hν).argument (fastPoleRatio g (fastExtension D)).inverseSlot
              x =
            (flagScales (fastExtension D) x g.ratioNode)⁻¹ := by
  intro ν hν x hdomain hfree
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let Z : Fin m → ℂ := flagScales E x
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
      ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  change flagShiftFrom E 0
      (smallSlotExponent g ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
    smallSlotFactor g (fastChartData A) ν
      ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
      (complexOrdinaryPart x) = _
  rw [hinv]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor]
  rw [show flagShiftFrom E 0 (F.coefficient i) x =
    Complex.exp (-∑ l : Fin m, (F.coefficient i l : ℂ) * Z l) by
      unfold flagShiftFrom
      simp [Z]]
  exact small_dependent_scale_inverse (E := E) x i g.ratio_dependent

end Hilbert16.MixedLayers
