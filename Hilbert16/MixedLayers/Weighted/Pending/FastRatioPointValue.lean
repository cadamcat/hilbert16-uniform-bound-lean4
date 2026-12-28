import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-!
# The retained ratio at the band points of the meromorphic bands
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- On a meromorphic band the retained ratio at the band point is the ratio node's scale times the unit and the
quotient of the two correction factors at that point. Source: `08-mixed.tex:120–126,1170–1175`. -/
theorem fastPoleRatio_value_pointAt {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ g.ratioNode.val) (x : ComplexSpace (n + k))
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) :
    (fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x) =
      flagScales (fastExtension D) x g.ratioNode *
        (g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t (complexOrdinaryPart x) *
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1 t)) := by
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) x g.ratioNode
  let y := P.pointAt j x
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinvslot : Q.inverseSlot = fastSlotEquiv g
      inv := by
    rfl
  have hrow : P.exponent Q.inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S) ν
      ((fastSlotEquiv g).symm Q.inverseSlot).1 = _
    have hslotid : ((fastSlotEquiv g).symm Q.inverseSlot).1 = FastSlot.inverse := by
      rw [hinvslot]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (fastSlotEquiv g) inv)
    rw [hslotid]
    rfl
  have hfirst : j ≤ flagFirstIndex (P.exponent Q.inverseSlot) := by
    rw [hrow]
    by_contra hnot
    have hf : flagFirstIndex (F.coefficient g.ratioNode) < j := Nat.lt_of_not_ge hnot
    have hfm : flagFirstIndex (F.coefficient g.ratioNode) < m := by
      have hret := g.retirementNode.isLt
      have hratio := g.ratio_lt_retirement
      omega
    let hex : ∃ l : ℕ, ∃ hl : l < m,
        F.coefficient g.ratioNode ⟨l, hl⟩ ≠ 0 := by
      refine ⟨g.retirementNode.val, g.retirementNode.isLt, ?_⟩
      simpa using (ne_of_gt g.retirement_pos)
    have hfind : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
      simp [flagFirstIndex, hex]
    have hnonzero : F.coefficient g.ratioNode
        ⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩ ≠ 0 := by
      have hidx : (⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩ : Fin m) =
          ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
        apply Fin.ext
        exact hfind
      have heval := congrArg (F.coefficient g.ratioNode) hidx
      rw [heval]
      exact (Nat.find_spec hex).2
    have hratioVal : g.ratioNode.val < g.retirementNode.val :=
      Fin.lt_iff_val_lt_val.mp g.ratio_lt_retirement
    have hfr : flagFirstIndex (F.coefficient g.ratioNode) < g.retirementNode.val := by
      omega
    have hzero := g.retirement_before
      ⟨flagFirstIndex (F.coefficient g.ratioNode), hfm⟩
      (Fin.lt_iff_val_lt_val.mpr hfr)
    exact hnonzero hzero
  have hnot : ¬ P.Early j Q.inverseSlot := by
    unfold FlagPresentation.Early
    exact not_lt_of_ge hfirst
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot x := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot x * Z = 1 :=
    fastPoleInverse_mul_scale g ν hν x
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have harg : P.argument Q.inverseSlot x = Z⁻¹ := by
    calc
      P.argument Q.inverseSlot x = P.argument Q.inverseSlot x * (Z * Z⁻¹) := by
        rw [mul_inv_cancel₀ hZ, mul_one]
      _ = (P.argument Q.inverseSlot x * Z) * Z⁻¹ := by rw [← mul_assoc]
      _ = Z⁻¹ := by rw [hmul]; simp
  have hden : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := hreg.2
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (1 + ∑ t, Q.denominator t y.2 * y.1 t))
  rw [hslot, harg]
  field_simp [hZ, hden]
  <;> ring

end Hilbert16.MixedLayers
