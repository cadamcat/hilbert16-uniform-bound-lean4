import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # The exact bounded field with integer charges and independent shift -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

/-- Clearing the rational charge unit multiplies the forcing by the same
fixed integer. The domain retains the actual original field preimage.
Source: 07-regular.tex:24–40; 10-terminal.tex:846–945,1085–1105. -/
def MixedBoundedWFieldRoom.integerField {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) :
    BoundedAnalyticField (1+S.left.count+S.right.count+1+mixedIntegerOrdinaryCount S) where
  domain := mixedIntegerToGauge S ⁻¹' R.field.domain
  domain_open := R.field.domain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (mixedIntegerToGauge_analytic S x).continuousAt)
  value := fun x => (N.scale : ℂ) * R.field.value (mixedIntegerToGauge S x)
  analytic := fun x hx => analyticAt_const.mul ((R.field.analytic _ hx).comp (mixedIntegerToGauge_analytic S x))
  bound := (N.scale : ℝ) * R.field.bound
  bound_positive := mul_pos (Nat.cast_pos.mpr N.scale_positive) R.field.bound_positive
  bounded := fun x hx => by
    rw [norm_mul]
    have hnorm : ‖(N.scale : ℂ)‖ = (N.scale : ℝ) := by simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (R.field.bounded _ hx) (Nat.cast_nonneg _)
  real_values := fun x hx => by
    change ((N.scale : ℂ) * R.field.value (mixedIntegerToGauge S (complexify x))).im = 0
    rw [mixedIntegerToGauge_real]
    have hi : (R.field.value (complexify (mixedIntegerToGauge S x))).im = 0 :=
      R.field.real_values _ (by
        change complexify (mixedIntegerToGauge S x) ∈ R.field.domain
        rw [← mixedIntegerToGauge_real]
        exact hx)
    simp only [Complex.mul_im, Complex.natCast_im, hi, mul_zero, zero_mul, add_zero]

theorem MixedBoundedWFieldRoom.integerField_pack {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (t y δ : ℂ) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (α : ComplexSpace (mixedBoundedWParameterCount S)) :
    (R.integerField N).value (mixedIntegerPack S t E H y (mixedIntegerParameter δ α)) =
      (N.scale : ℂ) * R.field.value (mixedBoundedWPack S (δ+(1-2*δ)*t) y E H α) := by
  change (N.scale : ℂ) * R.field.value (mixedIntegerToGauge S _) = _
  rw [mixedIntegerToGauge_pack]

theorem MixedBoundedWFieldRoom.integerField_zero {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (t y : ℂ) (α : ComplexSpace (mixedIntegerOrdinaryCount S)) :
    (R.integerField N).value (mixedIntegerPack S t 0 0 y α) = 0 := by
  have hα : α = mixedIntegerParameter (α 0) (fun j => α j.succ) := by
    ext j
    refine Fin.cases rfl (fun j => rfl) j
  rw [hα, R.integerField_pack, R.zero, mul_zero]

theorem MixedBoundedWFieldRoom.integerField_source_domain {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) :
    (R.integerField N).domain ⊆ mixedIntegerToGauge S ⁻¹' mixedBoundedWDomain S v :=
  fun _ hx => R.source_domain hx

end Hilbert16.RawPackets
