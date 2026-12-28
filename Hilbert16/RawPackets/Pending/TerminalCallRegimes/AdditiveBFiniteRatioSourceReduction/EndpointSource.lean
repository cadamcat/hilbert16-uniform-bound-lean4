import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Full source room at zero local action ratio

All independent endpoint profiles and the full original state tube have
strict source room at the limiting fixed strip. The original signed powers
are retained before taking that limit. Source: 10-terminal.tex:973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

private theorem norm_complexify_eq {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro i
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) i

variable (S : AdditiveBSpec)

theorem real_source_mem (x : Args S ℝ) (hc : complexify x ∈ controlDomain S)
    (hχ : ‖realSlowProfile S x‖ < S.profileRadius)
    (hE : ‖realLeftProfile S x‖ < S.profileRadius)
    (hH : ‖realRightProfile S x‖ < S.profileRadius)
    (hz : |state S x - S.stateCenter| < S.stateRadius)
    (hη : ‖ordinary S x - S.parameterCenter‖ < S.parameterRadius) :
    complexify x ∈ sourceDomain S 0 := by
  refine ⟨hc, ?_⟩
  change ‖slowProfile S (complexify x)‖ < _ ∧ ‖leftProfile S (complexify x)‖ < _ ∧
    ‖rightProfile S (complexify x)‖ < _ ∧
    ‖(0 : ℂ) + state S (complexify x) - (S.stateCenter : ℂ)‖ < _ ∧
    ‖ordinary S (complexify x) - complexify S.parameterCenter‖ < _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [slowProfile_real S x hc, norm_complexify_eq] using hχ
  · simpa only [leftProfile_real S x hc, norm_complexify_eq] using hE
  · simpa only [rightProfile_real S x hc, norm_complexify_eq] using hH
  · simpa only [zero_add, state, complexify, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using hz
  · have heq : ordinary S (complexify x) - complexify S.parameterCenter =
        complexify (ordinary S x - S.parameterCenter) := by
      ext i
      simp only [ordinary, complexify, Pi.sub_apply, Complex.ofReal_sub]
    simpa only [heq, norm_complexify_eq] using hη

/-- At zero local ratio all physical powers are one. Every original
bounded profile and every state in its larger real tube has analytic room. -/
theorem endpoint_baseline_room (h v δ t z : ℝ) (E : Space S.left.count)
    (H : Space S.right.count) (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (hh : 0 ≤ h) (hδ : |δ| < 1 / 4) (ht : t ∈ Icc (0 : ℝ) 1)
    (hχ : ‖χ‖ < S.profileRadius) (hE : ‖E‖ < S.profileRadius)
    (hH : ‖H‖ < S.profileRadius) (hz : |z - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ((layerEquiv _ _ _).symm (h, E, H, v, normalCenter S χ η δ 0), t, z) ∈ endpointDomain S := by
  change complexify (endpointArgs S _ t z) ∈ sourceDomain S 0
  rw [endpointArgs_layout]
  let x := pack S t z (layerProfiles S.left h t E) (layerProfiles S.right h (1 - t) H) χ η δ 0
  have hc : complexify x ∈ controlDomain S := by
    have heq : timeArgument S (complexify x) =
        timeArgument S (complexify (pack S t 0 0 0 χ η δ 0)) := by
      rw [timeArgument_real, timeArgument_real]
      simp only [x, realTimeArgument, control_pack, time_pack]
    change timeArgument S (complexify x) ∈ profileDomain
    rw [heq]
    exact baseline_control S χ η δ 0 t hδ le_rfl ht
  have hsχ : realSlowProfile S x = χ := by
    funext i
    simp only [x, realSlowProfile, realTimeArgument, control_pack, time_pack, slow_pack,
      Matrix.cons_val_zero, Matrix.cons_val_one, boundedActionTime_zero δ t hδ,
      boundedActionTime_zero δ 1 hδ, div_one, Real.one_rpow, mul_one, ite_self]
  have hsE : realLeftProfile S x = layerProfiles S.left h t E := by
    funext i
    simp only [x, realLeftProfile, realTimeArgument, control_pack, time_pack, left_pack,
      Matrix.cons_val_zero, Matrix.cons_val_one, boundedActionTime_zero δ t hδ,
      Real.one_rpow, mul_one]
  have hsH : realRightProfile S x = layerProfiles S.right h (1 - t) H := by
    funext i
    simp only [x, realRightProfile, realTimeArgument, control_pack, time_pack, right_pack,
      Matrix.cons_val_zero, Matrix.cons_val_one, boundedActionTime_zero δ t hδ,
      boundedActionTime_zero δ 1 hδ, div_one, Real.one_rpow, mul_one]
  apply real_source_mem S x hc
  · rw [hsχ]; exact hχ
  · rw [hsE]; exact (layerProfiles_norm_le S.left h t E hh ht.1).trans_lt hE
  · rw [hsH]
    exact (layerProfiles_norm_le S.right h (1 - t) H hh (sub_nonneg.mpr ht.2)).trans_lt hH
  · simpa only [x, state_pack] using hz
  · simpa only [x, ordinary_pack] using hη

end Hilbert16.RawPackets.AdditiveBActionNormalization
