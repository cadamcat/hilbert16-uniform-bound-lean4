import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastParameters
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Exact integer-charge profiles at the rescaled mixed clock -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def mixedPositiveAmplitudes (R : MixedRateList) (e : Space R.count) : Space R.count :=
  fun j => if 0 < R.intercept j then e j else 0

theorem mixedPositiveAmplitudes_norm (R : MixedRateList) (e : Space R.count) :
    ‖mixedPositiveAmplitudes R e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases hp : 0 < R.intercept j
  · simpa only [mixedPositiveAmplitudes, hp, ite_true] using norm_le_pi_norm e j
  · simp only [mixedPositiveAmplitudes, hp, ite_false, norm_zero]
    exact norm_nonneg _

theorem mixedPositiveAmplitudes_continuous (R : MixedRateList) :
    Continuous (mixedPositiveAmplitudes R) := by
  apply continuous_pi
  intro j
  by_cases hp : 0 < R.intercept j
  · simpa only [mixedPositiveAmplitudes, hp, ite_true] using continuous_apply j
  · simpa only [mixedPositiveAmplitudes, hp, ite_false] using
      (continuous_const : Continuous (fun _ : Space R.count => (0 : ℝ)))

def MixedChargeNormalization.clock {S : MixedSpec} (N : MixedChargeNormalization S) (L : ℝ) : ℝ :=
  L / (N.scale : ℝ)

theorem MixedChargeNormalization.scale_mul_clock {S : MixedSpec} (N : MixedChargeNormalization S)
    (L : ℝ) : (N.scale : ℝ) * N.clock L = L := by
  unfold clock
  field_simp [Nat.cast_ne_zero.mpr N.scale_positive.ne']

theorem MixedChargeNormalization.clock_positive {S : MixedSpec} (N : MixedChargeNormalization S)
    {L : ℝ} (hL : 0 < L) : 0 < N.clock L := div_pos hL (Nat.cast_pos.mpr N.scale_positive)

theorem MixedChargeNormalization.clock_large {S : MixedSpec} (N : MixedChargeNormalization S)
    (L : ℕ → ℝ) (large : Tendsto L atTop atTop) :
    Tendsto (fun n => N.clock (L n)) atTop atTop :=
  large.atTop_div_const (Nat.cast_pos.mpr N.scale_positive)

private theorem integer_profile_identity (R : MixedRateList) (D : ℕ) (hD : 0 < D)
    (w : Fin R.count → ℕ) (hw : ∀ j, 0 < w j)
    (hid : ∀ j, 0 < R.intercept j → (w j : ℝ) = (D : ℝ) * (R.intercept j : ℝ))
    (L t : ℝ) (e : Space R.count) :
    layerProfiles ⟨R.count, w, hw⟩ (L / (D : ℝ)) t (mixedPositiveAmplitudes R e) =
      mixedBoundedWFastProfiles R L t e := by
  ext j
  by_cases hp : 0 < R.intercept j
  · simp only [layerProfiles, mixedPositiveAmplitudes, mixedBoundedWFastProfiles, hp, ite_true]
    rw [hid j hp]
    congr 2
    field_simp [Nat.cast_ne_zero.mpr hD.ne']
  · simp only [layerProfiles, mixedPositiveAmplitudes, mixedBoundedWFastProfiles, hp, ite_false, zero_mul]

theorem MixedChargeNormalization.left_profiles {S : MixedSpec} (N : MixedChargeNormalization S)
    (L t : ℝ) (e : Space S.left.count) :
    layerProfiles N.left (N.clock L) t (mixedPositiveAmplitudes S.left e) =
      mixedBoundedWFastProfiles S.left L t e :=
  integer_profile_identity S.left N.scale N.scale_positive N.leftWeight N.left_positive N.left_identity L t e

theorem MixedChargeNormalization.right_profiles {S : MixedSpec} (N : MixedChargeNormalization S)
    (L t : ℝ) (d : Space S.right.count) :
    layerProfiles N.right (N.clock L) t (mixedPositiveAmplitudes S.right d) =
      mixedBoundedWFastProfiles S.right L t d :=
  integer_profile_identity S.right N.scale N.scale_positive N.rightWeight N.right_positive N.right_identity L t d

/-- Every original positive-length layer uses the same clock and integer
charge unit. Zero-length slots have zero fast amplitudes, while their old
coefficient copies remain independent in the bounded parameters.
Source: 10-terminal.tex:890–945,1085–1105. -/
theorem MixedChargeNormalization.original_profiles {S : MixedSpec} (N : MixedChargeNormalization S)
    (rates : MixedBoundedWRateData S) (L W t : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (hL : L ≠ 0) :
    mixedBoundedWProfiles Real.exp S.left W t
        (layerProfiles N.left (N.clock L) t (mixedPositiveAmplitudes S.left e)) e =
      mixedProfiles S.left L W t e ∧
    mixedBoundedWProfiles Real.exp S.right W (1-t)
        (layerProfiles N.right (N.clock L) (1-t) (mixedPositiveAmplitudes S.right d)) d =
      mixedProfiles S.right L W (1-t) d := by
  rw [N.left_profiles, N.right_profiles]
  exact ⟨mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.1 j).1),
    mixedBoundedWProfiles_actual _ _ _ _ _ hL (fun j => (rates.2.1 j).1)⟩

end Hilbert16.RawPackets
