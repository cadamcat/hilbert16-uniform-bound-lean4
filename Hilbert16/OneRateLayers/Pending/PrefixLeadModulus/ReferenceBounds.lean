import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.DerivativeBudget
import Hilbert16.Separation.LeadingRates
/-! # Real value and derivative bounds for a leading dependency -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Fixed logarithmic gaps suppress both the real row tail and its
scale-rate tail. A speed floor pays the bounded background derivative. -/
theorem reference_row_bounds (T : ControlledPacketTests F b R ι)
    (t : ι) (r s : Fin m) (hr : r ∉ Set.range F.freeNode)
    (ha : 0 < F.coefficient r s) (hzero : ∀ l, l < s → F.coefficient r l = 0)
    {u τ : ℝ} (hu : (T.test t).geometry.commonStart < u) (hτ : 0 < τ)
    (hsmall : τ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r s / 4)
    (hgap : ∀ l, s < l → -Real.log τ ≤
      (T.test t).path.referenceLog s u - (T.test t).path.referenceLog l u)
    (hfloor : T.commonBound ≤ F.coefficient r s / 4 *
      ((T.test t).path.scale s u * (T.test t).path.rate s u)) :
    F.coefficient r s / 2 * (T.test t).path.scale s u - T.commonBound ≤
        (T.test t).path.referenceLog r u ∧
      (T.test t).path.referenceLog r u ≤
        2 * F.coefficient r s * (T.test t).path.scale s u + T.commonBound ∧
      (∑ l, |F.coefficient r l| * (T.test t).path.scale l u * (T.test t).path.rate l u) ≤
        6 * (T.test t).path.rate r u := by
  let P := (T.test t).path
  let G := (T.test t).geometry
  let a := F.coefficient r s
  let S := ∑ l, |F.coefficient r l|
  have hscale : ∀ l, 0 < P.scale l u := fun l => Real.exp_pos _
  have hratio : ∀ l, s < l → P.scale l u ≤ τ * P.scale s u := by
    intro l hsl
    calc P.scale l u ≤ Real.exp (Real.log τ + P.referenceLog s u) :=
          Real.exp_le_exp.mpr (by have := hgap l hsl; linarith)
      _ = τ * P.scale s u := by rw [Real.exp_add, Real.exp_log hτ]; rfl
  have htail := abs_affine_sum_sub_le_tail (F.coefficient r) (fun l => P.scale l u)
    s hτ.le hzero (fun l => (hscale l).le) hratio
  have htail' : |(∑ l, F.coefficient r l * P.scale l u) - a * P.scale s u| ≤
      a / 4 * P.scale s u :=
    htail.trans (mul_le_mul_of_nonneg_right hsmall (hscale s).le)
  have href : (T.backgroundControl t true s r).reference =
      fun v => (P.referenceBackground v r : ℂ) := by
    funext v
    exact T.background_reference t true s r v
  have hbg : |P.referenceBackground u r| ≤ T.commonBound := by
    have h := controlled_background_reference_jet_bound T t true s r (a := 0) (by omega) hu
    rw [href] at h
    simpa only [realJet, Function.iterate_zero, id_eq, Complex.norm_real, Real.norm_eq_abs] using h
  have hreal := P.dependent_agreement r u (G.path_start.trans_lt hu) hr
  change P.referenceLog r u = (∑ l, F.coefficient r l * P.scale l u) +
    P.referenceBackground u r at hreal
  have htailLower := (abs_le.mp htail').1
  have htailUpper := (abs_le.mp htail').2
  have hbgLower := (abs_le.mp hbg).1
  have hbgUpper := (abs_le.mp hbg).2
  have hnonneg : 0 ≤ a * P.scale s u := mul_nonneg ha.le (hscale s).le
  refine ⟨?_, ?_, ?_⟩
  · change a / 2 * P.scale s u - T.commonBound ≤ _
    linarith
  · change _ ≤ 2 * a * P.scale s u + T.commonBound
    linarith
  · have hrateApprox := abs_path_rate_sub_leading_le (A := T) hu hr hτ hzero hgap
    have htotal := abs_coefficient_scale_rate_sum_le_leading (A := T) hu hτ ha hzero
      (by linarith) hgap
    have hX : 0 ≤ P.scale s u * P.rate s u :=
      mul_nonneg (hscale s).le (G.rates_positive true s u (by rwa [G.common_start])).le
    have htailRate := mul_le_mul_of_nonneg_right hsmall hX
    have hrateLower := (abs_le.mp hrateApprox).1
    dsimp only [a, S, P, G] at hX htailRate hnonneg ⊢
    nlinarith

end Hilbert16.OneRateLayers.PrefixLeadModulus
