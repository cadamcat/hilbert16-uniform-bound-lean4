import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FringeSine
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalScale
import Hilbert16.Separation.GoodPhase
/-! # A definite decrease along an outward room segment -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

/-- A uniform negative derivative gives an endpoint decrease without an integral. -/
theorem decrease_of_hasDerivAt {f f' : ℝ → ℝ} {a b D : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc a b, f' t ≤ -D) :
    D * (b - a) ≤ f a - f b := by
  rcases eq_or_lt_of_le hab with hab | hab
  · simp [hab]
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hmul : f' t * (b - a) = f b - f a :=
    (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
  have hpaid := mul_le_mul_of_nonneg_right (hbound t ⟨ht.1.le, ht.2.le⟩)
    (sub_nonneg.mpr hab.le)
  nlinarith

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Above the inner good-collar edge, the owning scale decreases on every outward segment
that remains inside the original room. -/
theorem owning_scale_vertical_decrease (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, atHeight sign u t ∈ (G.room sign j).domain)
    (hheight : (G.room sign j).good u - (G.room sign j).collarWidth u < a)
    (he : G.error.value u ≤ 1 / 10)
    (herr : G.error.value u * G.constant ≤ 1 / 100)
    (heps : G.epsilon j / P.rate j u ≤ 1 / 10) :
    (1 / 4 * Real.exp (P.referenceLog j u) * P.rate j u) * (b - a) ≤
      ((G.determination sign j).scale j (atHeight sign u a)).re -
        ((G.determination sign j).scale j (atHeight sign u b)).re := by
  apply decrease_of_hasDerivAt hab
    (fun t ht => scale_re_hasDerivAt G (hseg t ht))
  intro t ht
  have hsin := owning_sine_ge_half G (hseg t ht) (hheight.trans_le ht.1) he herr heps
  simpa only [neg_mul] using owning_verticalScaleDerivative_le G (hseg t ht) he hsin

/-- Each fringe point has an outward segment of any length at most its side width, on which
the leading real scale loses a fixed fraction of reference scale times angular distance. -/
theorem owning_scale_outward_decrease (G : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (G.room sign j).fringe) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ≤ (G.room sign j).sideWidth z.re)
    (he : G.error.value z.re ≤ 1 / 10)
    (herr : G.error.value z.re * G.constant ≤ 1 / 100)
    (heps : G.epsilon j / P.rate j z.re ≤ 1 / 10) :
    (1 / 4 * Real.exp (P.referenceLog j z.re) * P.rate j z.re) * w ≤
      ((G.determination sign j).scale j z).re -
        ((G.determination sign j).scale j
          (atHeight sign z.re (signedHeight sign z + w))).re := by
  have h := owning_scale_vertical_decrease G (le_add_of_nonneg_right hw0)
    (outward_segment_in_room _ hz hw) hz.2.1 he herr heps
  simpa only [add_sub_cancel_left, atHeight_signedHeight] using h

end Hilbert16.MixedLayers.ChargeLeadTransition
