import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.LeftHeights
import Hilbert16.Separation.RateTransport
import Hilbert16.Separation.ReadinessClosure
/-!
Forward stopping columns for the preceding logarithmic coordinate.
A continuous slope stays above its stopping value until the first crossing,
or until a finite reference-value exit. Source: §3, lines 959–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Stop a continuous function at its first crossing of a lower value,
or at the prescribed finite right endpoint. -/
theorem exists_first_stop_on_Icc {f : ℝ → ℝ} {a b μ : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ha : μ < f a) :
    ∃ r ∈ Ioc a b, (∀ u ∈ Ico a r, μ < f u) ∧
      (∀ u ∈ Icc a r, μ ≤ f u) ∧ (f r = μ ∨ r = b) := by
  classical
  let roots := Icc a b ∩ f ⁻¹' {μ}
  have hrootClosed : IsClosed roots :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  by_cases hroots : roots.Nonempty
  · obtain ⟨r, hr, hleast⟩ := (isCompact_Icc.of_isClosed_subset hrootClosed
      (fun _ h => h.1)).exists_isLeast hroots
    have hrEq : f r = μ := hr.2
    have har : a < r := lt_of_le_of_ne hr.1.1 (by
      intro h
      rw [h, hrEq] at ha
      exact lt_irrefl _ ha)
    have hbefore : ∀ u ∈ Ico a r, μ < f u := by
      intro u hu
      by_contra h
      obtain ⟨t, ht, htEq⟩ := intermediate_value_Icc' hu.1
        (hf.mono (Icc_subset_Icc le_rfl (hu.2.le.trans hr.1.2)))
        ⟨le_of_not_gt h, ha.le⟩
      have hrt : r ≤ t := hleast ⟨⟨ht.1, ht.2.trans (hu.2.le.trans hr.1.2)⟩, htEq⟩
      exact (not_lt_of_ge (hrt.trans ht.2)) hu.2
    refine ⟨r, ⟨har, hr.1.2⟩, hbefore, ?_, Or.inl hrEq⟩
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h, hrEq]
    · exact (hbefore u ⟨hu.1, h⟩).le
  · have hbefore : ∀ u ∈ Icc a b, μ < f u := by
      intro u hu
      by_contra h
      obtain ⟨t, ht, htEq⟩ := intermediate_value_Icc' hu.1
        (hf.mono (Icc_subset_Icc le_rfl hu.2)) ⟨le_of_not_gt h, ha.le⟩
      exact hroots ⟨t, ⟨⟨ht.1, ht.2.trans hu.2⟩, htEq⟩⟩
    exact ⟨b, ⟨hab, le_rfl⟩, fun u hu => hbefore u ⟨hu.1, hu.2.le⟩,
      fun u hu => (hbefore u hu).le, Or.inr rfl⟩

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual preceding slope is continuous on the original open real ray.
The positive current rate is the denominator. -/
theorem continuousOn_precedingSlope (geometry : AngularGeometry P)
    (p : Fin m) (hp : 0 < p.val) :
    ContinuousOn (precedingSlope P p hp) (Ioi geometry.commonStart) := by
  apply ((continuous_path_rate P (previousLevel p hp)).continuousOn.sub
    (continuous_path_rate P p).continuousOn).div (continuous_path_rate P p).continuousOn
  intro u hu
  exact (geometry.rates_positive true p u (by rwa [geometry.common_start])).ne'

/-- Divergence of an actual reference logarithm gives an exact finite
reference exit after any point of the original real ray. -/
theorem exists_referenceLog_exit (geometry : AngularGeometry P) (j : Fin m)
    {a X : ℝ} (ha : geometry.commonStart < a) (hX : P.referenceLog j a < X) :
    ∃ b, a < b ∧ P.referenceLog j b = X ∧
      ∀ u ∈ Icc a b, P.referenceLog j u ≤ X := by
  obtain ⟨c, hac, hXc⟩ := ((eventually_gt_atTop a).and
    ((geometry.reference_diverges j).eventually (eventually_ge_atTop X))).exists
  obtain ⟨b, hb, hvalue⟩ := intermediate_value_Icc hac.le
    (P.referenceLog_smooth j).continuous.continuousOn ⟨hX.le, hXc⟩
  have hab : a < b := lt_of_le_of_ne hb.1 (by
    intro h
    rw [h, hvalue] at hX
    exact lt_irrefl _ hX)
  refine ⟨b, hab, hvalue, ?_⟩
  intro u hu
  rw [← hvalue]
  exact (strictMonoOn_referenceLog geometry j).monotoneOn
    (ha.le.trans hu.1) (ha.le.trans hab.le) hu.2

/-- On the actual path, a finite forward column either stops at the first
slope crossing or reaches the exact reference exit. The whole closed
interval retains the slope floor and stays below the exit reference value. -/
theorem exists_forward_preceding_stop (geometry : AngularGeometry P)
    (p : Fin m) (hp : 0 < p.val) {a μ X : ℝ}
    (ha : geometry.commonStart < a) (hμ : μ < precedingSlope P p hp a)
    (hX : P.referenceLog (previousLevel p hp) a < X) :
    ∃ r, a < r ∧
      (∀ u ∈ Icc a r, μ ≤ precedingSlope P p hp u ∧
        P.referenceLog (previousLevel p hp) u ≤ X) ∧
      (precedingSlope P p hp r = μ ∨ P.referenceLog (previousLevel p hp) r = X) := by
  obtain ⟨b, hab, hbX, hreference⟩ := exists_referenceLog_exit geometry
    (previousLevel p hp) ha hX
  have hslope : ContinuousOn (precedingSlope P p hp) (Icc a b) :=
    (continuousOn_precedingSlope geometry p hp).mono (fun _ hu => ha.trans_le hu.1)
  obtain ⟨r, hr, _, hfloor, hexit⟩ := exists_first_stop_on_Icc hab hslope hμ
  refine ⟨r, hr.1, fun u hu => ⟨hfloor u hu,
    hreference u ⟨hu.1, hu.2.trans hr.2⟩⟩, ?_⟩
  rcases hexit with hstop | hright
  · exact Or.inl hstop
  · exact Or.inr (by simpa only [hright] using hbX)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_first_stop_on_Icc
#print axioms Hilbert16.Separation.continuousOn_precedingSlope
#print axioms Hilbert16.Separation.exists_referenceLog_exit
#print axioms Hilbert16.Separation.exists_forward_preceding_stop
