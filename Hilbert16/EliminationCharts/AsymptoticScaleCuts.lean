import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.EliminationCharts.BackgroundSaturation
import Hilbert16.FlagSequences.BackgroundEnvelope
/-!
# Height classes and logarithmic cuts under asymptotic equivalence

Positive divergent scales with ratio tending to one have mutual
exponential bounds and asymptotically equal logarithms. Both the height
classes and the dependent/free cuts therefore transport.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences

variable {m k : ℕ} {F : FlagSignature m k}

/-- Asymptotic equality of positive divergent scales gives a one-step
exponential envelope. -/
theorem ratio_one_exponential_envelope {a b : ℕ → ℝ}
    (ha : ∀ q, 0 < a q) (had : Tendsto a atTop atTop)
    (h : Tendsto (fun q => b q / a q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, b q ≤ Real.exp (a q) := by
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_affine_le_exp had 2 0 le_rfl] with q hq he
  have hbound : b q < 2 * a q := (div_lt_iff₀ (ha q)).mp hq
  linarith

/-- Ratio-one changes preserve all height classes, without any assumption
of saturation or selected height comparisons. -/
theorem sameHeight_scale_ratio_one_iff (A B : FlagSequence F)
    (h : ∀ i, Tendsto (fun q => B.scale q i / A.scale q i) atTop (𝓝 1))
    (i j : Fin m) : SameHeight B i j ↔ SameHeight A i j := by
  have hBA (l : Fin m) := ratio_one_exponential_envelope (fun q => A.positive q l)
    (A.diverges l) (h l)
  have hreverse (l : Fin m) : Tendsto (fun q => A.scale q l / B.scale q l)
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using (h l).inv₀ one_ne_zero
  have hAB (l : Fin m) := ratio_one_exponential_envelope (fun q => B.positive q l)
    (B.diverges l) (hreverse l)
  exact ⟨sameHeight_of_mutual_envelopes A B
      (fun l => ⟨1, hAB l⟩) (fun l => ⟨1, hBA l⟩) i j,
    sameHeight_of_mutual_envelopes B A
      (fun l => ⟨1, hBA l⟩) (fun l => ⟨1, hAB l⟩) i j⟩

/-- Asymptotically equal divergent positive scales have asymptotically
equal logarithms. -/
theorem log_ratio_one_of_scale_ratio_one {a b : ℕ → ℝ}
    (ha : ∀ q, 0 < a q) (hb : ∀ q, 0 < b q) (had : Tendsto a atTop atTop)
    (h : Tendsto (fun q => b q / a q) atTop (𝓝 1)) :
    Tendsto (fun q => Real.log (b q) / Real.log (a q)) atTop (𝓝 1) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
  simp only [Real.log_one] at hlog
  have hloga := Real.tendsto_log_atTop.comp had
  have hsmall := hlog.mul (tendsto_inv_atTop_zero.comp hloga)
  have ht : Tendsto (fun q => Real.log (b q / a q) * (Real.log (a q))⁻¹ + 1)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, zero_mul, zero_add] using hsmall.add_const 1
  apply ht.congr' ?_
  filter_upwards [hloga.eventually_gt_atTop 0] with q hq
  change 0 < Real.log (a q) at hq
  rw [Real.log_div (hb q).ne' (ha q).ne']
  field_simp [hq.ne']
  ring

/-- Negligible logarithmic ratios transport between two actual flag
families with asymptotically equal scales. -/
theorem logarithmic_cut_of_scale_ratio_one (A B : FlagSequence F)
    (h : ∀ i, Tendsto (fun q => B.scale q i / A.scale q i) atTop (𝓝 1))
    (i j : Fin m)
    (hcut : Tendsto (fun q => Real.log (A.scale q j) / Real.log (A.scale q i))
      atTop (𝓝 0)) :
    Tendsto (fun q => Real.log (B.scale q j) / Real.log (B.scale q i)) atTop (𝓝 0) := by
  have hlog (l : Fin m) := log_ratio_one_of_scale_ratio_one (fun q => A.positive q l)
    (fun q => B.positive q l) (A.diverges l) (h l)
  have ht := ((hlog j).mul hcut).div (hlog i) one_ne_zero
  simp only [one_mul, zero_div] at ht
  apply ht.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (A.diverges i)).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (A.diverges j)).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (B.diverges i)).eventually_gt_atTop 0] with q hai haj hbi
  change 0 < Real.log (A.scale q i) at hai
  change 0 < Real.log (A.scale q j) at haj
  change 0 < Real.log (B.scale q i) at hbi
  change (Real.log (B.scale q j) / Real.log (A.scale q j) *
    (Real.log (A.scale q j) / Real.log (A.scale q i))) /
    (Real.log (B.scale q i) / Real.log (A.scale q i)) = _
  field_simp [hai.ne', haj.ne', hbi.ne']

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.ratio_one_exponential_envelope
#print axioms Hilbert16.EliminationCharts.sameHeight_scale_ratio_one_iff
#print axioms Hilbert16.EliminationCharts.log_ratio_one_of_scale_ratio_one
#print axioms Hilbert16.EliminationCharts.logarithmic_cut_of_scale_ratio_one
