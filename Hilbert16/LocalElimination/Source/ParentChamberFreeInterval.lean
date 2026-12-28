import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.LocalElimination.Source.ParentChamberConsecutiveFree
/-! # Forward logarithmic comparison within an interval of free nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Filter Set
open scoped Topology

private theorem free_interval_log_upper {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (j p : Fin m) (order : j ≤ p)
    (free : ∀ d : Fin m, j ≤ d → d ≤ p → d ∈ range F.freeNode) :
    ∃ C : ℝ, ∀ u : ℝ, P.start < u →
      P.referenceLog j u ≤ P.referenceLog p u + C * Real.exp u := by
  have derive : ∀ distance : ℕ, ∀ j : Fin m, j ≤ p → p.val - j.val = distance →
      (∀ d : Fin m, j ≤ d → d ≤ p → d ∈ range F.freeNode) →
        ∃ C : ℝ, ∀ u : ℝ, P.start < u →
          P.referenceLog j u ≤ P.referenceLog p u + C * Real.exp u := by
    intro distance
    induction distance using Nat.strong_induction_on with
    | h distance ih =>
      intro j jp dist interval
      rcases jp.eq_or_lt with eq | lt
      · subst j
        exact ⟨0, fun _ _ => by simp⟩
      · let next : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt lt) p.isLt⟩
        have step : j ≤ next := Nat.le_succ _
        have after : next ≤ p := Nat.succ_le_of_lt lt
        obtain ⟨i, hi⟩ := interval j le_rfl jp
        obtain ⟨l, hl⟩ := interval next step after
        have adjacent : (F.freeNode l).val = (F.freeNode i).val + 1 := by
          simpa only [hi, hl] using (show next.val = j.val + 1 from rfl)
        obtain ⟨C₀, hC₀⟩ := consecutive_free_log_upper P rules i l adjacent
        obtain ⟨C₁, hC₁⟩ := ih (p.val - next.val)
          (by change p.val - (j.val + 1) < distance; omega) next after rfl
            (fun d hd hp => interval d (step.trans hd) hp)
        refine ⟨C₀ + C₁, fun u hu => ?_⟩
        have h₀ := hC₀ u hu
        rw [hi, hl] at h₀
        linarith [hC₁ u hu, add_mul C₀ C₁ (Real.exp u)]
  exact derive _ j order rfl free

private theorem forward_clock_div_scale {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (G : AngularGeometry P) (p : Fin m) :
    Tendsto (fun u => Real.exp u / P.scale p u) atTop (𝓝 0) := by
  have grows : Tendsto (fun t : ℝ => Real.exp t / t) atTop atTop := by
    simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1
  have reciprocal : Tendsto (fun t : ℝ => t / Real.exp t) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp grows
  have clock : Tendsto (fun u : ℝ => Real.exp u / Real.exp (Real.exp u)) atTop (𝓝 0) :=
    reciprocal.comp Real.tendsto_exp_atTop
  have last : p ≤ P.smallestNode := by
    have := p.isLt
    have := P.smallest_last
    exact (show p.val ≤ P.smallestNode.val by omega)
  have earlier : ∀ᶠ u in atTop, P.referenceLog P.smallestNode u ≤ P.referenceLog p u := by
    rcases last.eq_or_lt with eq | lt
    · subst p
      exact Eventually.of_forall fun _ => le_rfl
    · filter_upwards [(G.gap_diverges p P.smallestNode lt).eventually_ge_atTop 0] with u hu
      exact sub_nonneg.mp hu
  apply squeeze_zero' (Eventually.of_forall fun u => div_nonneg (Real.exp_pos u).le (Real.exp_pos _).le)
    ?_ clock
  filter_upwards [earlier, eventually_gt_atTop P.start] with u hu hstart
  have lower : Real.exp (Real.exp u) ≤ P.scale p u := by
    rw [← P.smallest_log u hstart]
    exact Real.exp_le_exp.mpr hu
  exact div_le_div_of_nonneg_left (Real.exp_pos u).le (Real.exp_pos _) lower

/-- The logarithm at the beginning of a free interval is negligible
relative to the actual last scale of that interval. The estimate
applies to the continued free logarithms of the test.
Source: 02-flags.tex:288–336,389–392. -/
theorem free_interval_log_ratio {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) (G : AngularGeometry P)
    (j p : Fin m) (order : j ≤ p)
    (free : ∀ d : Fin m, j ≤ d → d ≤ p → d ∈ range F.freeNode) :
    Tendsto (fun u => P.referenceLog j u / P.scale p u) atTop (𝓝 0) := by
  obtain ⟨C, bound⟩ := free_interval_log_upper P rules j p order free
  have divergence : Tendsto (P.scale p) atTop atTop :=
    Real.tendsto_exp_atTop.comp (G.reference_diverges p)
  have logSmall : Tendsto (fun u => P.referenceLog p u / P.scale p u) atTop (𝓝 0) := by
    apply (Hilbert16.FlagSequences.divergent_log_div_self divergence).congr
    intro u
    rw [FreePath.scale, Real.log_exp]
  have right : Tendsto (fun u => P.referenceLog p u / P.scale p u + C * (Real.exp u / P.scale p u))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (logSmall.add ((forward_clock_div_scale P G p).const_mul C))
  refine squeeze_zero' ?_ ?_ right
  · filter_upwards [(G.reference_diverges j).eventually_ge_atTop 0] with u hu
    exact div_nonneg hu (Real.exp_pos _).le
  · filter_upwards [eventually_gt_atTop P.start] with u hu
    have h := (div_le_div_iff_of_pos_right (Real.exp_pos (P.referenceLog p u))).mpr (bound u hu)
    change P.referenceLog j u / P.scale p u ≤
      (P.referenceLog p u + C * Real.exp u) / P.scale p u at h
    simpa only [add_div, mul_div_assoc] using h

#print axioms free_interval_log_ratio

end Hilbert16.LocalElimination
