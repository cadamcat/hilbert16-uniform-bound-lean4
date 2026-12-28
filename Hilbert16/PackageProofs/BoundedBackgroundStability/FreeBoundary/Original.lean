import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
/-! # Original leading logarithms and intermediate height comparisons -/

noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The original exact logarithmic relation has its leading-scale limit.
Source: 02-flags.tex:232–239. -/
theorem original_dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (first : Fin m) (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun q => Real.log (A.scale q i) / A.scale q first)
      atTop (𝓝 (F.coefficient i first)) := by
  have hb := (tendsto_pi_nhds.mp A.background_converges) i
  have hbound : ∃ C : ℝ, ∀ᶠ q in atTop, |A.background q i| ≤ C := by
    refine ⟨|A.backgroundLimit i| + 1, ?_⟩
    exact (hb.abs.eventually (gt_mem_nhds (lt_add_one |A.backgroundLimit i|))).mono
      fun _ h => h.le
  have h := suffix_affine_limit (fun j q => A.scale q j) first (fun q => A.positive q first)
    (A.diverges first) (fun j hj => A.hierarchy first j hj) (F.coefficient i) hbefore
    (fun q => A.background q i) hbound
  apply h.congr' (Eventually.of_forall fun q => ?_)
  rw [A.exact_dependency q i hi]

/-- Original index order gives eventual weak order of scale values.
Source: 02-flags.tex:17–23. -/
theorem original_eventually_le {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (hij : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(A.hierarchy i j hij).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq
    exact ((div_lt_iff₀ (A.positive q i)).mp hq).le.trans_eq (one_mul _)
  · exact Eventually.of_forall fun _ => le_rfl

/-- A leading child and its parent lie in the same original height block.
Source: 02-flags.tex:232–239. -/
theorem dependent_leading_sameHeight {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (first : Fin m) (hafter : i < first) (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    SameHeight A i first := by
  have hlog := (original_dependent_log_limit A i hi first hbefore).eventually
    (gt_mem_nhds (lt_add_one (F.coefficient i first)))
  have hexp : Tendsto (fun q => Real.exp (A.scale q first) / A.scale q first) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (A.diverges first)
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog, hexp.eventually_ge_atTop (F.coefficient i first + 1)] with q hq he
    have hlogbound := (div_lt_iff₀ (A.positive q first)).mp hq
    have hexpbound := (le_div_iff₀ (A.positive q first)).mp he
    change A.scale q i ≤ Real.exp (Real.exp (A.scale q first))
    calc
      A.scale q i = Real.exp (Real.log (A.scale q i)) := (Real.exp_log (A.positive q i)).symm
      _ ≤ Real.exp (Real.exp (A.scale q first)) := Real.exp_le_exp.mpr (by linarith)
  · exact ⟨0, original_eventually_le A hafter.le⟩

/-- Intermediate nodes belong to both adjacent parts of a height block.
Source: 02-flags.tex:63–73,232–239. -/
theorem sameHeight_between {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l)
    (hil : SameHeight A i l) : SameHeight A i j ∧ SameHeight A j l := by
  obtain ⟨N, hN⟩ := hil.1
  constructor
  · constructor
    · refine ⟨N, ?_⟩
      filter_upwards [hN, original_eventually_le A hjl] with q hq hle
      exact hq.trans ((Real.exp_monotone.iterate N) hle)
    · exact ⟨0, original_eventually_le A hij⟩
  · constructor
    · refine ⟨N, ?_⟩
      filter_upwards [hN, original_eventually_le A hij] with q hq hle
      exact hle.trans hq
    · exact ⟨0, original_eventually_le A hjl⟩

end Hilbert16.PackageProofs.BoundedBackgroundStability
