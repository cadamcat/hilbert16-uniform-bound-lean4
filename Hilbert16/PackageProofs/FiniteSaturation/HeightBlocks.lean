import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteSaturation.LogarithmicCuts
/-! # Finite height blocks in an ordered scale sequence -/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteSaturation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The original nodes in the height block of a reference scale. -/
def heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (reference : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => SameHeight A i reference)

@[simp] theorem mem_heightBlockRoots {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {reference i : Fin m} :
    i ∈ heightBlockRoots A reference ↔ SameHeight A i reference := by
  classical
  simp only [heightBlockRoots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite exponential comparisons compose by adding their heights.
Source: 02-flags.tex:51–71. -/
theorem sameHeight_transitive {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j l : Fin m} (hij : SameHeight A i j)
    (hjl : SameHeight A j l) : SameHeight A i l := by
  constructor
  · obtain ⟨p, hp⟩ := hij.1
    obtain ⟨q, hq⟩ := hjl.1
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)
  · obtain ⟨p, hp⟩ := hjl.2
    obtain ⟨q, hq⟩ := hij.2
    refine ⟨p + q, ?_⟩
    filter_upwards [hp, hq] with t hpt hqt
    rw [Function.iterate_add_apply]
    exact hpt.trans ((Real.exp_monotone.iterate p) hqt)

/-- Later scales are eventually no larger than earlier scales. -/
theorem eventually_scale_le {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (hij : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases lt_or_eq_of_le hij with hij | rfl
  · filter_upwards [(A.hierarchy i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q hq
    simpa only [one_mul] using ((div_lt_iff₀ (A.positive q i)).mp hq).le
  · exact Eventually.of_forall (fun _ => le_rfl)

/-- Every node between two members of a block lies in that block.
Source: 02-flags.tex:63–73. -/
theorem sameHeight_between {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l)
    (hil : SameHeight A i l) : SameHeight A i j ∧ SameHeight A j l := by
  have hijHeight : SameHeight A i j := by
    constructor
    · obtain ⟨N, hN⟩ := hil.1
      refine ⟨N, ?_⟩
      filter_upwards [hN, eventually_scale_le A hjl] with q hq hle
      exact hq.trans ((Real.exp_monotone.iterate N) hle)
    · exact ⟨0, eventually_scale_le A hij⟩
  exact ⟨hijHeight, sameHeight_transitive ⟨hijHeight.2, hijHeight.1⟩ hil⟩

/-- A later distinct block lies strictly after an earlier node.
Source: 02-flags.tex:63–73,132–148. -/
theorem later_height_class {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {p d r : Fin m} (hpd : p < d)
    (hnot : ¬ SameHeight A p d) (hclass : SameHeight A d r) :
    p < r ∧ ¬ SameHeight A p r := by
  constructor
  · by_contra h
    have hrp : r ≤ p := le_of_not_gt h
    exact hnot ((sameHeight_between A hrp hpd.le ⟨hclass.2, hclass.1⟩).2)
  · intro hpr
    exact hnot (sameHeight_transitive hpr ⟨hclass.2, hclass.1⟩)

/-- Smaller scales after a later block remain outside the earlier block.
Source: 02-flags.tex:63–73,132–148. -/
theorem after_later_height_class {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {p d r a : Fin m} (hpd : p < d)
    (hnot : ¬ SameHeight A p d) (hclass : SameHeight A d r) (hra : r < a) :
    p < a ∧ ¬ SameHeight A p a := by
  obtain ⟨hpr, hnpr⟩ := later_height_class A hpd hnot hclass
  refine ⟨hpr.trans hra, ?_⟩
  intro hpa
  exact hnpr ((sameHeight_between A hpr.le hra.le hpa).1)

end Hilbert16.PackageProofs.FiniteSaturation
