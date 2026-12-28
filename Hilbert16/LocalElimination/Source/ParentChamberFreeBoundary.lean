import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.BackgroundTail
/-! # Free intervals before a dependent leading child -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.FlagSequences Filter Set
open scoped Topology

private theorem scale_eventually_le {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i j : Fin m} (order : i ≤ j) :
    ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  rcases order.eq_or_lt with eq | lt
  · subst j
    exact Eventually.of_forall fun _ => le_rfl
  · filter_upwards [(A.hierarchy i j lt).eventually (gt_mem_nhds zero_lt_one)] with q hq
    have bound := (div_lt_iff₀ (A.positive q i)).mp hq
    simpa only [one_mul] using bound.le

private theorem scale_le_two_exp_of_leading {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {i p : Fin m} (dep : i ∉ range F.freeNode)
    (before : ∀ l, l < p → F.coefficient i l = 0) :
    ∀ᶠ q in atTop, A.scale q i ≤ (Real.exp^[2]) (A.scale q p) := by
  have bounded := (original_dependent_log_limit A i dep p before).eventually
    (gt_mem_nhds (show F.coefficient i p < F.coefficient i p + 1 by linarith))
  have expRatio : Tendsto (fun q => Real.exp (A.scale q p) / A.scale q p) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp (A.diverges p)
  filter_upwards [bounded, expRatio.eventually_ge_atTop (F.coefficient i p + 1)] with q hi hp
  have lt := hi.trans_le hp
  have leLog : Real.log (A.scale q i) ≤ Real.exp (A.scale q p) :=
    ((div_lt_div_iff_of_pos_right (A.positive q p)).mp lt).le
  rw [← Real.exp_log (A.positive q i)]
  exact Real.exp_le_exp.mpr leLog

/-- If a dependent node has a leading child beyond a later free node,
every node between that free node and the child is free. In a saturated
flag a dependent node later than the free node cannot have its height.
Source: 02-flags.tex:17–23,51–71,223–247. -/
theorem leadingChild_free_interval {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (saturated : Saturated A)
    {i j p d : Fin m} (dep : i ∉ range F.freeNode) (free : j ∈ range F.freeNode)
    (before : ∀ l, l < p → F.coefficient i l = 0)
    (ij : i < j) (jd : j ≤ d) (dp : d ≤ p) :
    d ∈ range F.freeNode := by
  by_contra hd
  have jd' : j < d := lt_of_le_of_ne jd (fun eq => hd (eq ▸ free))
  have same : SameHeight A d j := by
    refine ⟨⟨0, scale_eventually_le A jd⟩, ⟨2, ?_⟩⟩
    filter_upwards [scale_eventually_le A ij.le, scale_le_two_exp_of_leading A dep before,
      scale_eventually_le A dp] with q ji ip pd
    apply (ji.trans ip).trans
    exact (Real.exp_monotone.iterate 2) pd
  exact (lt_asymm jd' (saturated.2 d j hd free same).1)

#print axioms leadingChild_free_interval

end Hilbert16.LocalElimination
