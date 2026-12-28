import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
/-! # Compact ordinary arguments of original independent terminal kernels -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- Erasing just the two clocks leaves a tuple in a fixed compact set.
Every input, profile and ordinary parameter is retained, including the
independent coefficient copies. The bounds are those of the actual
certificate. Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778. -/
theorem primitive_withoutClocks_compact {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) :
    ∃ B : Set (Space a), IsCompact B ∧
      ∀ x ∈ K.domain, model.withoutClocks x ∈ B := by
  cases model with
  | additiveA S C =>
      let B : Set (AdditiveAArguments S.slow.count S.ordinaryDimension) :=
        {0} ×ˢ ({0} ×ˢ (closedBall 0 C.amplitude ×ˢ
          (closedBall 0 C.amplitude ×ˢ
            (closedBall 0 C.amplitude ×ˢ closedBall S.parameterCenter C.parameterSlack))))
      have hc : IsCompact B := isCompact_singleton.prod (isCompact_singleton.prod
        ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))
      refine ⟨C.layout.symm '' B, hc.image C.layout.symm.continuous, ?_⟩
      intro x hx
      have h := (C.admitted x).mp hx
      refine ⟨(0, 0, (C.layout x).2.2), ?_, rfl⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [mem_closedBall, Real.dist_eq, sub_zero] using h.2.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.1.le
      · simpa [mem_closedBall, Real.dist_eq, sub_zero] using h.2.2.2.2.1.le
      · simpa [mem_closedBall, dist_eq_norm] using h.2.2.2.2.2.le
  | additiveB S C =>
      let B : Set (AdditiveBArguments S.slow.count S.left.count S.right.count S.ordinaryDimension) :=
        {0} ×ˢ ({0} ×ˢ (closedBall 0 C.amplitude ×ˢ (closedBall 0 C.amplitude ×ˢ
          (closedBall 0 C.amplitude ×ˢ (closedBall 0 C.amplitude ×ˢ
            (closedBall S.stateCenter C.inputRadius ×ˢ
              closedBall S.parameterCenter C.parameterSlack))))))
      have hc : IsCompact B := isCompact_singleton.prod (isCompact_singleton.prod
        ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
            ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))))
      refine ⟨C.layout.symm '' B, hc.image C.layout.symm.continuous, ?_⟩
      intro x hx
      have h := (C.admitted x).mp hx
      refine ⟨(0, 0, (C.layout x).2.2), ?_, rfl⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [mem_closedBall, Real.dist_eq, sub_zero] using h.2.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.2.2.1.le
      · simpa [mem_closedBall, Real.dist_eq] using h.2.2.2.2.2.2.1.le
      · simpa [mem_closedBall, dist_eq_norm] using h.2.2.2.2.2.2.2.le
  | layer S C =>
      let B : Set (LayerArguments S.left.count S.right.count S.ordinaryDimension) :=
        {0} ×ˢ (closedBall 0 C.amplitude ×ˢ (closedBall 0 C.amplitude ×ˢ
          (closedBall S.base.stateCenter C.inputRadius ×ˢ
            closedBall S.base.parameterCenter C.parameterSlack)))
      have hc : IsCompact B := isCompact_singleton.prod ((isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
      refine ⟨C.layout.symm '' B, hc.image C.layout.symm.continuous, ?_⟩
      intro x hx
      have h := (C.admitted x).mp hx
      refine ⟨(0, (C.layout x).2), ?_, rfl⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simpa [mem_closedBall, dist_zero_right] using h.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.1.le
      · simpa [mem_closedBall, Real.dist_eq] using h.2.2.2.1.le
      · simpa [mem_closedBall, dist_eq_norm] using h.2.2.2.2.le
  | stable S C =>
      let B : Set (StableArguments S.ordinaryDimension) :=
        {0} ×ˢ (closedBall 0 C.amplitude ×ˢ closedBall S.parameterCenter C.parameterSlack)
      have hc : IsCompact B := isCompact_singleton.prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      refine ⟨C.layout.symm '' B, hc.image C.layout.symm.continuous, ?_⟩
      intro x hx
      have h := (C.admitted x).mp hx
      refine ⟨(0, (C.layout x).2), ?_, rfl⟩
      refine ⟨rfl, ?_, ?_⟩
      · simpa [mem_closedBall, Real.dist_eq, sub_zero] using h.2.1.le
      · simpa [mem_closedBall, dist_eq_norm] using h.2.2.le
  | mixed S C =>
      let B : Set (MixedArguments S.left.count S.right.count S.ordinaryDimension) :=
        {0} ×ˢ ({0} ×ˢ (closedBall 0 C.amplitude ×ˢ (closedBall 0 C.amplitude ×ˢ
          (closedBall S.stateCenter C.inputRadius ×ˢ
            closedBall S.parameterCenter C.parameterSlack))))
      have hc : IsCompact B := isCompact_singleton.prod (isCompact_singleton.prod
        ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))
      refine ⟨C.layout.symm '' B, hc.image C.layout.symm.continuous, ?_⟩
      intro x hx
      have h := (C.admitted x).mp hx
      refine ⟨(0, 0, (C.layout x).2.2), ?_, rfl⟩
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.2.2.2.2.1.le
      · simpa [mem_closedBall, dist_zero_right] using h.2.2.2.2.2.2.2.2.1.le
      · simpa [mem_closedBall, Real.dist_eq] using h.2.2.2.2.2.2.2.2.2.1.le
      · simpa [mem_closedBall, dist_eq_norm] using h.2.2.2.2.2.2.2.2.2.2.le

end Hilbert16.RawPackets
