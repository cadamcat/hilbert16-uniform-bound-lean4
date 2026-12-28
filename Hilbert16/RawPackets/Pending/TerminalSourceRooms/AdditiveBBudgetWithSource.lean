import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBKernelWithSource
/-!
# Residual additive budgets with retained source bounds

The original explicit budget and threshold supply the kernel, certificate,
all room and transfer clauses, and source bounds for that same choice.
Source: 06-additive.tex:62–103,129–170; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PowerAnnuli

/-- The explicit budget-level kernel service retains every original clause
and the strict profile and solution bounds for the returned certificate. -/
theorem exists_additiveB_budget_kernel_with_source :
    ∃ budget thrB : AdditiveBRoomData → ℝ, (∀ D, 0 < budget D) ∧
      ∀ (S : AdditiveBSpec) (thr amp inRad pSlack : ℝ),
        max 1 (thrB (additiveBRoomData S)) < thr → 0 < amp →
        amp ≤ budget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius →
        0 < inRad → inRad ≤ S.stateRadius / 4 → 0 < pSlack → pSlack < S.parameterRadius →
        ∃ (K : ScalarKernel (bDim S)) (C : AdditiveBCertificate K S),
          C.layout = additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension ∧
          C.threshold = thr ∧ C.amplitude = amp ∧ C.inputRadius = inRad ∧
          C.parameterSlack = pSlack ∧
          K.domain = admitBox S.slow.count S.left.count S.right.count S.ordinaryDimension
            thr amp inRad pSlack S.stateCenter S.parameterCenter ∧
          (∀ x ∈ K.domain, ∀ y : ℝ → ℝ,
            y 0 = layState S.slow.count S.left.count S.right.count S.ordinaryDimension x →
            (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t) →
            (∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) →
            K.transfer x = y 1) ∧
          (∀ x ∈ K.domain, deriv (fun y => K.transfer (withStateB S x y))
            (layState S.slow.count S.left.count S.right.count S.ordinaryDimension x) ≠ 0) ∧
          UniformKernelStateRoom K ∧
          AdditiveBSourceRoom C := by
  refine ⟨addBBudget, addBThr, addBBudget_pos, ?_⟩
  intro S thr amp inRad pSlack hthr hamp hampl hin hinl hp hpl
  exact exists_additiveB_kernel_with_source
    (AddBRoom.mk thr amp inRad pSlack hthr hamp hampl hin hinl hp hpl)

end Hilbert16.RawPackets
