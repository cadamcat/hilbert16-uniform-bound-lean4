import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.Kernel
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalSourceRooms.AdditiveBKernelWithSource
/-!
# The residual additive kernel of a spec

The budget and threshold are the explicit `addBBudget`, `addBThr` of the room data;
every room carries the kernel of `AddBRoom.exists_kernel`.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Every residual additive spec has, for every numerical room with amplitude
below an explicit fraction of its radii and threshold above an explicit bound
(both depending only on its room data), an actual scalar kernel on the
admitted box whose residual additive certificate holds literally, with the
additive layout and the given numbers, and whose transfer is the end value of
every solution of the residual additive equation staying in the state disk, with
nonzero derivative in the input state, and a uniform state tube about every passage.
Source: 06-additive.tex:62-103,129-170. -/
theorem exists_addB_kernel :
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
          UniformKernelStateRoom K ∧ (PrimitiveCertificate.additiveB S C).WorkingRoom := by
  refine ⟨addBBudget, addBThr, addBBudget_pos, ?_⟩
  intro S thr amp inRad pSlack hthr hamp hampl hin hinl hp hpl
  let M := AddBRoom.mk thr amp inRad pSlack hthr hamp hampl hin hinl hp hpl
  obtain ⟨K, C, hlayout, hthr', hamp', hin', hp', hdom, htransfer, hderiv, htube, hsource⟩ :=
    Hilbert16.RawPackets.exists_additiveB_kernel_with_source M
  exact ⟨K, C, hlayout, hthr', hamp', hin', hp', hdom, htransfer, hderiv, htube,
    (Hilbert16.RawPackets.additiveB_workingRoom_iff_source C).mpr hsource⟩

end Hilbert16.PowerAnnuli
