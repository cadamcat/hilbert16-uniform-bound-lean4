import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.Kernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBRoomSource
/-!
# Residual additive kernels with retained source bounds

The original room constructor supplies the kernel and certificate once.
Every numerical and flow clause is retained together with the strict source
bounds for that same kernel and certificate.
Source: 06-additive.tex:62–103,129–170; 10-terminal.tex:973–1029.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

/-- Every residual additive room has an original kernel and certificate with
all room identities, transfer and state-tube properties, and strict bounds on
the full weighted profiles and the same original solution. -/
theorem exists_additiveB_kernel_with_source {S : AdditiveBSpec} (M : AddBRoom S) :
    ∃ (K : ScalarKernel (bDim S)) (C : AdditiveBCertificate K S),
      C.layout = additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension ∧
      C.threshold = M.thr ∧ C.amplitude = M.amp ∧ C.inputRadius = M.inRad ∧
      C.parameterSlack = M.pSlack ∧
      K.domain = M.domain ∧
      (∀ x ∈ K.domain, ∀ y : ℝ → ℝ, y 0 = addBState S x →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula S x t (y t)) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius) →
        K.transfer x = y 1) ∧
      (∀ x ∈ K.domain, deriv (fun y => K.transfer (withStateB S x y)) (addBState S x) ≠ 0) ∧
      UniformKernelStateRoom K ∧
      AdditiveBSourceRoom C := by
  obtain ⟨K, C, hlayout, hthr, hamp, hin, hp, hdomain, htransfer, hderiv, htube⟩ :=
    M.exists_kernel
  exact ⟨K, C, hlayout, hthr, hamp, hin, hp, hdomain, htransfer, hderiv, htube,
    additiveB_source_room_of_room M C hlayout hdomain⟩

end Hilbert16.RawPackets
