import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableFlow
set_option autoImplicit false
noncomputable section
namespace Hilbert16.BoxKernels
open Hilbert16.Blueprint

/-- The original independent room has fixed strict profile and state bounds
inside the analytic field box, before any sequence is selected.
Source: 10-terminal.tex:973–991; 07-regular.tex:41–45. -/
theorem StRoom.workingRoom_bounds {S : StableSpec} (M : StRoom S) :
    (PrimitiveCertificate.stable S M.certificate).WorkingRoom :=
  ⟨S.stateRadius / 4, div_pos S.stateRadius_positive (by norm_num),
    by linarith only [S.stateRadius_positive], fun x hx t ht =>
      ((TerminalModels.stableSolution_spec S x (M.domain_sub hx)).2 t ht).2.2⟩

end Hilbert16.BoxKernels
