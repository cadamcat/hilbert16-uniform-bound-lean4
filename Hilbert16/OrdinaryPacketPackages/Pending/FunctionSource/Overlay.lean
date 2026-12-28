import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Evaluate
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.JetBounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Function evaluations and their uniform jet bounds on overlay tests -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

abbrev Input.overlayEvaluation (A : Input n b) (P : RealPacketField Tag F n b)
    {R O : PacketRequest m n k b} (hPO : (A.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T) :=
  preparedOverlayEvaluation A.prepare A.refines (A.evaluateOn P) hPO E

abbrev Input.overlayFamily (A : Input n b) {ι : Type} {R O : PacketRequest m n k b}
    (hPO : (A.prepare R).Refines O) (B : ControlledPacketTests F b O ι) :
    ControlledPacketTests F b (R.overlay O) ι :=
  B.weaken (PacketRequest.overlay_refines_right ((A.refines R).trans hPO)) rfl

/-- One bound serves every prefix and every requested word on the fixed
compact argument ball. -/
def Input.jetBound (A : Input n b) (m : ℕ)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) : ℝ :=
  (A.raw_jets_bounded (m := m) (isCompact_closedBall _ _) A.closedBall_subset words).choose

theorem Input.jetBound_one_le (A : Input n b) (m : ℕ)
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) : 1 ≤ A.jetBound m words :=
  (A.raw_jets_bounded (m := m) (isCompact_closedBall _ _) A.closedBall_subset words).choose_spec.1

theorem Input.raw_jet_le (A : Input n b) (P : RealPacketField Tag F n b)
    {R O : PacketRequest m n k b} (hPO : (A.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T)
    (words : Finset (List (ComplexDerivativeSlot (n + k))))
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ words) (roomSign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room roomSign j).domain) :
    ‖((A.overlayEvaluation P hPO E).raw sign α).jet word z‖ ≤ A.jetBound m words := by
  change ‖complexIndependentJet word (A.rawValue k α) (T.input z)‖ ≤ A.jetBound m words
  apply (A.raw_jets_bounded (m := m) (isCompact_closedBall _ _) A.closedBall_subset words).choose_spec.2
    α word hw
  simpa only [PacketTest.input, Fin.append_left] using
    A.input_mem_closedBall hPO T roomSign j z hz

def Input.growthConst (A : Input n b) (L : PacketRequest m n k b) : ℝ :=
  Real.log (A.jetBound m L.derivatives)

theorem Input.growthConst_nonneg (A : Input n b) (L : PacketRequest m n k b) :
    0 ≤ A.growthConst L := Real.log_nonneg (A.jetBound_one_le m L.derivatives)

theorem Input.raw_log_le (A : Input n b) (P : RealPacketField Tag F n b)
    {R O : PacketRequest m n k b} (hPO : (A.prepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T) (L : PacketRequest m n k b)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ L.derivatives) (roomSign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room roomSign j).domain) :
    logPlusNorm (((A.overlayEvaluation P hPO E).raw sign α).jet word z) ≤ A.growthConst L := by
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  exact max_le (A.jetBound_one_le m L.derivatives)
    (A.raw_jet_le P hPO E L.derivatives sign α word hw roomSign j z hz)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
