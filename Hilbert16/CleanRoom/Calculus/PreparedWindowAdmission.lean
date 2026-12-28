import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedWindowGeometry
import Hilbert16.CleanRoom.Calculus.PreparedWindowTracking
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Tracking a bounded family from its finite Taylor control -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {R : PacketRequest m n k b} {ι : Type}

/-- Retain the native bounded strip and its anchor-window jet
control for the later ray service. -/
theorem WindowTrackedFamily.trackedWindow {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (held : WindowTrackedFamily V near growth A E) :
    ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)), WindowTrackedPath V near A O box := by
  obtain ⟨O, box, whole, refs, compact, inside, range, ordinary, started, slow⟩ := held.strips
  exact ⟨O, box, ⟨⟨whole, refs, compact, inside, range, slow, ordinary, started⟩, held.explicit⟩⟩

#print axioms WindowTrackedFamily.trackedWindow

end Hilbert16.CleanRoom.JointGrowth
