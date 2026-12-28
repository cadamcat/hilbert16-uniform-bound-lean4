import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Exact geometry of strips with small jets on anchor windows

The ordinary strip stays fixed when its tests are restricted to later
cuts, and its jet estimates are needed on fixed windows about the
unchanged path anchors.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:91–112,142–147`;
`04-calculus.tex:46–77,695–817`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {R W : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
  {O : StripTests n b ι} {box : Set (ComplexSpace n)}

/-- The same strip data serve a family of selected members. -/
theorem WindowTrackedPath.reindex (T : WindowTrackedPath V near A O box) (index : κ → ι) :
    WindowTrackedPath V near (A.reindex index) (O.reindex index) box :=
  { T.toWindowTrackedPathRays.reindex index with explicit := fun i => T.explicit (index i) }

#print axioms WindowTrackedPath.reindex

end Hilbert16.CleanRoom.JointGrowth
