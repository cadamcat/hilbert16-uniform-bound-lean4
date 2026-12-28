import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite ordinary jet and complex Taylor controls -/

namespace Hilbert16.Blueprint

/-- The ordinary controls on the actual packet regions and forward range.
Source: 04-calculus.tex:46–57,695–711,780–785. -/
abbrev OrdinaryTaylorControl {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (M : ℕ) :=
  OrdinaryTaylorControlData (fun i => (A.test i).ordinary)
    (fun i sign band => ((A.test i).geometry.room sign band).domain)
    (fun i => (A.test i).workingAnchor - R.backstep) (fun i => (A.test i).path.anchor) M

end Hilbert16.Blueprint
