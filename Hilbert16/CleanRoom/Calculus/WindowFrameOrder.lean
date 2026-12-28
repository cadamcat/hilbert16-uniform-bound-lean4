import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Reading finitely many of the matched frame jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R ι} {near : Set (ComplexSpace n)} {J order : ℕ}

/-- The frame service may read fewer matched jets than the later room
comparison. This keeps the original strip, point and start.
Source: `04-calculus.tex:46–77,695–817`. -/
def WindowFrameTrials.weakenOrder (X : WindowFrameTrials C near J A) (le : order ≤ J) :
    WindowFrameTrials C near order A :=
  { X with background_jets := fun i l d low => X.background_jets i l d (low.trans le) }

#print axioms WindowFrameTrials.weakenOrder

end Hilbert16.CleanRoom
