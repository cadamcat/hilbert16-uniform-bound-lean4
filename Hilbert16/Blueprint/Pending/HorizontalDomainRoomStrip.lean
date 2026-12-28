import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

/-- A full horizontal domain supplies the forward strip independently of
start metadata. Room heights follow from full_ordinary_range and the same
domain equation, with the original metadata width.
Source: 03-separation.tex:78–112;04-calculus.tex:46–77,745–786. -/
theorem PacketTest.horizontalDomain_roomStrip {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (w : ℝ) (domain : T.ordinary.domain = {z | |z.im| < w})
    (width : T.ordinary.halfWidth = w) : OrdinaryRoomStripData T := by
  refine ⟨fun z _ _ hz => ?_, fun sign j z hz => ?_⟩
  · rw [domain]
    dsimp
    rwa [← width]
  · have hdom := (T.room_ordinary_range hz).1
    rw [domain] at hdom
    dsimp at hdom
    rwa [width]

end Hilbert16.Blueprint
