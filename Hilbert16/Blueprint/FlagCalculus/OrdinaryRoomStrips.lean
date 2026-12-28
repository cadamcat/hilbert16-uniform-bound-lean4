import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

/-- The existing ordinary domain contains a strip from the angular start,
and every room fits its width. Source: 03-separation.tex:78–112;
04-calculus.tex:34–77,745–786. -/
structure OrdinaryRoomStripData {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R) where
  /-- The effective strip uses the unchanged ordinary domain, from the prescribed backstep before
  the working anchor on.
  Source: 03-separation.tex:78–112;04-calculus.tex:40–77. -/
  forward : ∀ z : ℂ, T.geometry.commonStart < z.re → T.workingAnchor - R.backstep ≤ z.re →
    |z.im| < T.ordinary.halfWidth → z ∈ T.ordinary.domain
  /-- Each original angular room lies within that strip's width.
  Source: 04-calculus.tex:46–77,745–786. -/
  width : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
    |z.im| < T.ordinary.halfWidth

/-- Read the strip data of one selected member.
Source: 04-calculus.tex:46–77. -/
def ControlledPacketTests.ordinaryRoomStripData {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) : OrdinaryRoomStripData (A.test i) where
  forward := A.ordinary_forward_strip i
  width := A.ordinary_room_width i

/-- A view changes the start metadata and keeps all functions and room data.
Source: 03-separation.tex:78–112;04-calculus.tex:46–77,745–786. -/
structure PacketOrdinaryRoomView {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} (T : PacketTest F n b R) where
  /-- The request is unchanged. Source: 04-calculus.tex:46–77. -/
  test : PacketTest F n b R
  /-- The selected free path is unchanged. Source: 03-separation.tex:106–112. -/
  path : test.path = T.path
  /-- The angular geometry is unchanged. Source: 04-calculus.tex:46–77. -/
  geometry : HEq test.geometry T.geometry
  /-- The working anchor is unchanged. Source: 04-calculus.tex:46–77. -/
  workingAnchor : test.workingAnchor = T.workingAnchor
  /-- The actual complex domain is unchanged. Source: 04-calculus.tex:745–786. -/
  ordinary_domain : test.ordinary.domain = T.ordinary.domain
  /-- The actual complex function is unchanged. Source: 04-calculus.tex:751–786. -/
  ordinary_value : test.ordinary.value = T.ordinary.value
  /-- The global real reference is unchanged. Source: 04-calculus.tex:751–786. -/
  ordinary_reference : test.ordinary.real_reference = T.ordinary.real_reference
  /-- The effective width is unchanged. Source: 04-calculus.tex:745–750. -/
  ordinary_width : test.ordinary.halfWidth = T.ordinary.halfWidth
  /-- The independent input is unchanged.
  Source: 03-separation.tex:106–112;04-calculus.tex:46–77. -/
  input : test.input = T.input
  /-- The metadata starts early enough for all original rooms.
  Source: 03-separation.tex:78–112;04-calculus.tex:46–77. -/
  ordinary_start : test.ordinary.start = min T.ordinary.start T.geometry.commonStart
  /-- The point gates of the ordinary strip hold on every original room.
  Source: 03-separation.tex:78–112;04-calculus.tex:46–77. -/
  ordinary_strip : ∀ sign j z, z ∈ (test.geometry.room sign j).domain →
    test.ordinary.start < z.re ∧ |z.im| < test.ordinary.halfWidth

end Hilbert16.Blueprint
