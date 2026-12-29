import Hilbert16.Blueprint.PacketTests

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

end Hilbert16.Blueprint
