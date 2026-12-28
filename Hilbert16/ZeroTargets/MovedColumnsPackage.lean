import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.ChildColumns.MovedChildColumns
import Hilbert16.ZeroTargets.MovedChildWindow
import Hilbert16.ZeroTargets.Pending.MovedChildCopyExists
import Hilbert16.ZeroTargets.Pending.MovedColumnsOfCopy
import Hilbert16.ZeroTargets.Pending.MovedWindowChoice
/-!
Zero subtrees: moved left columns of an isolated child, from the child's proxies
and growth, an admissible moved window, the moved copy and its columns.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256.
-/

namespace Hilbert16.ZeroTargets

open Hilbert16.Blueprint

/-- Choose proxies and growth on the child's coupling, a later anchor and backstep
past all their thresholds, copy the coupling there and place its left columns.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256. -/
theorem isolatedChild_movedColumns_proof {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}
    (I : ChildIsolation G c earlier hp) : Nonempty (MovedChildColumns I) := by
  obtain ⟨S⟩ := Blueprint.Packages.separation_source_envelope_proof I.next.coupled
    I.next.control
  obtain ⟨B₀⟩ := coupled_holomorphic_proxies_proof I.next.coupled I.next.control S
  obtain ⟨_, ⟨g₀⟩⟩ := coupled_growth_propagation_proof I.next.coupled I.next.control B₀
  obtain ⟨B, a, hw⟩ := exists_movedChildWindow I B₀ g₀
  -- The safe search starts after the growth backstep inside the new window.
  let d := g₀.backstep
  have he : a + d - (B + d) = a - B := by ring
  have hw' : MovedChildWindow I B₀ g₀ (B + d) (a + d) := {
    backstep_le := hw.backstep_le.trans (le_add_of_nonneg_right g₀.backstep_nonnegative)
    width := hw.width.trans (le_add_of_nonneg_right g₀.backstep_nonnegative)
    anchor_le := by rw [← add_assoc]; exact add_le_add hw.anchor_le le_rfl
    ordinary_start := by rw [he]; exact hw.ordinary_start
    path_start := by rw [he]; exact hw.path_start
    room_start := by rw [he]; exact hw.room_start
    narrowing_start := by rw [he]; exact hw.narrowing_start
    growth_start := by rw [he]; exact hw.growth_start
    ready := by rw [he]; exact hw.ready
    regular := by rw [he]; exact hw.regular
    frontier_clean := by rw [he]; exact hw.frontier_clean }
  exact movedChildColumns_of_copy hw' (exists_movedChildCopy hw').some
    (add_le_add ((le_add_of_nonneg_right zero_le_one).trans hw.width) le_rfl)

end Hilbert16.ZeroTargets
