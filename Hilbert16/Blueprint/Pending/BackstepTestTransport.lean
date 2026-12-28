import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
namespace Hilbert16.Blueprint

/-- Change only the request backstep, retaining the exact working anchor,
functions and geometry. The common start must be the new cut. Use the supplied ordinary margin
and the supplied ordinary range from the new cut; path_start gives path_backstep. All other request fields
are definitionally unchanged, so the record is copied fieldwise.
Source: 03-separation.tex:91–112,1335–1374. -/
theorem PacketTest.enlarge_backstep_preserving_anchor
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (backstep : ℝ) (hle : R.backstep ≤ backstep)
    (hordinary : T.ordinary.start ≤ T.workingAnchor - backstep)
    (hgeometry : T.geometry.commonStart = T.workingAnchor - backstep)
    (hrange : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      T.workingAnchor - backstep ≤ z.re →
      z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ R.ordinary.larger) :
    ∃ T' : PacketTest F n b
      ({R with
        backstep := backstep
        backstep_positive := R.backstep_positive.trans_le hle}),
      SamePacketPath T T' ∧ T'.workingAnchor = T.workingAnchor ∧
      T'.path = T.path ∧ T'.ordinary = T.ordinary ∧ HEq T'.geometry T.geometry := by
  have hpath_backstep : T.path.start ≤ T.workingAnchor - backstep :=
    T.geometry.path_start.trans hgeometry.le
  let T' : PacketTest F n b
      ({R with
        backstep := backstep
        backstep_positive := R.backstep_positive.trans_le hle}) :=
    { path := T.path
      ordinary := T.ordinary
      workingAnchor := T.workingAnchor
      working_anchor_after_tuning := T.working_anchor_after_tuning
      geometry := T.geometry
      geometry_order := T.geometry_order
      side_weight_guard := T.side_weight_guard
      join_epsilon_guard := T.join_epsilon_guard
      full_ordinary_range := hrange
      backstep_room := hordinary
      path_backstep := hpath_backstep
      geometry_backstep := hgeometry }
  exact ⟨T', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, HEq.rfl⟩

end Hilbert16.Blueprint
