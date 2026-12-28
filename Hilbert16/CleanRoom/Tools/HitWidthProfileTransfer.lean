import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FixedCenterFamily
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The common lower profile at the corrected reference width

The lift reads its controlling width only at the actual completed
reference indices. At those indices a fixed power comparison
transfers every chronological prefix bound and the inverse
neighborhood. The widths elsewhere in the initial chart's index
set do not enter these estimates.
Source: `05-elimination.tex:636–673,891–909,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {D : PrefixData I} {ρ η : ℕ → ℝ} {order N : ℕ}

/-- The selected-hit comparison suffices for the bound used by the
common-domain lift. No off-clock positivity requirement is needed. -/
theorem Controlled.weakenWidth_at_hits (h : L.Controlled D ρ order none)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ C.hitScale η a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 ∧ (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    L.Controlled (D.weakenWidth N) η order none := by
  obtain ⟨hit,prefixes,records,extra,bounds⟩ := h
  exact ⟨hit,prefixes.weakenWidth floor,records,extra,
    bounds.weakenWidth (floor.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)⟩

#print axioms Controlled.weakenWidth_at_hits

end Hilbert16.CleanRoom.Layout
