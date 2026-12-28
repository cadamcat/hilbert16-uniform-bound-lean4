import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Root
/-! # Frozen points for any choice of free inputs

The input map at an earlier prefix keeps every free input, so for any
choice of free inputs, frozen at the anchor's values, it carries the
frozen points of the later chart to the frozen points of the earlier
one whenever it keeps the anchors. Source: `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

variable {D E : Endpoint source}

theorem frozen_into_of (h : D.Earlier E) (kept : D.AnchorsKept E h) {k' : ℕ}
    (free : Fin k' → Fin D.k) (free' : Fin k' → Fin E.k)
    (same : ∀ j, (free' j).val = (free j).val) :
    ∀ᶠ i in atTop, ∀ x ∈ frozenSlice free' E.anchors.point i,
      D.inputAt E h x ∈ frozenSlice free D.anchors.point (D.indexAt E h i) := by
  obtain ⟨hk, keep⟩ := inputAt_free h
  have back : ∀ j, free j = Fin.cast hk.symm (free' j) := fun j => Fin.ext (same j).symm
  filter_upwards [kept] with i hi x hx j
  show D.inputAt E h x (Fin.natAdd D.n (free j)) =
    D.anchors.point (D.indexAt E h i) (Fin.natAdd D.n (free j))
  rw [← hi, back j, keep, keep]
  exact hx j

end Endpoint

#print axioms Endpoint.frozen_into_of

end Hilbert16.CleanRoom
