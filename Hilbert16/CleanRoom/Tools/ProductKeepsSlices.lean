import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RootReadingCut
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
/-! # The cut condition for common products preserving source rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : Endpoint source}

/-- A common product preserving preassigned power rooms on any free slice
keeps the fixed-radius room with only the original free inputs held.
Source: 05-elimination.tex:495–506,624–626. -/
theorem selectedCut_keepsSlices_of_rooms {s : ℕ → ℕ} (hs : StrictMono s)
    {O : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots O W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet O W)
    (keep : ∀ {k' : ℕ} (f : Fin k' → Fin E.k) (ρ : ℕ → ℝ) (q : ℕ),
      (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
      RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) E.field.core.realDomain →
      RoomIn E.anchors.point ρ q (frozenSlice f E.anchors.point) (productSet O W))
    (before : E.history.chain.cutsKeepSlices) :
    (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices := by
  obtain ⟨c,hc,room⟩ := E.room_frozen_root before strictMono_id
    (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have old : RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
      E.field.core.realDomain := ⟨c,hc,by simpa only [region, Function.comp_id, one_pow] using room⟩
  exact E.selectedCut_keepsSlices hs cut points before
    ((keep E.oldFree (fun _ => 1) 0 (Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩) old).reindex
      hs.tendsto_atTop)

#print axioms selectedCut_keepsSlices_of_rooms

end Hilbert16.CleanRoom.Endpoint
