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
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RootReadingCut
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
/-! # A cofinal product cut preserves the original free slices

When the cut contains the part of the old real domain inside a fixed ball
about each selected anchor, the old free slice supplies the free factor of
that ball at the anchor's ordinary input.
Source: `05-elimination.tex:233–239,624–626`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}

/-- The selected cut retains the original free slices if it contains a fixed
neighborhood of the selected anchors relative to the old real domain. -/
theorem Endpoint.selectedCut_keepsSlices_of_near {s : ℕ → ℕ} (hs : StrictMono s)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet U W) {ε : ℝ} (hε : 0 < ε)
    (near : ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (s a)) < ε → x ∈ productSet U W)
    (before : E.history.chain.cutsKeepSlices) :
    (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices := by
  obtain ⟨r, hr, room⟩ := E.room_frozen_root before hs
    (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  apply E.selectedCut_keepsSlices hs cut points before
  refine ⟨min r ε, lt_min hr hε, ?_⟩
  filter_upwards [room, near] with a old kept x hx
  have close : dist x (E.anchors.point (s a)) < min r ε := by
    simpa only [Function.comp_apply, pow_zero, mul_one] using (mem_ball.mp hx.1)
  refine kept x (old ⟨mem_ball.mpr ?_, hx.2⟩) (close.trans_le (min_le_right _ _))
  simpa only [Function.comp_apply, pow_one, mul_one] using close.trans_le (min_le_left _ _)

#print axioms Endpoint.selectedCut_keepsSlices_of_near

end Hilbert16.CleanRoom
