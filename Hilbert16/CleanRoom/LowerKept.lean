import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.LowerTransfer
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TransportedBall
/-! # Lower bounds through the interior of a replacement

Before solving a block its stores and coordinate moves take the
new anchors exactly to the old ones. Thus every previously charged
factor keeps its lower estimate on a smaller independent ball.
The exponent of the radius is unchanged.
Source: `05-elimination.tex:264–281,319–332,425–435,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k cnt pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E W : Endpoint source}
  {w : ℕ → ℝ} {free : Fin cnt → Fin E.k} {free' : Fin cnt → Fin W.k}
  {f : Space (E.n + E.k) → ℝ}

theorem LowerIn.kept (low : LowerIn E.anchors.point w pw (frozenSlice free E.anchors.point) B
      (fun _ => f)) {h : E.Earlier W} (kept : E.AnchorsKept W h)
    (same : ∀ j, (free j).val = (free' j).val)
    (room : RoomIn W.anchors.point (w ∘ E.indexAt W h) pw
      (frozenSlice free' W.anchors.point) W.field.core.realDomain)
    (units : ∀ᶠ i in atTop, 0 < (w ∘ E.indexAt W h) i ∧ (w ∘ E.indexAt W h) i ≤ 1) :
    LowerIn W.anchors.point (w ∘ E.indexAt W h) pw (frozenSlice free' W.anchors.point) B
      (fun _ => f ∘ E.inputAt W h) := by
  let z := E.anchors.point ∘ E.indexAt W h
  have maps : MapsRegions W.anchors.point (w ∘ E.indexAt W h) pw
      (frozenSlice free' W.anchors.point) z pw (frozenSlice free z) (fun _ => E.inputAt W h) := by
    refine MapsRegions.of_growDIn (order := 1) le_rfl
      (h.growDIn room (units.mono fun _ hu => ⟨hu.1.le, hu.2⟩) 1) (frozenSlice_convex _ _)
      (kept.mono fun _ hi => ⟨frozenSlice_anchor _ _ _, hi⟩) ?_ le_rfl units
    filter_upwards [kept] with i hi x hx j
    have read := h.maps_frozen same i x hx j
    simpa only [Function.comp_apply, hi, z] using read
  obtain ⟨c, hc, bound⟩ := low
  obtain ⟨d, hd, into⟩ := maps c hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [into, (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually bound]
    with i hi hb x hx
  exact hb _ (hi x hx)

#print axioms LowerIn.kept

end Hilbert16.CleanRoom
