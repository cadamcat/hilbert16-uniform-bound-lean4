import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TransportedBall
/-! # The common ordinary readings through commuting changes

When the step maps commute with the common projection, pull the earlier
comparison back along the lifted input map. Its derivatives cost no
powers. This applies to stores, selections, and the affine and passive
changes that keep their lifted anchors.
Source: `05-elimination.tex:254–269,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InputsNear

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J U W U' W' : Endpoint source}
  {old : J.Earlier U} {new : I.Earlier W} {p : CommonInputs U W e}
  {proj : CommonInputs J I 1} {free : Fin k' → Fin W.k} {ρ : ℕ → ℝ} {pw budget : ℕ}

theorem commute (prior : InputsNear old new p proj free ρ pw (budget + 1))
    (hU : U.Earlier U') (hW : W.Earlier W') (after : CommonInputs U' W' e)
    (commute : ∀ x, p.project (W.inputAt W' hW x) = U.inputAt U' hU (after.project x))
    (kept : W.AnchorsKept W' hW) (free' : Fin k' → Fin W'.k)
    (same : ∀ j, (free j).val = (free' j).val)
    (unit₀ : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt W new) i ∧ (ρ ∘ I.indexAt W new) i ≤ 1)
    (room : RoomIn W'.anchors.point (ρ ∘ I.indexAt W' (new.trans hW)) pw
      (frozenSlice free' W'.anchors.point) W'.field.core.realDomain) :
    InputsNear (old.trans hU) (new.trans hW) after proj free' ρ pw budget := by
  let s := W.indexAt W' hW
  have unit₁ := (Endpoint.indexAt_strictMono hW).tendsto_atTop.eventually unit₀
  have into : ∀ᶠ i in atTop, ∀ x ∈ frozenSlice free' W'.anchors.point i,
      W.inputAt W' hW x ∈ frozenSlice free W.anchors.point (s i) := by
    filter_upwards [kept] with i hi x hx j
    have e := hW.maps_frozen same i x hx j
    rw [Function.comp_apply, hi] at e
    exact e
  rw [Endpoint.indexAt_trans new hW] at room
  intro o a le j
  have grow := hW.growDIn room (unit₁.mono fun _ h => ⟨h.1.le, h.2⟩) (o + 1)
  have read := prior (o + 1) a (by omega) j
  have pull := NearIn.pullback hW kept
    (f := fun x => proj.project (I.inputAt W new x) (Fin.castAdd J.k j))
    (g := fun x => J.inputAt U old (p.project x) (Fin.castAdd J.k j))
    read grow (Nat.succ_pos _) (frozenSlice_convex _ _)
    (Eventually.of_forall (frozenSlice_anchor _ _)) into le_rfl unit₀
  simp only [commute] at pull
  rw [Endpoint.inputAt_trans new hW, Endpoint.inputAt_trans old hU,
    Endpoint.indexAt_trans new hW]
  exact pull.of_le (Nat.le_succ _) le_rfl unit₁

#print axioms commute

end Hilbert16.CleanRoom.InputsNear
