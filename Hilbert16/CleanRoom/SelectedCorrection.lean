import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StablePrefix
/-! # Exact selection from the prescribed square inverse

The derivative loss and image radius have already been chosen.
Applying the inverse and then selecting the corrected points gives
the stated physical inputs on every selected index. Every earlier
bound on the retained slice persists through this continuation.
Source: `05-elimination.tex:184–200,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r) {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ} {ξ : ℕ → Space e}

theorem selected_correction
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (bounds : L.Bounds (C.hitScale ρ) order p accuracy)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) (le : p.availableSource ≤ pw)
    (move : PowerMove (fun i => L.square i (L.anchor i)) (L.targetPoint ξ) (C.hitScale ρ)
      (max p.image (pw + p.inverseJacobian))) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
      (S : Segment E E H'.endpoint) (z : ℕ → Space (X.n + e)) (K : ℝ),
      StrictMono s ∧ 0 < K ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
      PowerMove (L.anchor ∘ s) z (C.hitScale ρ ∘ s) pw ∧
      (∀ a, B'.point a = L.assemble (s a) (z a)) ∧
      (∀ a, (C.extend S).input (H'.endpoint.anchors.point a) = X.anchors.point ((C.extend S).index a)) ∧
      (∀ᶠ a in atTop, L.square (s a) (z a) = L.targetPoint ξ (s a) ∧ unknownBlock (z a) = ξ (s a) ∧
        dist (z a) (L.anchor (s a)) ≤ K * (C.hitScale ρ (s a) ^ p.inverseJacobian)⁻¹ *
          dist (L.targetPoint ξ (s a)) (L.square (s a) (L.anchor (s a)))) ∧
      RoomIn B'.point ((C.extend S).hitScale ρ) pw (frozenSlice C.oldFree B'.point)
        E.field.core.realDomain ∧
      ∀ {O : Endpoint source} (hk : I.k = O.k),
        O.StableThrough E (fun j => Fin.cast hk (C.retention.free j)) (C.hitScale ρ) pw →
        O.StableThrough H'.endpoint (fun j => Fin.cast hk (C.retention.free j))
          ((C.extend S).hitScale ρ) pw := by
  obtain ⟨z, K, hK, sourceMove, small, eq⟩ := L.corrected_points center bounds unit move
  have room := L.cut_room bounds center unit le
  obtain ⟨s, B', H', S, hs, points, plain, ch, idx, inp, hit, cut, stable⟩ :=
    C.select_exact small (eq.mono fun _ h => h.1) room unit (eq.mono fun _ h => h.2.2.2.1)
  exact ⟨s, B', H', S, z ∘ s, K, hs, hK, plain, ch, idx, inp, sourceMove.reindex hs.tendsto_atTop,
    congrFun points, hit,
    (hs.tendsto_atTop.eventually eq).mono fun _ h => ⟨h.2.2.1, h.2.2.2.2⟩, cut, stable⟩

#print axioms selected_correction

end Hilbert16.CleanRoom.Layout
