import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectSquare
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.CorrectionLayout
import Hilbert16.CleanRoom.CorrectionPowers
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PhysicalCorrection
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedCorrection
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Power conditioning after the exact hit

Choose the new powers before the member and its comparison accuracy.
The old inverse and the selected image point give the corrected
Jacobian estimate. All forward derivative bounds and the new local
inverse then follow on the transported cut ball.
Source: `05-elimination.tex:184–200,383–400,425–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

set_option maxHeartbeats 1500000 in
theorem conditioned_selection (order pw : ℕ) (p : Powers)
    (le : p.availableSource ≤ pw) (reserve : p.inverseSource + p.inverseJacobian ≤ p.image) :
    ∃ out : Powers, out = correctionPowers order pw p ∧ out.availableSource = pw ∧ pw < out.inverseSource ∧
    ∀ {I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
      (ρ : ℕ → ℝ) (ξ : ℕ → Space e) {oldOrder : ℕ} {accuracy : Option ℕ},
      1 ≤ oldOrder → C.earlier.StoresOrdinary →
      (∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i) →
      L.Bounds (C.hitScale ρ) oldOrder p accuracy →
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      PowerMove (fun i => L.square i (L.anchor i)) (L.targetPoint ξ) (C.hitScale ρ)
        (max p.image (pw + p.inverseJacobian)) →
      ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness E.field.core) (H' : StageHistory source E.slots B')
        (S : Segment E E H'.endpoint) (M : Layout (C.extend S) e r) (K : ℝ),
        StrictMono s ∧ 0 < K ∧ (S.retention = Retention.identity E ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
        E.indexAt H'.endpoint S.earlier = s ∧ E.inputAt H'.endpoint S.earlier = id ∧
        M.perm = L.perm ∧ M.records = L.records ∧ M.exogenous = L.exogenous ∧
        (∀ i, M.square i = L.square (s i)) ∧ (∀ i, M.output i = L.output (s i)) ∧
        (∀ a, (C.extend S).input (H'.endpoint.anchors.point a) = X.anchors.point ((C.extend S).index a)) ∧
        M.Bounds ((C.extend S).hitScale ρ) order out none ∧
        PowerMove (L.anchor ∘ s) M.anchor (C.hitScale ρ ∘ s) pw ∧
        (∀ᶠ i in atTop, M.square i (M.anchor i) = L.targetPoint ξ (s i) ∧
          unknownBlock (M.anchor i) = ξ (s i) ∧
          dist (M.anchor i) (L.anchor (s i)) ≤ K * (C.hitScale ρ (s i) ^ p.inverseJacobian)⁻¹ *
            dist (L.targetPoint ξ (s i)) (L.square (s i) (L.anchor (s i)))) ∧
        ∀ {O : Endpoint source} (hk : I.k = O.k),
          O.StableThrough E (fun j => Fin.cast hk (C.retention.free j)) (C.hitScale ρ) pw →
          O.StableThrough H'.endpoint (fun j => Fin.cast hk (C.retention.free j))
            ((C.extend S).hitScale ρ) pw := by
  let out := correctionPowers order pw p
  obtain ⟨size, margin, condition⟩ :=
    (uniform_condition order pw (p.inverseDerivative 1)).choose_spec
  refine ⟨out, rfl, size, margin, ?_⟩
  intro I E C e r L ρ ξ oldOrder accuracy one stored center bounds lim unit move
  obtain ⟨s, B', H', S, z, K, hs, hK, plain, ch, idx, inp, small, points, hit, eq, room, stable⟩ :=
    L.selected_correction center bounds unit le move
  have tend := hs.tendsto_atTop
  have image : PowerMove (fun i => L.square (s i) (L.anchor (s i)))
      (fun i => L.square (s i) (z i)) (C.hitScale ρ ∘ s) p.image := by
    intro c hc
    filter_upwards [eq, tend.eventually (move.lower (le_max_left _ _) unit c hc)] with i hi close
    rw [hi.1]
    exact close
  have precise : PowerMove (L.anchor ∘ s) z (C.hitScale ρ ∘ s) p.inverseSource := by
    refine PowerMove.inverse hK ((move.lower (reserve.trans (le_max_left _ _)) unit).reindex tend)
      (tend.eventually (unit.mono fun _ h => h.1)) ?_
    exact eq.mono fun _ h => h.2.2
  have jac := bounds.corrected_jacobian one tend precise image
  obtain ⟨M, perm, records, extra, anchor, square, output, inverse⟩ :=
    L.correction_layout stored H' S ch idx inp points jac
  refine ⟨s, B', H', S, M, K, hs, hK, plain, ch, idx, inp, perm, records, extra, square, output,
    hit, ?_, anchor.symm ▸ small, ?_, stable⟩
  · have clock : (C.extend S).hitScale ρ = C.hitScale ρ ∘ s := by
      rw [Segment.hitScale, Endpoint.indexAt_trans C.earlier S.earlier, idx]
      rfl
    have assembled : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = H'.endpoint.anchors.point i := by
      refine Eventually.of_forall fun i => M.assemble_anchor_of_free i (fun j => ?_)
      rw [← hit i, Segment.input, Retention.project, Fin.append_right]
    refine (M.boundsAt_self _ _ _ _).mp (condition M id M.anchor _ H'.endpoint.anchors.point
      assembled (Tracks.self tendsto_id H'.endpoint.anchors.ordinary_converges) ?_ ?_ room inverse)
    · rw [clock]
      exact lim.comp tend
    · rw [clock]
      exact tend.eventually unit
  · filter_upwards [eq] with i hi
    rw [anchor, square]
    exact hi

#print axioms conditioned_selection

end Hilbert16.CleanRoom.Layout
