import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.FlagSequenceComp
import Hilbert16.CleanRoom.Tools.PhysicalTracks
import Hilbert16.CleanRoom.Tools.ReplayedAlongModerate
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartChargeTransport
/-! # The factors of a prefix replayed on a closed start, at the hits of the response

A prefix replayed on a closed start of its start, in front of a response, has
its factors moderate at the hits of the response along any subsequence on which
the start of the replay keeps its anchors: the start carries the old factors to
those anchors on its clock, the clock of the start at the end of the replay is
the clock of the response read in the prefix, and the prefix keeps its own
anchors. The scale is that of the old factors along the clock of the response.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:69–83,118–131,233–289,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The factors of a prefix replayed on a closed start are moderate at the hits
of the response along a subsequence on which the start keeps its anchors. -/
theorem Segment.replayedAlong_moderate_along {X I E J I' D : Endpoint source} (C : Segment X I E)
    (V : Segment X J I') (S : Segment E I' D) {s σ : ℕ → ℕ} {q : Retention I J}
    (rep : S.retention.ReplayedAlong s q C V σ) (insertion : S.retention.sameInsertion q)
    (quietFree : S.retention.QuietStoresFree) {t : ℕ → ℕ} (starts : q.Starts t)
    (keptC : I.AnchorsKept E C.earlier) {μ : ℕ → ℕ} (hμ : StrictMono μ)
    (keptV : J.AnchorsKeptAlong D (V.extend S.suffix).earlier μ)
    (clockRel : ∀ᶠ b in atTop, t (J.indexAt I' V.earlier b) = I.indexAt E C.earlier (S.clock b))
    {θ : ℕ → ℝ} (charged : ∀ ν ∈ Factors.inventory I.F I.instructions C.changes,
      Factors.moderate ν (fun a => I.field.scale (C.atStart (E.anchors.point a))) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point (μ a))))
        (θ ∘ (S.clock ∘ I'.indexAt D S.earlier ∘ μ)) := by
  obtain ⟨hm, scales⟩ := (V.extend S.suffix).earlier.scale_positions
  have hμt : Tendsto μ atTop atTop := hμ.tendsto_atTop
  have hD : StrictMono (I'.indexAt D S.earlier) := Endpoint.indexAt_strictMono S.earlier
  have hb : Tendsto (I'.indexAt D S.earlier ∘ μ) atTop atTop := (hD.comp hμ).tendsto_atTop
  have hσ : Tendsto (S.clock ∘ I'.indexAt D S.earlier ∘ μ) atTop atTop :=
    S.initial.cofinal_clock.comp hb
  have hκ : Tendsto (J.indexAt D (V.extend S.suffix).earlier ∘ μ) atTop atTop :=
    ((Endpoint.indexAt_strictMono _).comp hμ).tendsto_atTop
  have kept : ∀ᶠ a in atTop, (V.extend S.suffix).atStart (D.anchors.point (μ a)) =
      J.anchors.point ((J.indexAt D (V.extend S.suffix).earlier ∘ μ) a) := keptV
  have matched : ∀ᶠ a in atTop,
      I.field.scale (I.anchors.point (t ((J.indexAt D (V.extend S.suffix).earlier ∘ μ) a))) =
        I.field.scale (C.atStart (E.anchors.point ((S.clock ∘ I'.indexAt D S.earlier ∘ μ) a))) := by
    filter_upwards [hb.eventually clockRel, hσ.eventually keptC] with a hc hk
    have split : J.indexAt D (V.extend S.suffix).earlier (μ a) =
        J.indexAt I' V.earlier (I'.indexAt D S.earlier (μ a)) := by
      change J.indexAt D (V.earlier.trans S.earlier) (μ a) = _
      rw [Endpoint.indexAt_trans V.earlier S.earlier]
      rfl
    simp only [Function.comp_apply] at hc hk ⊢
    rw [split, hc, ← hk]
    rfl
  exact Segment.replayedAlong_inventory_moderate_at C V rep insertion quietFree
    (D.anchors.flag.comp μ hμt) (fun a => (V.extend S.suffix).atStart (D.anchors.point (μ a))) hm
    (fun i j => scales (μ i) j) fun ν hν => starts.charge_transport (charged ν hν) hκ hσ kept matched

#print axioms Segment.replayedAlong_moderate_along

end Hilbert16.CleanRoom
