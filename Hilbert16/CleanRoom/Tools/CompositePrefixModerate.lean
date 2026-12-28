import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayChargesAt
import Hilbert16.CleanRoom.Tools.ReplayInventoryModerate
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StartChargeTransport
/-! # The factors of the replayed continuation at the hits of a member

The continuation of a block, replayed in stages on a realization of its start,
pairs every operation of the block with its replay. The charges of the block are
moderate at its hits. The realization starts on the clock of the block, whose
start keeps its anchors along that clock, and a later member started on the
realization reads the anchors of the realization at its own anchors. So every
factor of the replay is moderate at the hits of the member, in the scale of the
block along the composite clock.
Source: `05-elimination.tex:69–83,118–131,233–289,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- The factors of the staged replay of a continuation without restrictions
are moderate at the hits of a later member which reads the anchors of the
realization, in the scale of the block along the composite clock. -/
theorem staged_replay_moderate {flag : Retention.StoreFlag} {X J I' J₁ K Z : Endpoint source} (R : Segment X J I') (G : Segment X J₁ K)
    {p : Retention J J₁} {out : Retention I' K} {js : List Instruction} {e δ : ℕ}
    {clockD v : ℕ → ℕ} (hD : StrictMono clockD) (hv : StrictMono v)
    (trace : p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R.earlier ∘ (clockD ∘ v)) strict) out
      (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (passive : out.Passive) (noR : R.noRestriction)
    (same : out.sameInsertion p)
    (closedP : p.ClosedThroughFront ((J.indexAt I' R.earlier ∘ clockD) ∘ v) false)
    (starts : p.Starts ((J.indexAt I' R.earlier ∘ clockD) ∘ v))
    (pairs : List.Forall₂ (RaisedReplay source e δ p.free) R.changes G.changes)
    (aligned : J.AnchorsKeptAlong I' R.earlier clockD)
    (Q : Segment X J₁ Z) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    (kept : ∀ᶠ a in atTop, Q.atStart (Z.anchors.point a) = J₁.anchors.point (κ a))
    {ρ : ℕ → ℝ} (charged : R.chargesAtHits ρ) :
    ∀ γ ∈ Factors.inventory J₁.F J₁.instructions G.changes,
      Factors.moderate γ (fun a => J₁.field.scale (Q.atStart (Z.anchors.point a)))
        (R.hitScale ρ ∘ (clockD ∘ v ∘ κ)) := by
  have positions := Retention.StagedTrace.replay_positions R G trace instr passive noR same
    ⟨false, closedP.closedThrough⟩
  have hvκ : Tendsto (v ∘ κ) atTop atTop := hv.tendsto_atTop.comp hκ
  have hσ : Tendsto (clockD ∘ v ∘ κ) atTop atTop := hD.tendsto_atTop.comp hvκ
  have matched : ∀ᶠ a in atTop,
      J.field.scale (J.anchors.point (((J.indexAt I' R.earlier ∘ clockD) ∘ v) (κ a))) =
        J.field.scale (R.atStart (I'.anchors.point ((clockD ∘ v ∘ κ) a))) := by
    filter_upwards [hvκ.eventually aligned] with a ha
    change J.inputAt I' R.earlier (I'.anchors.point (clockD (v (κ a)))) =
      J.anchors.point (J.indexAt I' R.earlier (clockD (v (κ a)))) at ha
    change J.field.scale (J.anchors.point (J.indexAt I' R.earlier (clockD (v (κ a))))) =
      J.field.scale (J.inputAt I' R.earlier (I'.anchors.point (clockD (v (κ a)))))
    rw [ha]
  exact R.replay_inventory_moderate G p pairs positions Q fun ν hν =>
    starts.charge_transport (charged ν hν) hκ hσ kept matched

/-- The factors of the staged replay of a continuation without restrictions
are moderate at the hits of a later member which reads the anchors of the
realization, from those of the continuation at any points matched with the
anchors of the start on the clock of the realization. -/
theorem staged_replay_moderate_from {flag : Retention.StoreFlag} {X J I' J₁ K Z : Endpoint source} (R : Segment X J I')
    (G : Segment X J₁ K) {p : Retention J J₁} {out : Retention I' K} {js : List Instruction} {e δ : ℕ}
    {c : ℕ → ℕ}
    (trace : p.StagedTrace (fun strict => p.ClosedThrough c strict) out (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (passive : out.Passive) (noR : R.noRestriction)
    (same : out.sameInsertion p) (closedP : ∃ strict, p.ClosedThrough c strict)
    {sp : ℕ → ℕ} (starts : p.Starts sp)
    (pairs : List.Forall₂ (RaisedReplay source e δ p.free) R.changes G.changes)
    (Q : Segment X J₁ Z) {κ σ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hσ : Tendsto σ atTop atTop)
    (kept : ∀ᶠ a in atTop, Q.atStart (Z.anchors.point a) = J₁.anchors.point (κ a))
    {sc : ℕ → Space J.m} {θ : ℕ → ℝ}
    (paid : ∀ ν ∈ Factors.inventory J.F J.instructions R.changes, Factors.moderate ν sc θ)
    (matched : ∀ᶠ a in atTop, J.field.scale (J.anchors.point (sp (κ a))) = sc (σ a)) :
    ∀ γ ∈ Factors.inventory J₁.F J₁.instructions G.changes,
      Factors.moderate γ (fun a => J₁.field.scale (Q.atStart (Z.anchors.point a))) (θ ∘ σ) := by
  have positions := Retention.StagedTrace.replay_positions R G trace instr passive noR same closedP
  exact R.replay_inventory_moderate G p pairs positions Q fun ν hν =>
    starts.charge_transport (paid ν hν) hκ hσ kept matched

end Segment

#print axioms Segment.staged_replay_moderate
#print axioms Segment.staged_replay_moderate_from

end Hilbert16.CleanRoom
