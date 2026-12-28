import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.CenterRecordAtInitial
/-! # Records at the completed hits from records at the start

When the start of a block reads the anchors of its end along the clock, the
reference records at the completed hits are, eventually, the records of the
anchors of the start of a realization admitted on that clock: the exact root
indices identify the two. So a record accuracy against either reference gives
the same accuracy against the other.
Source: `05-elimination.tex:388–401,636–673,838–845,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reference records at the completed hits are eventually the records of
the anchors of the start of a realization on the clock, when the block reads
the anchors of its end along the clock. -/
theorem Segment.completed_reference_eq {X I V J E : Endpoint source} (B : Segment X I V) (C : Segment X J E)
    {e count : ℕ} (L : Layout C e count) {refs : Fin count ↪ Fin (I.n+I.k)} {p : Retention I J}
    {s : ℕ → ℕ} (clockC : C.clock = B.clock ∘ s) (records : ∀ j, L.records j = p.position (refs j))
    (aligned : ∀ v : ℕ → ℕ, s = I.indexAt V B.earlier ∘ v → I.AnchorsKeptAlong V B.earlier v)
    (start : p.Starts s) (initial : ∃ v : ℕ → ℕ, StrictMono v ∧ s = I.indexAt V B.earlier ∘ v)
    {v : ℕ → ℕ} (clock : ∀ᶠ a in atTop, V.index (v a) = E.index a) :
    ∀ᶠ a in atTop, (fun j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) =
      (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) := by
  obtain ⟨v₀, _, hs⟩ := initial
  have cofinal : Tendsto v atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    filter_upwards [clock, E.history.strict.tendsto_atTop.eventually_ge_atTop (V.index N)] with a ha hb
    have bound : V.index N ≤ V.index (v a) := hb.trans_eq ha.symm
    exact (V.history.strict.le_iff_le).mp bound
  have clockEq : ∀ᶠ a in atTop, I.indexAt V B.earlier (v a) = s (J.indexAt E C.earlier a) := by
    filter_upwards [clock, cofinal.eventually B.reference_clock, C.reference_clock] with a hv hb hc
    apply B.clock_strict.injective
    apply X.history.strict.injective
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = X.index (B.clock (s (J.indexAt E C.earlier a)))
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = V.index (v a) at hb
    change X.index (C.clock (J.indexAt E C.earlier a)) = E.index a at hc
    rw [clockC, Function.comp_apply] at hc
    exact hb.trans (hv.trans hc.symm)
  have along := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually (aligned v₀ hs)
  filter_upwards [clockEq, along,
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.project_anchors]
    with a hc hA hp
  have same : v a = v₀ (J.indexAt E C.earlier a) := by
    apply (Endpoint.indexAt_strictMono B.earlier).injective
    rw [hc, hs]
    rfl
  funext j
  rw [same, hA, ← same, hc, records]
  have read := congrFun hp (refs j)
  rw [p.project_eq] at read
  exact read.symm

/-- A record accuracy holds against every reference which agrees eventually
with the one it is measured against. -/
theorem Layout.RecordError.congr {X J E : Endpoint source} {C : Segment X J E} {e count : ℕ}
    {L : Layout C e count} {ρ : ℕ → ℝ} {ref ref' : ℕ → Space count} {accuracy : ℕ}
    (h : L.RecordError ρ ref accuracy) (eq : ∀ᶠ a in atTop, ref a = ref' a) :
    L.RecordError ρ ref' accuracy := by
  obtain ⟨K, hK, bound⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [bound, eq] with a ha hb
  rwa [hb] at ha

/-- The record accuracy at the completed hits from the record accuracy at the
anchors of the start, when the block reads the anchors of its end along the
clock. -/
theorem Layout.completed_error_of_start {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E}
    {e count : ℕ} {L : Layout C e count} {refs : Fin count ↪ Fin (I.n+I.k)} {p : Retention I J}
    {s : ℕ → ℕ} (clockC : C.clock = B.clock ∘ s) (records : ∀ j, L.records j = p.position (refs j))
    (aligned : ∀ v : ℕ → ℕ, s = I.indexAt V B.earlier ∘ v → I.AnchorsKeptAlong V B.earlier v)
    (start : p.Starts s) (initial : ∃ v : ℕ → ℕ, StrictMono v ∧ s = I.indexAt V B.earlier ∘ v)
    {v : ℕ → ℕ} (clock : ∀ᶠ a in atTop, V.index (v a) = E.index a) {ρ : ℕ → ℝ} {accuracy : ℕ}
    (own : L.RecordError ρ (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy) :
    L.RecordError ρ (fun a j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) accuracy :=
  own.congr ((B.completed_reference_eq C L clockC records aligned start initial clock).mono
    fun _ h => h.symm)

#print axioms Segment.completed_reference_eq
#print axioms Layout.RecordError.congr
#print axioms Layout.completed_error_of_start

end Hilbert16.CleanRoom
