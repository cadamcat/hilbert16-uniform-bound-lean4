import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ReadsAcross
import Hilbert16.CleanRoom.Tools.SameStageReadsAcross
import Hilbert16.CleanRoom.Tools.SlicesOfCuts
/-! # A reading cut that keeps the original free slices

When the earlier cuts keep their slices, the retained readings from the
identity theorem hold on boxes of a fixed size in the free directions
outside the original family. The common product cut can then contain
these slices at the selected anchors.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:383–401,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- A fixed room gives the corresponding power rooms on smaller slices. -/
theorem RoomIn.of_fixed {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice smaller : ℕ → Set (Space N)} {U : Set (Space N)}
    (fixed : RoomIn a (fun _ => 1) 0 slice U)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) (sub : ∀ i, smaller i ⊆ slice i) :
    RoomIn a ρ pw smaller U := by
  obtain ⟨r, hr, room⟩ := fixed
  refine ⟨r, hr, ?_⟩
  filter_upwards [room, unit] with i hi hu x hx
  refine hi ⟨mem_ball.mpr ?_, sub i hx.2⟩
  simpa only [pow_zero, mul_one] using (mem_ball.mp hx.1).trans_le
    (mul_le_of_le_one_right hr.le (pow_le_one₀ hu.1 hu.2 : ρ i ^ pw ≤ 1))

/-- A fixed real room in a product gives a fixed slice in its free factor. -/
theorem RoomIn.keepsSlices_of_product {n k k₀ : ℕ} {a : ℕ → Space (n + k)}
    {free : Fin k₀ → Fin k} {U : Set (Space n)} {W room : Set (Space k)} {w : ℕ → ℝ}
    (h : RoomIn a w 0 (frozenSlice free a) (productSet U W)) :
    KeepsSlices free room W (packetFreeInput ∘ a) := by
  obtain ⟨R, hR, hroom⟩ := h
  refine ⟨R, hR, hroom.mono fun i hi v hv => ?_⟩
  let x := Fin.append (packetOrdinaryInput (a i)) v
  have hx : x ∈ region a w 0 (frozenSlice free a) R i := by
    refine ⟨mem_ball.mpr ?_, fun j => ?_⟩
    · simp only [pow_zero, mul_one]
      rw [dist_pi_lt_iff hR]
      intro l
      refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · simp only [x, Fin.append_left, packetOrdinaryInput, dist_self]
        exact hR
      · simp only [x, Fin.append_right]
        exact (dist_le_pi_dist v (packetFreeInput (a i)) j).trans_lt hv.2.1
    · simp only [x, Fin.append_right]
      exact hv.2.2 j
  have inW := (hi hx).2
  have free_x : packetFreeInput x = v := funext fun j => Fin.append_right _ _ j
  change packetFreeInput x ∈ W at inW
  rwa [free_x] at inW

/-- A reading cut with a fixed room on the original free slice preserves the
slice condition on the history. -/
theorem Endpoint.selectedCut_keepsSlices {s : ℕ → ℕ} (hs : StrictMono s)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)
    (before : E.history.chain.cutsKeepSlices)
    (room : RoomIn (E.anchors.point ∘ s) (fun _ => 1) 0
      (frozenSlice E.oldFree (E.anchors.point ∘ s)) (productSet U W)) :
    (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices := by
  have after : KeepsSlices E.oldFree E.field.core.freeDomain W
      (packetFreeInput ∘ (E.anchors.point ∘ s)) := room.keepsSlices_of_product
  exact ⟨before, after⟩

/-- The selected common reading cut has a fixed room on the original free
slice and preserves the slice condition on the history. -/
theorem Segment.reading_cut_root (V : Segment X I E) (calculus : Packages.FormulaPacketClosure source)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsI : I.history.chain.cutsKeepSlices)
    (cutsE : E.history.chain.cutsKeepSlices)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j))) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k))
      (hs : StrictMono s) (cut : Stage.cuttable E.slots U W)
      (points : ∀ a, E.anchors.point (s a) ∈ productSet U W),
      (∀ x ∈ productSet U W, V.retention.reads (V.atStart x)) ∧
      RoomIn (E.anchors.point ∘ s) (fun _ => 1) 0
        (frozenSlice E.oldFree (E.anchors.point ∘ s)) (productSet U W) ∧
      (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices ∧
      ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ V.ReadsCut W σ r := by
  have unit : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 :=
    Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩
  have across := V.initial.readsAcross_root_of_cuts cutsX cutsI
    (w := fun _ => 1) (unit.mono fun _ h => ⟨h.1.le, h.2⟩) 0
  have free : (fun j => V.oldFree (X.oldFree j)) = E.oldFree := funext V.retained_original
  have room : RoomIn E.anchors.point (fun _ => 1) 0
      (frozenSlice (fun j => V.oldFree (X.oldFree j)) E.anchors.point) E.field.core.realDomain := by
    rw [free]
    simpa only [Function.comp_id, RoomIn, region, pow_zero, pow_one, mul_one] using
      E.room_frozen_root cutsE strictMono_id (ρ := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  obtain ⟨s, U, W, hs, cut, points, reads, room', σ, r, hσ, hr, anchors, rc⟩ :=
    V.reading_cut_across calculus across (unit.mono fun _ h => h.1) rfl (Nat.le_refl 0) fixed room unit
  rw [free] at room'
  exact ⟨s, U, W, hs, cut, points, reads, room',
    E.selectedCut_keepsSlices hs cut points cutsE room', σ, r, hσ, hr, anchors, rc⟩

/-- The reading cut also preserves the slices whenever the three incoming
histories keep them. -/
theorem Segment.reading_cut_keeps_slices {ρ : ℕ → ℝ} {pw : ℕ}
    (V : Segment X I E) (calculus : Packages.FormulaPacketClosure source)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j)))
    (room : RoomIn E.anchors.point ρ pw (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ (s : ℕ → ℕ) (U : Set (Space E.n)) (W : Set (Space E.k))
      (hs : StrictMono s) (cut : Stage.cuttable E.slots U W)
      (points : ∀ a, E.anchors.point (s a) ∈ productSet U W),
      (∀ x ∈ productSet U W, V.retention.reads (V.atStart x)) ∧
      RoomIn (E.anchors.point ∘ s) (ρ ∘ s) pw
        (frozenSlice V.oldFree (E.anchors.point ∘ s)) (productSet U W) ∧
      (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices →
        E.history.chain.cutsKeepSlices →
        (E.selectedCut hs cut points).endpoint.history.chain.cutsKeepSlices) ∧
      ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ V.ReadsCut W σ r := by
  classical
  by_cases h : X.history.chain.cutsKeepSlices ∧ I.history.chain.cutsKeepSlices ∧ E.history.chain.cutsKeepSlices
  · obtain ⟨s, U, W, hs, cut, points, read, fixedRoom, cuts, rc⟩ :=
      V.reading_cut_root calculus h.1 h.2.1 h.2.2 fixed
    refine ⟨s, U, W, hs, cut, points, read, ?_, fun _ _ _ => cuts, rc⟩
    have unit' : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ s) i ∧ (ρ ∘ s) i ≤ 1 :=
      (hs.tendsto_atTop.eventually unit).mono fun _ u => ⟨u.1.le, u.2⟩
    exact fixedRoom.of_fixed unit'
      (fun _ x hx j => by simpa only [V.retained_original j] using hx (X.oldFree j))
  · obtain ⟨s, U, W, hs, cut, points, read, small, σ, r, hσ, hr, anchors, rc⟩ :=
      V.reading_cut calculus fixed room unit
    exact ⟨s, U, W, hs, cut, points, read, small,
      fun hX hI hE => (h ⟨hX, hI, hE⟩).elim, σ, r, hσ, hr, anchors, rc⟩

#print axioms RoomIn.of_fixed
#print axioms RoomIn.keepsSlices_of_product
#print axioms Endpoint.selectedCut_keepsSlices
#print axioms Segment.reading_cut_root
#print axioms Segment.reading_cut_keeps_slices

end Hilbert16.CleanRoom
