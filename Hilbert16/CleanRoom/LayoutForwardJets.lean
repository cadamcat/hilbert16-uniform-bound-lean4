import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JetNeighborhood
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
/-! # Forward estimates on the actual independent source balls

At points tracking the regime the prefix input map has bounded
positive-order derivatives. Restrict its inputs by assembly, then
project to the physical variables, unconsumed inputs and records.
This single estimate works for both outputs on the same power ball.
Source: `05-elimination.tex:120–131,413–435,495–506,649–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (L : Layout C e r)
  {time : ℕ → ℕ} {point : ℕ → Space (X.n + e)} {ρ : ℕ → ℝ} {pw : ℕ}

theorem forward_jets (order : ℕ)
    (track : Tracks E.anchors.point E.b (fun i => L.assemble (time i) (point i)) time)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : let q := fun i => L.assemble (time i) (point i)
      RoomIn q ρ pw (frozenSlice C.oldFree q) E.field.core.realDomain) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (point i) (c * ρ i ^ pw),
      x ∈ L.domain (time i) ∧ ContDiffAt ℝ order (L.square (time i)) x ∧
      ∀ j, 1 ≤ j → j ≤ order →
        ‖iteratedFDeriv ℝ j (L.square (time i)) x‖ ≤ K ∧
        ‖iteratedFDeriv ℝ j (L.output (time i)) x‖ ≤ K := by
  let q := fun i => L.assemble (time i) (point i)
  let slice := frozenSlice C.oldFree q
  have grow (l : Fin (I.n + I.k)) : GrowDIn q ρ pw slice order 0 (fun _ x => C.atStart x l) :=
    growDIn_of_tracking track.2.1
      (fun _ _ tr inside => (C.earlier.jets_along (track.trans tr) inside order).apply l)
      room (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  obtain ⟨c, K, hc, hK, bound⟩ := GrowDIn.uniform (f := fun l (_ : ℕ) x => C.atStart x l)
    grow (unit.mono fun _ h => h.1.le)
  obtain ⟨d, hd, domain⟩ := room
  refine ⟨min c d, K, lt_min hc hd, hK, ?_⟩
  filter_upwards [domain, bound, unit] with i hi hb hu x hx
  have mem : L.assemble (time i) x ∈ region q ρ pw slice (min c d) i :=
    ⟨(L.assemble_dist _ x (point i)).trans_lt (mem_ball.mp hx),
      L.assemble_free _ x (point i)⟩
  have scale := pow_nonneg hu.1.le pw
  have inDom : x ∈ L.domain (time i) := hi (mem_region_of_le scale (min_le_right _ _) mem)
  have read := hb _ (mem_region_of_le scale (min_le_left _ _) mem)
  simp only [pow_zero, mul_one] at read
  obtain ⟨sm, jets⟩ := L.reading_jets hK.le (L.square (time i)) L.squarePosition
    (L.square_read _) inDom read
  have records := L.reading_jets hK.le (L.output (time i)) L.records
    (fun _ _ _ => rfl) inDom read
  exact ⟨inDom, sm, fun j lo high => ⟨jets j lo high, records.2 j lo high⟩⟩

#print axioms forward_jets

end Hilbert16.CleanRoom.Layout
