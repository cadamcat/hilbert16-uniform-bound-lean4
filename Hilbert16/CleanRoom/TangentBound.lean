import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The bound for the full input derivative of a layout

Every coordinate of the map to the start chart is a reading
of its actual history. Hence the derivative of the whole input
map after assembly is bounded on the available source balls.
Source: `05-elimination.tex:319–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {p : Powers} {accuracy : Option ℕ}
  {ρ : ℕ → ℝ}

theorem Bounds.tangent_bound (bounds : L.Bounds ρ order p accuracy) (hits : C.Hits)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ‖L.tangent i (L.anchor i)‖ ≤ B := by
  obtain ⟨c, _, _, _, hc, _, _, _, ball⟩ := bounds
  have room : RoomIn E.anchors.point ρ p.availableSource (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
    refine ⟨c, hc, ?_⟩
    filter_upwards [ball] with i hi x hx
    exact L.includes_at i hi.1 (L.assemble_anchor hits i) hx.1 hx.2
  have nn := unit.mono fun _ h => And.intro h.1.le h.2
  obtain ⟨d, B, hd, hB, bound⟩ := GrowDIn.uniform
    (f := fun l (_ : ℕ) x => C.atStart x l) (C.earlier.growDIn room nn 1) (unit.mono fun _ h => h.1.le)
  refine ⟨B, hB, ?_⟩
  filter_upwards [bound, unit] with i hi hu
  have mem : L.assemble i (L.anchor i) ∈ region E.anchors.point ρ p.availableSource
      (frozenSlice C.oldFree E.anchors.point) d i := by
    rw [L.assemble_anchor hits]
    exact ⟨mem_ball_self (mul_pos hd (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  have dom : L.anchor i ∈ L.domain i := by
    change L.assemble i (L.anchor i) ∈ E.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact E.anchors.admissible _
  have jets := hi _ mem
  simp only [pow_zero, mul_one] at jets
  have full := L.reading_jets hB.le (C.atStart ∘ L.assemble i) id (fun _ _ _ => rfl) dom jets
  rw [tangent, ← norm_iteratedFDeriv_one]
  exact full.2 1 le_rfl le_rfl

#print axioms Bounds.tangent_bound

end Hilbert16.CleanRoom.Layout
