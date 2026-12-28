import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompletedRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartCompleted
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # The independent prefix tests at the selected hits

The initial square, independent inputs, generator estimates and trial
tubes all use the same transported points. The powers precede the
accuracy request. Source: `05-elimination.tex:413–435,495–573,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {D : PrefixData I} {order pw : ℕ}

theorem PrefixInvariant.of_hits
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (agree : D.agrees C) (full : C.noRestriction)
    (hits : C.Hits) (generators : C.GeneratorsAt E ρ D)
    (power : 1 ≤ pw) (data : D.recordOrder 0 = [] ∧
      D.exogenousOrder 0 = List.ofFn C.retention.extra ∧ D.powers 0 = Powers.start pw)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (later : ∀ j, 0 < j → j ≤ C.changes.length → C.Completed j ρ order D) :
    PrefixInvariant C D ρ order := by
  have zero := C.completed_zero_of_hits order data hits unit room
  have initial : C.HitRoom I C.earlier ρ (D.powers 0).availableSource := by
    have h := zero.room
    rw [C.stage_zero, show C.structuralIndex 0 = 0 by simp [Segment.structuralIndex]] at h
    obtain ⟨_, _, h⟩ := h
    exact h
  have hpow : 1 ≤ (D.powers 0).availableSource := by rw [data.2.2]; exact power
  refine PrefixInvariant.of_completed unit agree full
    (C.generatorRoom_of_hits jets lim (unit.mono fun _ h => h.1) hpow generators initial order)
    generators (fun j hj => ?_)
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · exact zero
  · exact later j pos hj

#print axioms PrefixInvariant.of_hits

end Hilbert16.CleanRoom
