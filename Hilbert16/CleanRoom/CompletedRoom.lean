import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The cut ball at a completed boundary

A centered layout covers the independent coordinates with the original
free inputs fixed. Its source power therefore gives the room of the
actual stage at the transported final point.
Source: `05-elimination.tex:96–98,413–418,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {D : PrefixData I} {order j : ℕ}

theorem Completed.room (h : C.Completed j ρ order D) :
    ∃ (_start : I.Earlier (C.stage j)) (suffix : (C.stage j).Earlier E),
      C.HitRoom (C.stage j) suffix ρ (D.powers (C.structuralIndex j)).availableSource := by
  obtain ⟨B, suffix, retain, _, _, _, _, _, L, center, _, _, c, _, hc, _, tail⟩ := h
  refine ⟨B.earlier, suffix, c, hc, ?_⟩
  filter_upwards [tail, center] with i hi hcenter x hx
  refine L.includes_at _ hi.1 hcenter hx.1 ?_
  have fixed := hx.2
  rw [C.hitSlice_eq suffix B.sameFree] at fixed
  intro l
  have eq : B.oldFree l = Fin.cast B.sameFree (C.retention.free l) := by
    rw [oldFree, retain]
  rw [eq]
  exact fixed l

#print axioms Completed.room

end Hilbert16.CleanRoom.Segment
