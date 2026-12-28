import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReverseMonomials
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreLift
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreTransport
/-! # Comparisons across a store of the lifted chart

Storing a calculated positive scalar skips finitely many anchors and
cuts the slots to the domain of the result. The old slots keep their
values, the new slot is the stored value on the new domain, and the
index map to the augmented chart is shifted by the skipped anchors. So
a comparison of the stored value on the cut balls about the old anchors
is a comparison of the new slot on the cut balls about the new anchors.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:254–262,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace StageHistory

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)
  (g : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B g)
  (ok : (H.packet g).isSome) (pos : ((H.packet g).get ok).Positive)
  (stored : Stage.canStore Y B g ok)

include adm pos in
/-- On the new domain, the new slot is the stored value. -/
theorem store_last_value (x : Space (n + k))
    (hx : x ∈ (Stage.store Y B g ok stored 0).core.realDomain) :
    (Stage.store Y B g ok stored (Fin.last (d + 1))).value x = H.value g x := by
  have atStep : (H.absorb g adm ok pos stored).endpoint.instructions[
      H.endpoint.instructions.length]? = some (.absorb g) := by
    rw [H.absorb_instructions g adm ok pos stored]
    simp
  have seg := (H.storeSegment g adm ok pos stored).earlier
  have idS := H.absorb_inputAt g adm ok pos stored seg
  have st := Endpoint.Earlier.stored seg g atStep (Fin.last (d + 1)) rfl x hx
  rw [congrFun idS x] at st
  exact st

/-- After a store behind a segment, the index map to the start of the
segment is shifted by the skipped anchors. -/
theorem store_indexAt {X I : Endpoint source} (V : Segment X I H.endpoint) (a : ℕ) :
    I.indexAt (H.absorb g adm ok pos stored).endpoint
        (V.extend (H.storeSegment g adm ok pos stored)).earlier a =
      I.indexAt H.endpoint V.earlier (a + (Stage.store_tail Y B g ok H.ready stored).choose) := by
  have seg := (H.storeSegment g adm ok pos stored).earlier
  have e₁ := congrFun (Endpoint.indexAt_trans V.earlier seg) a
  rw [H.absorb_indexAt g adm ok pos stored seg] at e₁
  exact e₁

/-- After a store behind a segment, the input map to the start of the
segment is unchanged. -/
theorem store_inputAt {X I : Endpoint source} (V : Segment X I H.endpoint) :
    I.inputAt (H.absorb g adm ok pos stored).endpoint
        (V.extend (H.storeSegment g adm ok pos stored)).earlier =
      I.inputAt H.endpoint V.earlier := by
  have seg := (H.storeSegment g adm ok pos stored).earlier
  funext x
  have t := congrFun (Endpoint.inputAt_trans V.earlier seg) x
  exact t.trans (congrArg (I.inputAt H.endpoint V.earlier)
    (congrFun (H.absorb_inputAt g adm ok pos stored seg) x))

/-- A comparison of the stored value about the old anchors is a
comparison of the new slot about the new anchors. -/
theorem store_last_near {ρ : ℕ → ℝ} {power order acc : ℕ} {k₁ : ℕ} (free : Fin k₁ → Fin k)
    {G : ℕ → Space (n + k) → ℝ}
    (near : NearIn B.point ρ power (frozenSlice free B.point) order acc (fun _ => H.value g) G)
    (room : RoomIn B.point ρ power (frozenSlice free B.point) (Y 0).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    NearIn (H.absorb g adm ok pos stored).endpoint.anchors.point
      (ρ ∘ fun a => a + (Stage.store_tail Y B g ok H.ready stored).choose) power
      (frozenSlice free (H.absorb g adm ok pos stored).endpoint.anchors.point) order acc
      (fun _ => (Stage.store Y B g ok stored (Fin.last (d + 1))).value)
      (G ∘ fun a => a + (Stage.store_tail Y B g ok H.ready stored).choose) := by
  have hs := tendsto_add_atTop_nat (Stage.store_tail Y B g ok H.ready stored).choose
  have r := near.reindex hs
  obtain ⟨c, hc, ev⟩ := H.roomIn_absorb g adm ok pos stored room unit
  have nonneg := hs.eventually (unit.mono fun _ h => h.1)
  refine NearIn.congr r ⟨c, hc, ?_⟩ nonneg
  filter_upwards [ev] with i hi x hx
  have hx' : x ∈ (Stage.store Y B g ok stored 0).core.realDomain := hi hx
  refine ⟨?_, Filter.EventuallyEq.rfl⟩
  filter_upwards [(Stage.store Y B g ok stored 0).core.realDomain_open.mem_nhds hx'] with y hy
  exact (H.store_last_value g adm ok pos stored y hy).symm

/-- The old slots keep their comparisons about the new anchors. -/
theorem store_old_near {ρ : ℕ → ℝ} {power order acc : ℕ} {k₁ : ℕ} (free : Fin k₁ → Fin k)
    (j : Fin (d + 1)) {G : ℕ → Space (n + k) → ℝ}
    (near : NearIn B.point ρ power (frozenSlice free B.point) order acc (fun _ => (Y j).value) G) :
    NearIn (H.absorb g adm ok pos stored).endpoint.anchors.point
      (ρ ∘ fun a => a + (Stage.store_tail Y B g ok H.ready stored).choose) power
      (frozenSlice free (H.absorb g adm ok pos stored).endpoint.anchors.point) order acc
      (fun _ => (Stage.store Y B g ok stored j.castSucc).value)
      (G ∘ fun a => a + (Stage.store_tail Y B g ok H.ready stored).choose) := by
  have r := near.reindex (tendsto_add_atTop_nat (Stage.store_tail Y B g ok H.ready stored).choose)
  rw [Stage.store_value_castSucc Y B g ok stored j]
  exact r

end StageHistory

#print axioms StageHistory.store_last_value
#print axioms StageHistory.store_indexAt
#print axioms StageHistory.store_inputAt
#print axioms StageHistory.store_last_near
#print axioms StageHistory.store_old_near

end Hilbert16.CleanRoom
