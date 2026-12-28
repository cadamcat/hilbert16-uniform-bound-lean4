import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.OpeningMap
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.ThicknessAnchored
/-! # Comparisons through the thickness change

With the passive values read through a calibrated law, the thickness
change carries the anchors, keeps the rooms about them, and carries every
comparison on the frozen cut balls about the old anchors to the same
comparison, read through its coordinate map, on the frozen cut balls about
the new anchors. Source: `05-elimination.tex:233–262,295–308,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem thickness_step_near (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth H.endpoint) (hv : v.Regular H.endpoint) (power : ℕ) (hp : 0 < power)
    (u : Space 1) (law : Space ((n + 1) + K) → Space 1)
    (hlaw : Tendsto (fun a => law (B.point a)) atTop (𝓝 u))
    (calibrated : ∀ᶠ a in atTop, B.point a (Fin.castAdd K (Fin.last n)) =
      H.value v.formula (B.point a) ^ power * law (B.point a) 0) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧
      S.changes = [.thickness b u ⟨v, power, hp⟩] ∧
      (∀ (j : ℕ) (c : Change M K), S.changes[j]? = some c → S.validChange j c) ∧
      (∀ (x : Space ((n + 1) + K)) (j : Fin n),
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.castAdd K (Fin.castAdd 1 j)) =
          x (Fin.castAdd K (Fin.castAdd 1 j))) ∧
      (∀ (x : Space ((n + 1) + K)) (i : Fin K),
        H.endpoint.inputAt H'.endpoint S.earlier x (Fin.natAdd (n + 1) i) =
          x (Fin.natAdd (n + 1) i)) ∧
      H.endpoint.AnchorsKept H'.endpoint S.earlier ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) pw
          (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw order accuracy : ℕ)
        (f g : Space ((n + 1) + K) → ℝ),
        Tendsto ρ atTop (𝓝 0) → (∀ᶠ a in atTop, 0 < ρ a) → 1 ≤ order →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        NearIn B.point ρ pw (frozenSlice free B.point) order accuracy
          (fun _ => f) (fun _ => g) →
        NearIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) pw
          (frozenSlice free H'.endpoint.anchors.point) order accuracy
          (fun _ x => f (H.endpoint.inputAt H'.endpoint S.earlier x))
          (fun _ x => g (H.endpoint.inputAt H'.endpoint S.earlier x))) := by
  obtain ⟨Tag', D', Y', B', H', S, hret, plain, hch, valid, lower, freeIn, transverse, kept, room,
    ⟨jv, stored⟩, -, -⟩ := H.thickness_step_anchored calculus v hv power hp u law hlaw
  have kept' := kept calibrated
  refine ⟨Tag', D', Y', B', H', S, hret, plain, hch, valid, lower, freeIn, kept', room, ?_⟩
  intro k' free ρ pw order accuracy f g lim positive one roomH near
  have unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 :=
    positive.and (lim.eventually (ge_mem_nhds one_pos))
  have tend := (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop
  have unit' : ∀ᶠ a in atTop, 0 < (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) a ∧
      (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) a ≤ 1 := tend.eventually unit
  have room' := room free ρ pw (unit.mono fun _ h => ⟨h.1.le, h.2⟩) roomH
  -- growth of the stored width slot on the new cut balls
  have slotRoom : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ a in atTop,
      ∀ z ∈ region H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) pw
        (frozenSlice free H'.endpoint.anchors.point) c₀ a,
      z ∈ ((H'.packet (.base jv)).get rfl).core.realDomain := by
    obtain ⟨c₀, hc₀, ev⟩ := room'
    refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
    show z ∈ (Y' jv).core.realDomain
    rw [H'.slot_domain jv]
    exact ha hz
  have hv' : GrowIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint S.earlier) pw
      (frozenSlice free H'.endpoint.anchors.point) order 0 (fun _ => (Y' jv).value) :=
    H'.growIn_value (.base jv) rfl (H'.positive jv) order (lim.comp tend) (tend.eventually positive)
      _ slotRoom
  have conv : Tendsto (fun a => H'.endpoint.anchors.point a (Fin.castAdd K (Fin.last n))) atTop
      (𝓝 (Fin.append b u (Fin.last n))) :=
    tendsto_pi_nhds.mp B'.ordinary_converges (Fin.last n)
  have grow := growDIn_thickness_map (U := H'.endpoint.field.core.realDomain) order power
    (H.endpoint.inputAt H'.endpoint S.earlier) (Y' jv).value lower freeIn
    (fun x hx => (transverse x hx).trans (by rw [stored x hx]; rfl)) room'
    H'.endpoint.field.core.realDomain_open hv' conv unit'
  exact NearIn.pullback S.earlier kept' near grow one (frozenSlice_convex _ _)
    (Eventually.of_forall fun i => frozenSlice_anchor _ _ i) (Endpoint.frozen_into_of S.earlier kept' free free (fun _ => rfl))
    le_rfl unit

end StageHistory

#print axioms StageHistory.thickness_step_near

end Hilbert16.CleanRoom
