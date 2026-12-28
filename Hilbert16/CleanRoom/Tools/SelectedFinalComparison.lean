import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenProjection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
/-! # The final comparison on a selected real product

The original final comparison supplies a power room after fixing
the original free coordinates. Restricting the real product while
retaining that room preserves its exact two maps and their
differentiated comparison at every selected anchor.
Source: `05-elimination.tex:319–332,425–435,636–673,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}
  {ρ : ℕ → ℝ} {power order accuracy : ℕ}

namespace Segment

theorem freezeAt_eq_freezeTo (V : Segment X I E) (q x : Space (E.n+E.k)) :
    V.freezeAt E q x = freezeTo V.oldFree q x := by
  classical
  funext i
  simp only [freezeAt,freezeTo]
  have eq : (∃ j, i.val = E.n+(V.retention.free j).val) ↔
      i ∈ frozenIndex V.oldFree := by
    unfold frozenIndex
    constructor
    · rintro ⟨j,h⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Fin.ext h.symm⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨j,rfl⟩
  by_cases h : ∃ j, i.val=E.n+(V.retention.free j).val
  · rw [if_pos h,if_pos (eq.mp h)]
  · rw [if_neg h,if_neg (fun mem => h (eq.mpr mem))]

end Segment

namespace LiftRequest

variable {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

set_option backward.isDefEq.respectTransparency false in
/-- The selected domain retains the original final comparison,
including admission of every point in its fixed-free power ball. -/
theorem compareAt.final_selected_product (h : R.compareAt V D E ρ power order accuracy)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ V.hitScale ρ i)
    (keepRoom : RoomIn E.anchors.point (V.hitScale ρ) power (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain → RoomIn E.anchors.point (V.hitScale ρ) power
        (frozenSlice V.oldFree E.anchors.point) (productSet O F₀)) :
    R.compareAt (V.extend (E.readingSegment hs cut points)) D (E.selectedCut hs cut points).endpoint ρ power order accuracy := by
  let S := E.readingSegment hs cut points
  let Z := (E.selectedCut hs cut points).endpoint
  let G := V.extend S
  obtain ⟨old,new,tail,p,proj,retains,positions,c,K,hc,hK,ev⟩ := h
  have self : V.hitAt E tail = E.anchors.point := by
    funext a
    change E.inputAt E tail (E.anchors.point a) = _
    rw [E.inputAt_self tail]
    rfl
  rw [self] at ev
  have room : RoomIn E.anchors.point (V.hitScale ρ) power (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain := by
    refine ⟨c,hc,?_⟩
    filter_upwards [ev] with a ha x hx
    have read := (ha x hx.1).1.1
    rw [V.freezeAt_eq_freezeTo,freezeTo_of_mem _ hx.2] at read
    exact read
  obtain ⟨c₀,hc₀,inside⟩ := keepRoom room
  have map : I.inputAt Z (new.trans S.earlier) = I.inputAt E new := by
    rw [Endpoint.inputAt_trans new S.earlier,show E.inputAt Z S.earlier = id from (E.readingSegment_maps hs cut points).1]
    rfl
  have actual : Z.inputAt Z (Or.inl rfl) = id := Z.inputAt_self _
  let p' : CommonInputs D Z R.mode.fresh := ⟨p.ordinary,p.count,p.base,p.free⟩
  have anchor (a : ℕ) : G.hitAt Z (Or.inl rfl) a = E.anchors.point (s a) := by
    change Z.inputAt Z _ (Z.anchors.point a) = _
    rw [actual]
    rfl
  have scale := V.hitScale_selected_product hs cut points (ρ := ρ)
  refine ⟨old,new.trans S.earlier,Or.inl rfl,p',proj,retains,positions,min c c₀,K,lt_min hc hc₀,hK,?_⟩
  rw [scale]
  filter_upwards [hs.tendsto_atTop.eventually ev,hs.tendsto_atTop.eventually inside,
    hs.tendsto_atTop.eventually nonneg] with a ha hi hn
  dsimp only [Function.comp_apply]
  rw [anchor,map]
  intro x hx
  have oldInside : x ∈ ball (E.anchors.point (s a)) (c * V.hitScale ρ (s a)^power) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hn _)) hx
  obtain ⟨admitted,cmp⟩ := ha x oldInside
  have belongs : G.freezeAt Z (E.anchors.point (s a)) x ∈ productSet O F₀ := by
    change V.freezeAt E (E.anchors.point (s a)) x ∈ _
    rw [V.freezeAt_eq_freezeTo]
    refine hi ⟨?_,freezeTo_mem _ _ _⟩
    exact (dist_freezeTo_le _ _ _).trans_lt
      (mem_ball.mp (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hn _)) hx))
  exact ⟨⟨belongs,admitted.2⟩,cmp⟩

#print axioms compareAt.final_selected_product

end LiftRequest
end Hilbert16.CleanRoom
