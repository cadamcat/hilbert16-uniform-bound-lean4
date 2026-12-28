import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackedRegime
/-! # The finite comparison on the selected product

After restricting the lifted chart, the comparison still uses
the same slots and monomials at the selected indices. Their
evaluations and the power exponents are unchanged.
Source: `05-elimination.tex:233–245,254–269,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n f pw budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E J : Endpoint source}
  {s t : ℕ → ℕ} {U : Set (Space E.n)} {W : Set (Space E.k)}
  {σ : Fin J.n → Fin E.n} {τ : Fin J.k → Fin E.k} {free : Fin f → Fin E.k}
  {ρ : ℕ → ℝ} {γ : Fin cnt → Space J.m}

theorem SlotsTrack.selected_cut
    (h : SlotsTrack J.slots J.anchors E.slots E.anchors σ τ free ρ t pw budget γ)
    (hs : StrictMono s) (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)
    (room : RoomIn (E.anchors.point ∘ s) (ρ ∘ s) pw
      (frozenSlice free (E.anchors.point ∘ s)) (productSet U W)) :
    let Z := (E.selectedCut hs cut points).endpoint
    SlotsTrack J.slots J.anchors Z.slots Z.anchors σ τ free (ρ ∘ s) (t ∘ s) pw budget γ := by
  obtain ⟨slots, monos, tr, _, center, base, monomial⟩ := h
  have ht := hs.tendsto_atTop
  refine ⟨slots, monos, ⟨tr.1.comp ht, tr.2.1.comp ht, fun ε he => ht.eventually (tr.2.2 ε he)⟩,
    room, center.reindex ht, ?_, ?_⟩
  · intro o a le j
    exact ⟨(base o a le j).1.reindex ht, (base o a le j).2.reindex ht⟩
  · intro o a le j
    exact ⟨(monomial o a le j).1.reindex ht, (monomial o a le j).2.reindex ht⟩

#print axioms SlotsTrack.selected_cut

end Hilbert16.CleanRoom
