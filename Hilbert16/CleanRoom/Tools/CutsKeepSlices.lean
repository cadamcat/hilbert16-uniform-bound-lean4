import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Explicit cuts which keep the slices about their anchors

An explicit cut keeps the slices about its anchors when, for one fixed radius,
from some index on, every free point of the chart's free room whose original
free inputs are those of the anchor and whose free inputs lie within the radius
of the anchor's lies in the cut. The clause is a predicate on the history, by
recursion; the constructor of the cut is unchanged.

A cut to the union of the unit balls about the selected anchors keeps them. A
cut intersected with a set keeps them when that set holds the slices of the
free room. A replay of an old cut, the preimage of the old cut in the new free
room, keeps them when the old cut does and the old free room holds the slices
about the old anchors, since the retention carries the original free inputs of
the new chart to those of the old one.
Source: `05-elimination.tex:624–626`, `04-calculus.tex:1121–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The slice box of radius `R` about a point of free inputs, with the original
free inputs fixed. -/
def sliceBox {k₀ k : ℕ} (free : Fin k₀ → Fin k) (y : Space k) (R : ℝ) : Set (Space k) :=
  {v | dist v y < R ∧ ∀ i, v (free i) = y (free i)}

/-- A free set keeps the slices of one radius about a sequence of free points
inside a free room, from some index on. -/
def KeepsSlices {k₀ k : ℕ} (free : Fin k₀ → Fin k) (room W : Set (Space k)) (y : ℕ → Space k) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop, room ∩ sliceBox free (y a) R ⊆ W

variable {k₀ k kE kD : ℕ}

/-- A smaller radius gives a smaller slice. -/
theorem sliceBox_mono {free : Fin k₀ → Fin k} {y : Space k} {R R' : ℝ} (h : R' ≤ R) :
    sliceBox free y R' ⊆ sliceBox free y R :=
  fun _ hv => ⟨hv.1.trans_le h, hv.2⟩

/-- A cut to the union of the unit balls about the selected anchors keeps the
slices. -/
theorem keepsSlices_of_ballUnion {free : Fin k₀ → Fin k} {room W : Set (Space k)} {y : ℕ → Space k}
    (h : room ∩ ⋃ a : ℕ, ball (y a) 1 ⊆ W) : KeepsSlices free room W y :=
  ⟨1, one_pos, Eventually.of_forall fun a _ hv => h ⟨hv.1, mem_iUnion.mpr ⟨a, mem_ball.mpr hv.2.1⟩⟩⟩

/-- A cut intersected with a set which holds the slices of the free room keeps
them. -/
theorem KeepsSlices.inter {free : Fin k₀ → Fin k} {room W S : Set (Space k)} {y : ℕ → Space k}
    (h : KeepsSlices free room W y) (hS : KeepsSlices free room S y) : KeepsSlices free room (W ∩ S) y := by
  obtain ⟨R₁, h₁, e₁⟩ := h
  obtain ⟨R₂, h₂, e₂⟩ := hS
  refine ⟨min R₁ R₂, lt_min h₁ h₂, ?_⟩
  filter_upwards [e₁, e₂] with a a₁ a₂ v hv
  exact ⟨a₁ ⟨hv.1, sliceBox_mono (min_le_left _ _) hv.2⟩, a₂ ⟨hv.1, sliceBox_mono (min_le_right _ _) hv.2⟩⟩

/-- A cut keeps the slices of a smaller free room. -/
theorem KeepsSlices.of_room {free : Fin k₀ → Fin k} {room room' W : Set (Space k)} {y : ℕ → Space k}
    (h : KeepsSlices free room W y) (sub : room' ⊆ room) : KeepsSlices free room' W y := by
  obtain ⟨R, hR, e⟩ := h
  exact ⟨R, hR, e.mono fun _ ha v hv => ha ⟨sub hv.1, hv.2⟩⟩

/-- A replay of an old cut keeps the slices: the new cut is the preimage of the
old one in the new free room, the old cut keeps the slices of the old free room,
and the old free room holds the slices about the old anchors. -/
theorem keepsSlices_replay {freeE : Fin k₀ → Fin kE} {freeD : Fin k₀ → Fin kD} (π : Fin kE → Fin kD)
    (oldFree : ∀ i, π (freeE i) = freeD i)
    {roomE W : Set (Space kE)} {roomD : Set (Space kD)} {x : ℕ → Space kE} {y : ℕ → Space kD}
    {sub : ℕ → ℕ} (hsub : Tendsto sub atTop atTop)
    (hit : ∀ᶠ a in atTop, (fun j => y a (π j)) = x (sub a))
    (old : KeepsSlices freeE roomE W x)
    (oldRoom : ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop, sliceBox freeE (x a) R ⊆ roomE) :
    KeepsSlices freeD roomD (roomD ∩ (fun v => v ∘ π) ⁻¹' W) y := by
  obtain ⟨R₁, h₁, e₁⟩ := old
  obtain ⟨R₂, h₂, e₂⟩ := oldRoom
  refine ⟨min R₁ R₂, lt_min h₁ h₂, ?_⟩
  filter_upwards [hit, hsub.eventually e₁, hsub.eventually e₂] with a ha a₁ a₂ v hv
  refine ⟨hv.1, ?_⟩
  have near : dist (v ∘ π) (x (sub a)) < min R₁ R₂ := by
    rw [← ha]
    refine (dist_pi_lt_iff (lt_min h₁ h₂)).mpr fun j => ?_
    exact (dist_le_pi_dist v (y a) (π j)).trans_lt hv.2.1
  have fixed : ∀ i, (v ∘ π) (freeE i) = x (sub a) (freeE i) := by
    intro i
    rw [← ha]
    change v (π (freeE i)) = y a (π (freeE i))
    rw [oldFree i]
    exact hv.2.2 i
  have inRoom : v ∘ π ∈ roomE :=
    a₂ ⟨near.trans_le (min_le_right _ _), fixed⟩
  exact a₁ ⟨inRoom, near.trans_le (min_le_left _ _), fixed⟩

namespace StageChain

variable {T Tag : Type} {m₀ n₀ m n d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {free : Fin k₀ ↪o Fin k}

/-- Every explicit cut of the history keeps the slices about its anchors: for
one radius, from some index on, every free point of the free room whose original
free inputs are those of the anchor and whose free inputs lie within the radius
of the anchor's lies in the cut. -/
def cutsKeepSlices : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d+1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _,_,_,_,_,_,.start _ _ => True
  | _,_,_,_,_,_,.absorb H _ _ _ _ _ _ => cutsKeepSlices H
  | _,_,_,_,_,_,.move H _ _ _ => cutsKeepSlices H
  | _,_,_,_,_,_,.implicit H _ _ _ _ _ _ _ => cutsKeepSlices H
  | _,_,_,_,_,_,.adjust H _ _ _ _ => cutsKeepSlices H
  | _,_,_,_,_,_,.narrow (Y := Y) (B := B) H _ W _ _ => cutsKeepSlices H ∧
      KeepsSlices free (Y 0).core.freeDomain W (fun a => (Y 0).freeInput (B.point a))
  | _,_,_,_,_,_,.subsequence H _ _ => cutsKeepSlices H

end StageChain

#print axioms sliceBox_mono
#print axioms keepsSlices_of_ballUnion
#print axioms KeepsSlices.inter
#print axioms KeepsSlices.of_room
#print axioms keepsSlices_replay

end Hilbert16.CleanRoom
