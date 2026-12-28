import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.PacketCalculus.RoomCut
/-!
# Leaf-room cuts are monotone in the request

Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:90–109,157–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `leafRoomRequest V R` is `R` with room `OrdinaryRoom.cut R.ordinary (requestRadius V R) _`
(LeafRoom.lean:98–101). `requestRadius V R` is a `min` over `R.labels.toList` of `labelRadius V`, starting
from `1` (LeafRoom.lean:54–59): more labels give a smaller radius (prove `requestRadius V R ≤ labelRadius V x`
for `x ∈ R.labels` and `requestRadius V R ≤ 1` by induction on the list, and conclude
`requestRadius V R ≤ requestRadius V L` from `L.labels ⊆ R.labels` by the same induction on `L`'s list).
The cut room's boxes are the boxes of the room intersected with balls of a radius monotone in `ρ`, so a
smaller room and a smaller radius give smaller boxes. Every other conjunct of `h : L.Refines R` passes
unchanged. Then `leafRoomRequestAll_mono` by induction on the list of atlases.
Source: 03-separation.tex:91–112; 04-calculus.tex:157–158. -/
/-- A minimum over a list, starting from `1`, lies below the value at each member. -/
private theorem foldrMin_le_of_mem {α : Type} (f : α → ℝ) {x : α} :
    ∀ {l : List α}, x ∈ l → (l.map f).foldr min 1 ≤ f x := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons y l ih =>
    intro h
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hl)

/-- A minimum over a list, starting from `1`, lies below `1`. -/
private theorem foldrMin_le_one {α : Type} (f : α → ℝ) (l : List α) :
    (l.map f).foldr min 1 ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (min_le_right _ _).trans ih

/-- Shrinking the list raises the minimum: if every member of `L` lies in `l`, the minimum
over `l` is at most the minimum over `L`. -/
private theorem foldrMin_anti {α : Type} (f : α → ℝ) (l : List α) :
    ∀ L : List α, (∀ x ∈ L, x ∈ l) → (l.map f).foldr min 1 ≤ (L.map f).foldr min 1
  | [], _ => foldrMin_le_one f l
  | x :: L, h => by
    rw [List.map_cons, List.foldr_cons]
    exact le_min (foldrMin_le_of_mem f (h x (List.mem_cons.mpr (Or.inl rfl))))
      (foldrMin_anti f l L fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

/-- A request with more labels has a request radius at most that of a request with fewer
labels. -/
private theorem requestRadius_anti_labels (V : PacketAtlas Tag F n b) {L R : PacketRequest m n k b}
    (h : L.labels ⊆ R.labels) : requestRadius V R ≤ requestRadius V L := by
  unfold requestRadius
  exact foldrMin_anti (labelRadius V) R.labels.toList L.labels.toList
    (fun x hx => Finset.mem_toList.mpr (h (Finset.mem_toList.mp hx)))

/-- A leaf-room cut is monotone in the request.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:157–158. -/
theorem leafRoomRequest_mono (V : PacketAtlas Tag F n b) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (leafRoomRequest V L).Refines (leafRoomRequest V R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have hr : requestRadius V R ≤ requestRadius V L := requestRadius_anti_labels V h1
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, h14⟩
  · show R.ordinary.smaller ∩ Metric.ball (germPoint b) (requestRadius V R) ⊆
      L.ordinary.smaller ∩ Metric.ball (germPoint b) (requestRadius V L)
    exact Set.inter_subset_inter h12 (Metric.ball_subset_ball hr)
  · show R.ordinary.larger ∩ Metric.ball (germPoint b) (2 * requestRadius V R) ⊆
      L.ordinary.larger ∩ Metric.ball (germPoint b) (2 * requestRadius V L)
    exact Set.inter_subset_inter h13 (Metric.ball_subset_ball (by linarith))

/-- Successive leaf-room cuts are monotone in the request (from `leafRoomRequest_mono`, by
induction on the list). Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:157–158. -/
theorem leafRoomRequestAll_mono (Vs : List (PacketAtlas Tag F n b)) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (leafRoomRequestAll Vs L).Refines (leafRoomRequestAll Vs R) := by
  induction Vs with
  | nil => exact h
  | cons V Vs ih => exact leafRoomRequest_mono V ih

end Hilbert16.OwningSymbols
