import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-!
# Ordinary rooms inside the terminal coefficient domains

A terminal raw of an atlas is its ordinary coefficient on the coefficient's
domain. A request whose ordinary room lies in a fixed ball inside the domains of
the coefficients of its terminal labels keeps every terminal jet bounded along
its tests, by compactness of the closed ball. The ball shrinks with the set of
terminal labels, so that later requests refine earlier ones.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:90–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The complex point of the ordinary germ. -/
def germPoint (b : Space n) : ComplexSpace n := fun j => (b j : ℂ)

open Classical in
/-- A radius whose triple closed ball around the germ point lies in `D` (or `1`). -/
def domainRadius (b : Space n) (D : Set (ComplexSpace n)) : ℝ :=
  if h : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b) (3 * r) ⊆ D then h.choose else 1

open Classical in
/-- The radius of a label: for a terminal label, that of its coefficient domain. -/
def labelRadius (V : PacketAtlas Tag F n b) (x : Bool × PacketLabel m) : ℝ :=
  if h : x.2.1.val = m then
    domainRadius b (V.coefficient x.1 (fun j => x.2.2 ⟨j.val, by have := j.isLt; omega⟩)).domain
  else 1

/-- The radius of a request: the least radius of its labels, at most `1`. -/
def requestRadius (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) : ℝ :=
  (R.labels.toList.map (labelRadius V)).foldr min 1

theorem domainRadius_pos (b : Space n) (D : Set (ComplexSpace n)) : 0 < domainRadius b D := by
  unfold domainRadius
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

theorem labelRadius_pos (V : PacketAtlas Tag F n b) (x : Bool × PacketLabel m) :
    0 < labelRadius V x := by
  unfold labelRadius
  split_ifs
  · exact domainRadius_pos _ _
  · exact one_pos

theorem requestRadius_pos (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    0 < requestRadius V R := by
  unfold requestRadius
  induction R.labels.toList with
  | nil => exact one_pos
  | cons x l ih => exact lt_min (labelRadius_pos V x) ih

/-- An ordinary room cut down to the balls of radius `ρ` and `2ρ` around the germ. -/
abbrev OrdinaryRoom.cut (O : OrdinaryRoom n b) (ρ : ℝ) (hρ : 0 < ρ) : OrdinaryRoom n b :=
  Hilbert16.PacketCalculus.ordinaryRoomCut O ρ hρ

/-- The request with its ordinary room inside the terminal coefficient domains of
the atlas `V` at its terminal labels. -/
def leafRoomRequest (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  { R with ordinary := OrdinaryRoom.cut R.ordinary (requestRadius V R) (requestRadius_pos V R) }

theorem leafRoomRequest_refines (V : PacketAtlas Tag F n b) (R : PacketRequest m n k b) :
    R.Refines (leafRoomRequest V R) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_rfl, le_rfl, le_rfl, Set.inter_subset_left, Set.inter_subset_left, fun _ h => h⟩

end Hilbert16.OwningSymbols
