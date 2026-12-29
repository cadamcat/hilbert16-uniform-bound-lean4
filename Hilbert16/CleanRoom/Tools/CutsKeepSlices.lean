import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.PolynomialCore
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

end Hilbert16.CleanRoom
