import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.TrackingChange
/-! # The room of a layout across the free inputs outside a chosen family

A layout holds the free inputs of its base at their values at the anchors. Its
room across the free inputs outside a chosen family is a power ball about the
anchor in the independent coordinates at every value of those free inputs in a
power box about the anchor values, the chosen ones at the anchor. The original
free inputs alone give the room across the added free scales; the whole family
gives the room of the bounds. The rooms of the earlier charts at the slice of
the chosen family follow as they do from the bounds.
Source: `05-elimination.tex:84–98,387–400,425–435,495–506`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

namespace Layout

variable (L : Layout C e r)

/-- The room at every value of the free inputs of the base outside a chosen
family in a power box about the anchor values, the chosen ones at the anchor. -/
def RoomAcross {kF : ℕ} (fr : Fin kF → Fin X.k) (ρ : ℕ → ℝ) (π : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, ∀ g : Space X.k,
    (∀ j, g (fr j) = L.frozenValue a (fr j)) →
    (∀ j, dist (g j) (L.frozenValue a j) < c * ρ a ^ π) →
    ∀ z ∈ ball (L.anchor a) (c * ρ a ^ π), L.assembleAt g z ∈ E.field.core.realDomain

variable {L}

end Layout

end Hilbert16.CleanRoom
