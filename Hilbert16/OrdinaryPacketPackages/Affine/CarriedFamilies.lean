import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Carried families under an affine change of the ordinary inputs

The free path, the angular rooms and the backgrounds of a carried family stay. Its ordinary inputs and their
Taylor controls are changed by one fixed affine map.
Source: `04-calculus.tex:34–77,185–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The chart after an affine change of the ordinary inputs. Source: `04-calculus.tex:34–41,185–241`. -/
def FamilyCarrier.pull (b c : Space n) (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b} (V : FamilyCarrier C) :
    FamilyCarrier (affineCore b c L C) where
  room := affinePacketInput k b c L ⁻¹' V.room
  background x := V.background (affinePacketInput k b c L x)
  agrees := fun x hx common => V.agrees _ hx common
  reached := fun x S admissible converges saturated scales backgrounds => by
    refine V.reached (fun q => affinePacketInput k b c L (x q)) S admissible ?_ saturated scales backgrounds
    have limit := ((affineOrdinaryMap_continuous b c L).tendsto c).comp converges
    rw [affineOrdinaryMap_base] at limit
    refine limit.congr fun q => ?_
    exact (affinePacketInput_ordinary_block (b := b) (c := c) (L := L) (x q)).symm
  sidePower := V.sidePower
  side_room := V.side_room

/-- The original chart carries the pushed families. Source: `04-calculus.tex:46–77,185–241`. -/
theorem FamilyCarrier.Carries.push {V : FamilyCarrier C} {c : Space n} {L : Space n ≃L[ℝ] Space n}
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F c (pullRequest b c L W) ι}
    (h : (V.pull b c L).Carries A) : V.Carries (pushControlled b c L A) := by
  refine ⟨h.tuned, h.side_power, fun i t past => ?_, h.taylor.map fun T =>
    affinePushTaylorControl L A C.firstBand C.firstBand_zero _ T⟩
  have input : affinePacketInput k b c L (Fin.append ((A.test i).ordinary.real_reference t)
      (fun j => (Complex.exp ((A.test i).path.freeLog t j)).re)) =
      Fin.append (((pushControlled b c L A).test i).ordinary.real_reference t)
        (fun j => (Complex.exp (((pushControlled b c L A).test i).path.freeLog t j)).re) := by
    funext x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · rw [affinePacketInput_ordinary, Fin.append_left]
      simp only [Fin.append_left]
      rfl
    · rw [affinePacketInput_free, Fin.append_right, Fin.append_right]
      rfl
  obtain ⟨inside, equal⟩ := h.references i t past
  exact ⟨input ▸ inside, equal.trans (congrArg V.background input)⟩

#print axioms FamilyCarrier.Carries.push

end Hilbert16.Blueprint
