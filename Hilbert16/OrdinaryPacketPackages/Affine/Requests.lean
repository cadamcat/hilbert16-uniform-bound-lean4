import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapComp
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.Pending.RequirementMapMono
import Hilbert16.Blueprint.RequirementMaps
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-!
# Finite requests under an affine ordinary change

A new request is pushed to an old one by pulling its ordinary rooms back along
the inverse change and expanding its derivative words; an old request is pulled
back to a new one by the change itself and the words all of whose expansions it
requests. Every other control is unchanged.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {m n k : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- Push a new request to an old request; its ordinary domain requirements are mapped as its
room is (preimages under the inverse affine ordinary map). -/
def pushRequest (R : PacketRequest m n k c) : PacketRequest m n k b :=
  { requestWithRoom R (affineRoom c b L.symm R.ordinary) with
    derivatives := pushWords L R.derivatives
    derivatives_sublist := pushWords_sublistClosed L R.derivatives_sublist
    ordinaryDomainRequirements :=
      R.ordinaryDomainRequirements.map (complexAffineOrdinary c b L.symm ⁻¹' ·) }

/-- Pull an old request back to a new request; its ordinary domain requirements are mapped as its
room is (preimages under the affine ordinary map). -/
def pullRequest (R : PacketRequest m n k b) : PacketRequest m n k c :=
  { requestWithRoom R (affineRoom b c L R.ordinary) with
    derivatives := pullWords L R.derivatives
    derivatives_sublist := pullWords_sublistClosed L R.derivatives_sublist
    ordinaryDomainRequirements :=
      R.ordinaryDomainRequirements.map (complexAffineOrdinary b c L ⁻¹' ·) }

theorem pullWords_mono {S S' : Finset (List (ComplexDerivativeSlot (n + k)))} (h : S ⊆ S') :
    pullWords L S ⊆ pullWords L S' := by
  intro w hw
  rw [mem_pullWords] at hw ⊢
  exact ⟨hw.1.trans (Finset.sup_mono h), hw.2.trans h⟩

theorem affineRoom_mono {b c : Space n} {L : Space n ≃L[ℝ] Space n} {O O' : OrdinaryRoom n b}
    (hs : O'.smaller ⊆ O.smaller) (hl : O'.larger ⊆ O.larger) :
    (affineRoom b c L O').smaller ⊆ (affineRoom b c L O).smaller ∧
      (affineRoom b c L O').larger ⊆ (affineRoom b c L O).larger :=
  ⟨Set.preimage_mono hs, Set.preimage_mono hl⟩

variable {b c L}

theorem pushRequest_refines {A B : PacketRequest m n k c} (h : A.Refines B) :
    (pushRequest b c L A).Refines (pushRequest b c L B) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩
  exact ⟨h1, h2, pushWords_mono L h3, h4, h5, h6, h7, h8, h9, h10, h11,
    Set.preimage_mono hs, Set.preimage_mono hl, requirements_map_preimage_mono _ hreq⟩

theorem pullRequest_refines {A B : PacketRequest m n k b} (h : A.Refines B) :
    (pullRequest b c L A).Refines (pullRequest b c L B) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩
  exact ⟨h1, h2, pullWords_mono L h3, h4, h5, h6, h7, h8, h9, h10, h11,
    Set.preimage_mono hs, Set.preimage_mono hl, requirements_map_preimage_mono _ hreq⟩

theorem refines_pull_push (R : PacketRequest m n k c) :
    R.Refines (pullRequest b c L (pushRequest b c L R)) := by
  refine ⟨subset_rfl, subset_rfl, subset_pullWords_pushWords L R.derivatives,
    fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl,
    ?_, ?_, requirements_mem_map_preimage_of_leftInverse (complexAffineOrdinary b c L)
      (complexAffineOrdinary c b L.symm) (complexAffineOrdinary_left_inv b c L) fun _ h => h⟩
  · intro z hz
    change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L z) ∈ R.ordinary.smaller at hz
    rwa [complexAffineOrdinary_left_inv] at hz
  · intro z hz
    change complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L z) ∈ R.ordinary.larger at hz
    rwa [complexAffineOrdinary_left_inv] at hz

theorem push_pull_refines (R : PacketRequest m n k b) :
    (pushRequest b c L (pullRequest b c L R)).Refines R := by
  refine ⟨subset_rfl, subset_rfl, pushWords_pullWords_subset L R.derivatives,
    fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl,
    ?_, ?_, requirements_mem_of_mem_map_map_preimage (complexAffineOrdinary b c L)
      (complexAffineOrdinary c b L.symm) (complexAffineOrdinary_right_inv b c L)⟩
  · intro z hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ R.ordinary.smaller
    rwa [complexAffineOrdinary_right_inv]
  · intro z hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ R.ordinary.larger
    rwa [complexAffineOrdinary_right_inv]

end Hilbert16.OrdinaryPacketPackages
