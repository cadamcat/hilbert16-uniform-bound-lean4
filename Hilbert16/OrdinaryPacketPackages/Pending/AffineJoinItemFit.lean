import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Item domains across the affine join

The base later request of the affine transport has the items of the later request
(`joinRequest`, `pushRequest`). A domain new for it over the base request is listed by the base
core for an item that the later request adds over the pulled base request; the affine core lists
its preimage, and the room fit transfers through the affine homeomorphism.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/- Proof sketch. `rintro U (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)`: the join request
on the room of `R` has the transitions, label pairs and uses of `R₁` (`requestWithRoom`, `joinRequest`,
`pushRequest`: `rfl`), and `R` has those of `pullRequest b c L R`. So the item is new for `R₁` over the
pulled request, and `φ ⁻¹' U` (`φ := complexAffineOrdinary b c L`) is in the affine core's list of it
(`affineCore`, `List.mem_map_of_mem`). `hFit (φ ⁻¹' U)` gives `closure (pullRequest b c L R).ordinary.larger
⊆ φ ⁻¹' U`. With `ψ := complexAffineOrdinary c b L.symm` (`complexAffineOrdinary_right_inv`), as in
`affine_join_requirements_fit`: `closure R.ordinary.larger ⊆ ψ ⁻¹' (φ ⁻¹' U) = U`. -/
/-- The item part of the room fit of the affine base later request.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem affine_join_items_fit {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {R₁ : PacketRequest m n k c}
    (hFit : ∀ U, PacketRequest.NewItemDomain (affineCore b c L C) (pullRequest b c L R) R₁ U →
      closure (pullRequest b c L R).ordinary.larger ⊆ U) :
    ∀ U, PacketRequest.NewItemDomain C R
        (requestWithRoom (joinRequest b c L R R₁) R.ordinary) U →
      closure R.ordinary.larger ⊆ U := by
  intro U hU
  -- The item is new for the pulled request, with the preimage of its list entry.
  have key : PacketRequest.NewItemDomain (affineCore b c L C) (pullRequest b c L R) R₁
      (complexAffineOrdinary b c L ⁻¹' U) := by
    rcases hU with ⟨t, ht, hnot, hUt⟩ | ⟨x, hx, hnot, hUx⟩ | ⟨u, hu, hnot, hUu⟩
    · exact Or.inl ⟨t, ht, hnot, List.mem_map.mpr ⟨U, hUt, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨x, hx, hnot, List.mem_map.mpr ⟨U, hUx, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨u, hu, hnot, List.mem_map.mpr ⟨U, hUu, rfl⟩⟩)
  have hcl : closure (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger) ⊆
      complexAffineOrdinary b c L ⁻¹' U := hFit _ key
  -- Transfer back through the inverse affine change, as in `affine_join_requirements_fit`.
  have hψ : Continuous (complexAffineOrdinary c b L.symm) :=
    complexAffineOrdinary_continuous c b L.symm
  have hA : complexAffineOrdinary c b L.symm ⁻¹'
      (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger) = R.ordinary.larger := by
    ext z
    simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
  have hB : complexAffineOrdinary c b L.symm ⁻¹'
      (complexAffineOrdinary b c L ⁻¹' U) = U := by
    ext z
    simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
  have hsub : closure (complexAffineOrdinary c b L.symm ⁻¹'
      (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger)) ⊆
      complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' U) :=
    (closure_minimal
      (Set.preimage_mono (subset_closure (s := complexAffineOrdinary b c L ⁻¹' R.ordinary.larger)))
      (isClosed_closure.preimage hψ)).trans (Set.preimage_mono hcl)
  rw [hA, hB] at hsub
  exact hsub

end Hilbert16.OrdinaryPacketPackages
