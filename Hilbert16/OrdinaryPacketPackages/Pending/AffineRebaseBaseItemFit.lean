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
/-! # Item domains of the affine rebase's base later request

The item part of the room fit of the base later request of the affine rebase
(`Pending/AffineRebase.lean`), from that of the later request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-- If the closure of `S` lies in the preimage of `U` under the change from the target space to the
source space, then the closure of the preimage of `S` under the inverse change lies in `U`. -/
private theorem affine_rebase_closure_preimage (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    {S U : Set (ComplexSpace n)} (h : closure S ⊆ complexAffineOrdinary b c L ⁻¹' U) :
    closure (complexAffineOrdinary c b L.symm ⁻¹' S) ⊆ U := by
  have hsub : closure (complexAffineOrdinary c b L.symm ⁻¹' S) ⊆
      complexAffineOrdinary c b L.symm ⁻¹' closure S :=
    (complexAffineOrdinary_continuous c b L.symm).closure_preimage_subset S
  intro x hx
  have hx' : complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm x) ∈ U :=
    h (hsub hx)
  rwa [complexAffineOrdinary_right_inv] at hx'

/- Proof sketch. As `affine_join_items_fit` (Pending/AffineJoinItemFit.lean): the items of
`R₀.withRoom (joinRequest b c L R₀ R').ordinary` are those of `R₀`, those of the join are those of `R'`
(`joinRequest`, `pushRequest`), and `R₀` has the items of `pullRequest b c L R₀`; `hfit (φ ⁻¹' U)`; the room
of the join is `complexAffineOrdinary c b L.symm ⁻¹' R'.ordinary.larger` (`pushRequest`, `affineRoom`), and
`mem_closure_preimage_homeo` with `complexAffineOrdinary_right_inv` as in the requirement part of
`hFitBase` (AffineRebase.lean). -/
/-- The item part of the room fit of the affine rebase's base later request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
theorem affine_rebase_base_items_fit {C : PacketCore Tag F n b} {R₀ : PacketRequest m n k b}
    {R' : PacketRequest m n k c}
    (hfit : ∀ U, PacketRequest.NewItemDomain (affineCore b c L C)
        ((pullRequest b c L R₀).withRoom R'.ordinary) R' U →
      closure ((pullRequest b c L R₀).withRoom R'.ordinary).ordinary.larger ⊆ U) :
    ∀ U, PacketRequest.NewItemDomain C (R₀.withRoom (joinRequest b c L R₀ R').ordinary)
        (joinRequest b c L R₀ R') U →
      closure (R₀.withRoom (joinRequest b c L R₀ R').ordinary).ordinary.larger ⊆ U := by
  intro U hU
  show closure (complexAffineOrdinary c b L.symm ⁻¹' R'.ordinary.larger) ⊆ U
  apply affine_rebase_closure_preimage b c L
  apply hfit
  rcases hU with ⟨t, ht, hnot, hUt⟩ | ⟨x, hx, hnot, hUx⟩ | ⟨u, hu, hnot, hUu⟩
  · exact Or.inl ⟨t, ht, hnot, List.mem_map_of_mem hUt⟩
  · exact Or.inr (Or.inl ⟨x, hx, hnot, List.mem_map_of_mem hUx⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hnot, List.mem_map_of_mem hUu⟩)

end Hilbert16.OrdinaryPacketPackages
