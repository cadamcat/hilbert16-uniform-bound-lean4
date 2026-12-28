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
/-! # Item domains across the affine pullback

The affine core lists, for each item, the preimages under the affine ordinary change of the base
core's list (`affineCore`), and the pulled requests keep the items. A domain new for the pulled
later request over the pulled request comes from a domain new for the later request over the
request, and the room fit transfers through the affine homeomorphism.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/- Proof sketch. `rintro U (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)`: the pulled requests
have the transitions, label pairs and uses of `R`, `R'` (`pullRequest`, `requestWithRoom`: `rfl`), and the
affine core's list of the item is `(C.… item).map (complexAffineOrdinary b c L ⁻¹' ·)`
(`affineCore`), so `List.mem_map` gives `U = φ ⁻¹' V` with `V` in the base list, `φ := complexAffineOrdinary
b c L`. `h V` (the same item disjunct) gives `closure R.ordinary.larger ⊆ V`. The pulled room is
`(complexAffineHomeomorph b c L) ⁻¹' R.ordinary.larger` (`affineRoom`), its closure is the preimage of the
closure (`Homeomorph.preimage_closure`), so `closure … ⊆ φ ⁻¹' V = U`, as in `affine_pull_roomFits`
(Pending/AffineForwardFamilies.lean). -/
/-- The closure of a preimage under the affine ordinary change lies in the preimage of any set that
contains the closure of the original set: the change is a homeomorphism, so it commutes with
closure. -/
private theorem closure_affinePreimage_subset {S V : Set (ComplexSpace n)}
    (hS : closure S ⊆ V) :
    closure (complexAffineOrdinary b c L ⁻¹' S) ⊆ complexAffineOrdinary b c L ⁻¹' V := by
  have hcl : closure (complexAffineOrdinary b c L ⁻¹' S) =
      complexAffineOrdinary b c L ⁻¹' closure S :=
    ((complexAffineHomeomorph b c L).preimage_closure S).symm
  rw [hcl]
  exact Set.preimage_mono hS

/-- The item part of the room fit of the pulled requests.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem affine_pull_items_fit {C : PacketCore Tag F n b} {R R' : PacketRequest m n k b}
    (h : ∀ U, PacketRequest.NewItemDomain C R R' U → closure R.ordinary.larger ⊆ U) :
    ∀ U, PacketRequest.NewItemDomain (affineCore b c L C) (pullRequest b c L R)
        (pullRequest b c L R') U →
      closure (pullRequest b c L R).ordinary.larger ⊆ U := by
  rintro U (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact closure_affinePreimage_subset b c L (h V (Or.inl ⟨t, ht, hnot, hV⟩))
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact closure_affinePreimage_subset b c L (h V (Or.inr (Or.inl ⟨x, hx, hnot, hV⟩)))
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
    exact closure_affinePreimage_subset b c L (h V (Or.inr (Or.inr ⟨u, hu, hnot, hV⟩)))

end Hilbert16.OrdinaryPacketPackages
