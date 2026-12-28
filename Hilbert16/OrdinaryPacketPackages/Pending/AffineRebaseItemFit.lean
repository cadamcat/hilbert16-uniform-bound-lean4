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
/-! # Item domains across the affine rebase

The item part of the room fit of the transported rebase request (`Pending/AffineRebase.lean`), from
that of the base request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-- A point lies in the closure of a preimage under a homeomorphism exactly when its image lies in
the closure of the set. -/
private theorem mem_closure_preimage_affine (f : ComplexSpace n ≃ₜ ComplexSpace n)
    (s : Set (ComplexSpace n)) (x : ComplexSpace n) :
    x ∈ closure (f ⁻¹' s) ↔ f x ∈ closure s := by
  rw [← Set.mem_preimage, f.preimage_closure]

/-- If the closure of the preimage of `s` under the affine ordinary change lies in `V`, then the
closure of `s` lies in the preimage of `V` under the affine ordinary change of the other direction. -/
private theorem closure_larger_preimage_sub (s : Set (ComplexSpace n)) {V : Set (ComplexSpace n)}
    (hV : closure (complexAffineOrdinary c b L.symm ⁻¹' s) ⊆ V) :
    closure s ⊆ complexAffineOrdinary b c L ⁻¹' V := by
  intro x hx
  have hφ : complexAffineOrdinary b c L x ∈ closure (complexAffineOrdinary c b L.symm ⁻¹' s) := by
    refine (mem_closure_preimage_affine (complexAffineHomeomorph c b L.symm) _ _).mpr ?_
    show complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L x) ∈ closure s
    rw [complexAffineOrdinary_left_inv]
    exact hx
  exact hV hφ

/- Proof sketch. As `affine_pull_items_fit` (Pending/AffinePullItemFit.lean), with the room
`affineRoom c b L.symm R'.ordinary` on the base side and `R'.ordinary` on the affine side: the items of
`(pullRequest b c L R₀).withRoom R'.ordinary` and `pullRequest b c L R₂` are those of `R₀` and `R₂`
(`PacketRequest.withRoom`, `pullRequest`: `rfl`); `List.mem_map` gives `U = φ ⁻¹' V`; `hFit V`; and the
closure of `R'.ordinary.larger` maps into that of `complexAffineOrdinary c b L.symm ⁻¹' R'.ordinary.larger`
(`mem_closure_preimage_homeo` of AffineRebase.lean with `complexAffineOrdinary_left_inv`). -/
/-- The item part of the room fit of the transported rebase request.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
theorem affine_rebase_items_fit {C : PacketCore Tag F n b} {R₀ R₂ : PacketRequest m n k b}
    {R' : PacketRequest m n k c}
    (hFit : ∀ U, PacketRequest.NewItemDomain C (R₀.withRoom (affineRoom c b L.symm R'.ordinary)) R₂ U →
      closure (R₀.withRoom (affineRoom c b L.symm R'.ordinary)).ordinary.larger ⊆ U) :
    ∀ U, PacketRequest.NewItemDomain (affineCore b c L C)
        ((pullRequest b c L R₀).withRoom R'.ordinary) (pullRequest b c L R₂) U →
      closure ((pullRequest b c L R₀).withRoom R'.ordinary).ordinary.larger ⊆ U := by
  intro U hU
  unfold PacketRequest.NewItemDomain at hU
  rcases hU with ⟨t, ht, hnot, hmem⟩ | ⟨x, hx, hnot, hmem⟩ | ⟨u, hu, hnot, hmem⟩
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp
      (show U ∈ (C.transitionDomains t).map (fun W => complexAffineOrdinary b c L ⁻¹' W) from hmem)
    exact closure_larger_preimage_sub b c L _ (hFit V (Or.inl ⟨t, ht, hnot, hV⟩))
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp
      (show U ∈ (C.labelDomains x).map (fun W => complexAffineOrdinary b c L ⁻¹' W) from hmem)
    exact closure_larger_preimage_sub b c L _ (hFit V (Or.inr (Or.inl ⟨x, hx, hnot, hV⟩)))
  · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp
      (show U ∈ (C.useDomains u).map (fun W => complexAffineOrdinary b c L ⁻¹' W) from hmem)
    exact closure_larger_preimage_sub b c L _ (hFit V (Or.inr (Or.inr ⟨u, hu, hnot, hV⟩)))

end Hilbert16.OrdinaryPacketPackages
