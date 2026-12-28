import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Ordinary domain requirements of pulled requests

A pulled request carries the requirements of the old request pulled back by the affine ordinary
map (`pullRequest`), as its room. The requirement half of a room fit of two old requests therefore
transfers to the pulled requests through the affine homeomorphism.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {m n k : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/- Proof sketch. With `φ := complexAffineOrdinary b c L`: a requirement of `pullRequest b c L R'` is
`φ ⁻¹' V` with `V` a requirement of `R'` (`List.mem_map`); `V` is not a requirement of `R`, else `φ ⁻¹' V`
would be one of `pullRequest b c L R`; so `closure R.ordinary.larger ⊆ V` by `h`, and
`closure (φ ⁻¹' R.ordinary.larger) ⊆ φ ⁻¹' closure R.ordinary.larger ⊆ φ ⁻¹' V` (`φ` continuous:
`complexAffineOrdinary_continuous`, or `(complexAffineHomeomorph b c L).preimage_closure`). -/
/-- The requirement part of the room fit of pulled requests.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem affine_pull_requirements_fit {R R' : PacketRequest m n k b}
    (h : ∀ U ∈ R'.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements →
      closure R.ordinary.larger ⊆ U) :
    ∀ U ∈ (pullRequest b c L R').ordinaryDomainRequirements,
      U ∉ (pullRequest b c L R).ordinaryDomainRequirements →
        closure (pullRequest b c L R).ordinary.larger ⊆ U := by
  intro U hU hUnot
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
  have hVnot : V ∉ R.ordinaryDomainRequirements := fun hVR =>
    hUnot (List.mem_map.mpr ⟨V, hVR, rfl⟩)
  have hcl : closure R.ordinary.larger ⊆ V := h V hV hVnot
  show closure (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger) ⊆
    complexAffineOrdinary b c L ⁻¹' V
  exact ((complexAffineOrdinary_continuous b c L).closure_preimage_subset _).trans
    (Set.preimage_mono hcl)

end Hilbert16.OrdinaryPacketPackages
