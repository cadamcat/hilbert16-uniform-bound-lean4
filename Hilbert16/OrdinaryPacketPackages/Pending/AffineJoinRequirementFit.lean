import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Plans
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Ordinary domain requirements across the affine join

The base later request of the affine transport carries the requirements of the later request
pulled back by the inverse affine map (`pushRequest`). A requirement new for it over the base
request comes from a requirement new for the later request over the pulled base request, and the
room fit transfers through the affine homeomorphism.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages
open Set Filter
open Hilbert16.Blueprint

variable {m n k : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/- Proof sketch. Write `φ := complexAffineOrdinary b c L` and `ψ := complexAffineOrdinary c b L.symm`
(`complexAffineOrdinary_left_inv`, `complexAffineOrdinary_right_inv`: inverse maps, both continuous by
`complexAffineOrdinary_continuous`). The requirements of the join request are `ψ ⁻¹' V` for
`V ∈ R₁.ordinaryDomainRequirements` (`requestWithRoom`, `joinRequest`, `pushRequest`, `List.mem_map`).
If `V` were `φ ⁻¹' W` with `W` a requirement of `R`, then `ψ ⁻¹' V = W` (`Set.ext`, right inverse) would
be a requirement of `R`, against `hnot`; so `V` is not a requirement of the pulled request, and `hFit`
gives `closure (φ ⁻¹' R.ordinary.larger) ⊆ V`. Then `R.ordinary.larger = ψ ⁻¹' (φ ⁻¹' R.ordinary.larger)`
(right inverse), and `closure (ψ ⁻¹' A) ⊆ ψ ⁻¹' closure A` for the continuous `ψ`
(`ContinuousOn.preimage_closure`-type fact, `closure_minimal` with `isClosed_closure.preimage`), so
`closure R.ordinary.larger ⊆ ψ ⁻¹' V = U`. -/
/-- The requirement part of the room fit of the affine base later request.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem affine_join_requirements_fit {R : PacketRequest m n k b} {R₁ : PacketRequest m n k c}
    (hFit : ∀ U ∈ R₁.ordinaryDomainRequirements,
      U ∉ (pullRequest b c L R).ordinaryDomainRequirements →
        closure (pullRequest b c L R).ordinary.larger ⊆ U) :
    ∀ U ∈ (requestWithRoom (joinRequest b c L R R₁) R.ordinary).ordinaryDomainRequirements,
      U ∉ R.ordinaryDomainRequirements → closure R.ordinary.larger ⊆ U := by
  intro U hU hnot
  have hU' : U ∈ R₁.ordinaryDomainRequirements.map (fun V => complexAffineOrdinary c b L.symm ⁻¹' V) :=
    hU
  obtain ⟨V, hV, hUV⟩ := List.mem_map.mp hU'
  subst hUV
  -- If `V` were a pulled requirement `φ ⁻¹' W`, the join requirement would be `W` itself.
  have hVnot : V ∉ (pullRequest b c L R).ordinaryDomainRequirements := by
    intro hmem
    have hmem' : V ∈ R.ordinaryDomainRequirements.map
        (fun W => complexAffineOrdinary b c L ⁻¹' W) := hmem
    obtain ⟨W, hW, hWV⟩ := List.mem_map.mp hmem'
    subst hWV
    apply hnot
    have hpre : complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' W) = W := by
      ext z
      simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
    show complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' W) ∈
      R.ordinaryDomainRequirements
    rw [hpre]
    exact hW
  have hcl : closure (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger) ⊆ V :=
    hFit V hV hVnot
  have hψ : Continuous (complexAffineOrdinary c b L.symm) :=
    complexAffineOrdinary_continuous c b L.symm
  have hA : complexAffineOrdinary c b L.symm ⁻¹'
      (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger) = R.ordinary.larger := by
    ext z
    simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
  have hsub : closure (complexAffineOrdinary c b L.symm ⁻¹'
      (complexAffineOrdinary b c L ⁻¹' R.ordinary.larger)) ⊆
      complexAffineOrdinary c b L.symm ⁻¹' V :=
    (closure_minimal
      (Set.preimage_mono (subset_closure (s := complexAffineOrdinary b c L ⁻¹' R.ordinary.larger)))
      (isClosed_closure.preimage hψ)).trans (Set.preimage_mono hcl)
  rw [hA] at hsub
  exact hsub

end Hilbert16.OrdinaryPacketPackages
