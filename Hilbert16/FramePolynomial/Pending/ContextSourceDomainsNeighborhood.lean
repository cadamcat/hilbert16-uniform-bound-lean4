import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Split the actual finite list into transition, label and use entries.
For each flatMap witness use the corresponding original core open-set and
neighbourhood fields. No coefficient index or family is selected.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- Every actual listed domain is an open neighbourhood of the germ. -/
theorem frameContextSourceDomains_nhds (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    ∀ U ∈ frameContextSourceDomains C R,
      IsOpen U ∧ U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hU
      exact ⟨C.transitionDomains_open t U ht, C.transitionDomains_nhds t U ht⟩
    · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hU
      exact ⟨C.labelDomains_open x U hx, C.labelDomains_nhds x U hx⟩
  · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hU
    exact ⟨C.useDomains_open u U hu, C.useDomains_nhds u U hu⟩

end Hilbert16.FramePolynomial
