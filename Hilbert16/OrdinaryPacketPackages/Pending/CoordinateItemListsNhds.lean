import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.OrdinaryPacketPackages.Coordinate.Items
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
/-! # The item lists of the coordinate core are neighbourhoods of the germ -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Write `hB := ItemDomainLists.base_nhds C ItemDomainLists.empty`
(IndependentDerivatives/Pending/BaseItemNhds.lean): every set of `baseTransition`, `baseLabel` and
`baseUse` with the empty extra lists is a neighbourhood of the germ; `hX` is the same with the
source-cut lists `coordinateSourceLists C`. Labels: `coordinateLabelLists` is `baseLabel` with the
empty lists, so `hB.2.1`. Uses: `coordinateUseLists` is `baseUse` with the source-cut lists, so
`hX.2.2`. Transitions: unfold `coordinateTransitionLists`; `List.mem_append` splits the base list
of the transition (`hX.1`) from the `flatMap` over `coordinateTransitionPair t`; `List.mem_flatMap`
gives a use `u`
and `List.mem_append` a set of `baseUse C _ u` (`hB.2.2`) or of `baseLabel C _ (u.sign, u.label)`
(`hB.2.1`).
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77.
constants: none. -/
/-- Every set that the coordinate core lists for a transition, a label pair or a domain use is a
neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77. -/
theorem coordinateItemLists_nhds (C : PacketCore Tag F n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ coordinateTransitionLists C t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ coordinateLabelLists C x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ coordinateUseLists C u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  have hB := ItemDomainLists.base_nhds C ItemDomainLists.empty
  have hX := ItemDomainLists.base_nhds C (coordinateSourceLists C)
  refine ⟨?_, hX.2.1, hX.2.2⟩
  intro t U hU
  unfold coordinateTransitionLists at hU
  rcases List.mem_append.mp hU with h | h
  · exact hX.1 t U h
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hu with h' | h'
    · exact hB.2.2 u U h'
    · exact hB.2.1 (u.sign, u.label) U h'

end Hilbert16.OrdinaryPacketPackages
