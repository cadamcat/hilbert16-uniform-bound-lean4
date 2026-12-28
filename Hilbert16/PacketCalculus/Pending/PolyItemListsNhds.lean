import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.BaseItemNhds
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
/-! # The item lists of the polynomial core are neighbourhoods of the germ -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem transitionWindowDomains_nhds (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.transitionWindowDomains C t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  unfold PacketRequest.transitionWindowDomains at hU
  split_ifs at hU with hfinite
  · simp only [Finset.mem_toList, Set.Finite.mem_toFinset] at hU
    rcases hU with ⟨sign, α, hα, a, ha, hcase, rfl⟩
    exact (C.coefficient sign (α.terminalExponent hα)).domain_open.mem_nhds
      (C.coefficient sign (α.terminalExponent hα)).contains_germ
  · simp at hU

private theorem labelTerminalDomains_nhds (C : PacketCore Tag F n b)
    (x : Bool × PacketLabel m) (U : Set (ComplexSpace n))
    (hU : U ∈ PacketRequest.labelTerminalDomains C x) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  unfold PacketRequest.labelTerminalDomains at hU
  split_ifs at hU with hterminal
  · simp only [List.mem_singleton] at hU
    rw [hU]
    exact (C.coefficient x.1 (x.2.terminalExponent hterminal)).domain_open.mem_nhds
      (C.coefficient x.1 (x.2.terminalExponent hterminal)).contains_germ
  · simp at hU

private theorem itemDomainLists_base_nhds_local (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ X.baseTransition C t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ X.baseLabel C x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ X.baseUse C u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t U hU
    unfold ItemDomainLists.baseTransition at hU
    rcases List.mem_append.mp hU with hprefix | hX
    · rcases List.mem_append.mp hprefix with hwindow | hC
      · exact transitionWindowDomains_nhds C t U hwindow
      · exact C.transitionDomains_nhds t U hC
    · exact X.transition_nhds t U hX
  · intro x U hU
    unfold ItemDomainLists.baseLabel at hU
    rcases List.mem_append.mp hU with hprefix | hX
    · rcases List.mem_append.mp hprefix with hterminal | hC
      · exact labelTerminalDomains_nhds C x U hterminal
      · exact C.labelDomains_nhds x U hC
    · exact X.label_nhds x U hX
  · intro u U hU
    unfold ItemDomainLists.baseUse at hU
    rcases List.mem_append.mp hU with hprefix | hX
    · rcases List.mem_append.mp hprefix with hterminal | hC
      · exact labelTerminalDomains_nhds C (u.sign, u.label) U hterminal
      · exact C.useDomains_nhds u U hC
    · exact X.use_nhds u U hX

/- Proof sketch. Every set of `polyBaseLabel A x`, `polyBaseUse A u`, `polyBaseTransition A t` is,
by `List.mem_flatMap`, a set of `ItemDomainLists.baseLabel X ItemDomainLists.empty x` (resp.
`baseUse`, `baseTransition`) for some core `X` of `polyBaseCores A`. These are neighbourhoods by
the core's own neighbourhood fields and the openness and germ containment of terminal coefficient
domains. Labels and uses: `polyLabelLists`, `polyUseLists` are `flatMap`s of these
(`List.mem_flatMap`). Transitions: `List.mem_append` splits `polyTransitionLists A p t` into the
`flatMap`s of `polyBaseTransition`, `polyBaseLabel`, `polyUseLists` (the cases above) and the leaf
domains `(polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain` (`List.mem_map`), which are open and
contain the germ (`OrdinaryCoefficient.domain_open`, `contains_germ`; `IsOpen.mem_nhds`). The kept
balls (`polyUseBall`, `polyLeafBalls`) are balls about the germ of positive radius
(`keptRadius_pos`, `Metric.ball_mem_nhds`).
source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–304.
constants: none. -/
/-- Every set that the polynomial core lists for a transition, a label pair or a domain use is a
neighbourhood of the germ point.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,280–304. -/
theorem polyItemLists_nhds (A : PacketTuple C s) (p : PacketPolynomial s) :
    (∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ polyTransitionLists A p t → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyLabelLists A p x → U ∈ 𝓝 (fun j => (b j : ℂ))) ∧
    (∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyUseLists A p u → U ∈ 𝓝 (fun j => (b j : ℂ))) := by
  have hbaseTransition : ∀ (t : TransitionRequest m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseTransition A t → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro t U hU
    unfold polyBaseTransition at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact (itemDomainLists_base_nhds_local X ItemDomainLists.empty).1 t U hU
  have hbaseLabel : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseLabel A x → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro x U hU
    unfold polyBaseLabel at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact (itemDomainLists_base_nhds_local X ItemDomainLists.empty).2.1 x U hU
  have hbaseUse : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyBaseUse A u → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro u U hU
    unfold polyBaseUse at hU
    rcases List.mem_flatMap.mp hU with ⟨X, hX, hU⟩
    exact (itemDomainLists_base_nhds_local X ItemDomainLists.empty).2.2 u U hU
  have hball : ∀ u : PacketDomainUse m, polyUseBall A p u ∈ 𝓝 (fun j => (b j : ℂ)) := fun u =>
    Metric.ball_mem_nhds _ (keptRadius_pos (polyTerminalUseDomain_open A p u)
      (contains_germ_polyTerminalUseDomain A p u))
  have hlabels : ∀ (x : Bool × PacketLabel m) (U : Set (ComplexSpace n)),
      U ∈ polyLabelLists A p x → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro x U hU
    unfold polyLabelLists at hU
    rcases List.mem_append.mp hU with hU | hband
    swap
    · obtain ⟨u, _, used⟩ := List.mem_flatMap.mp hband
      exact hbaseUse u U used
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_flatMap.mp hU with ⟨x', hx', hU⟩
      exact hbaseLabel x' U hU
    · rw [List.mem_singleton.mp hU]
      exact hball _
  have hpolyUses : ∀ (u : PacketDomainUse m) (U : Set (ComplexSpace n)),
      U ∈ polyUseLists A p u → U ∈ 𝓝 (fun j => (b j : ℂ)) := by
    intro u U hU
    unfold polyUseLists at hU
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_flatMap.mp hU with ⟨u', hu', hU⟩
      exact hbaseUse u' U hU
    · rw [List.mem_singleton.mp hU]
      exact hball _
  refine ⟨?_, ?_, ?_⟩
  · intro t U hU
    unfold polyTransitionLists at hU
    rcases List.mem_append.mp hU with hU | huses
    swap
    · obtain ⟨u, _, used⟩ := List.mem_flatMap.mp huses
      exact hbaseUse u U used
    rcases List.mem_append.mp hU with hU | hballs
    swap
    · rcases List.mem_cons.mp hballs with rfl | hleaf
      · exact hball _
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hleaf
        exact Metric.ball_mem_nhds _ (keptRadius_pos
          (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain_open
          (polyTerminalCoefficient A x.1 x.2.1 x.2.2).contains_germ)
    rcases List.mem_append.mp hU with hprefix | hleaves
    · rcases List.mem_append.mp hprefix with hprefix | husePart
      · rcases List.mem_append.mp hprefix with htransitions | hlabels
        · rcases List.mem_flatMap.mp htransitions with ⟨t', ht', hU⟩
          exact hbaseTransition t' U hU
        · rcases List.mem_flatMap.mp hlabels with ⟨x, hx, hU⟩
          exact hbaseLabel x U hU
      · rcases List.mem_flatMap.mp husePart with ⟨u, hu, hU⟩
        exact hpolyUses u U hU
    · rcases List.mem_map.mp hleaves with ⟨x, hx, hEq⟩
      rw [← hEq]
      exact (polyTerminalCoefficient A x.1 x.2.1 x.2.2).domain_open.mem_nhds
        (polyTerminalCoefficient A x.1 x.2.1 x.2.2).contains_germ
  · exact hlabels
  · exact hpolyUses

end Hilbert16.PacketCalculus
