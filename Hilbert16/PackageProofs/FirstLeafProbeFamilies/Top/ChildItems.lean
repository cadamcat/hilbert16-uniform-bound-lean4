import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoefficientRoom
import Hilbert16.Retest.FormalArray
/-!
# The finite item domains of a child transition

The selected child, its transition window, and the background trees use a
finite collection of labels. Their genuine coefficient and item domains
are fixed before a positive collar precision or a test family is chosen.
Source: 03-separation.tex:91–112,1065–1116,1146–1162,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set Filter
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed-budget window includes the background trees at zero prefix. -/
def probeTransitionLabels (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    Finset (Bool × PacketLabel m) := by
  classical
  exact ((C.tree.children_left_finite t.sign t.band t.prefixValues
      (max 0 t.budget + 1)).toFinset.image fun a =>
        (t.sign, PacketLabel.child t.band t.prefixValues a)) ∪
    (Finset.univ : Finset (Bool × Fin m × Fin m)).biUnion fun sjl =>
      ((C.backgroundAtlas sjl.2.2).tree.children_left_finite sjl.1 sjl.2.1 0
        (max 0 t.budget + 1)).toFinset.image fun a =>
          (sjl.1, PacketLabel.child sjl.2.1 0 a)

/-- Every terminal label that the transition can introduce is enumerated. -/
theorem probeTransitionLabels_contains (C : PacketCore Tag F n b)
    (t : TransitionRequest m) (sign : Bool) (α : PacketLabel m) (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (h : (t.sign = sign ∧ a ∈ C.tree.children sign t.band t.prefixValues ∧
        α = PacketLabel.child t.band t.prefixValues a) ∨
      ∃ j l : Fin m, a ∈ (C.backgroundAtlas l).tree.children sign j 0 ∧
        α = PacketLabel.child j 0 a) :
    (sign, α) ∈ probeTransitionLabels C t := by
  classical
  rcases h with ⟨rfl, hc, rfl⟩ | ⟨j, l, hc, rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨a, by simpa using And.intro hc ha.le, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(sign, j, l), Finset.mem_univ _, Finset.mem_image.mpr
        ⟨a, by simpa using And.intro hc ha.le, rfl⟩⟩)

/-- The current transition budget is independent of collar precision. -/
def probeChildTransition (ell : Space m) (sign : Bool) (p : Fin m) (a : ℝ) :
    TransitionRequest m := ⟨sign, p, prefixCoefficients ell p, childBudget a⟩

/-- Both chosen child labels and both complete finite transition windows. -/
def probeChildLabels (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m) (a : ℝ) :
    Finset (Bool × PacketLabel m) := by
  classical
  exact {(true, PacketLabel.child p (prefixCoefficients ell p) a),
      (false, PacketLabel.child p (prefixCoefficients ell p) a)} ∪
    (probeTransitionLabels C (probeChildTransition ell true p a) ∪
      probeTransitionLabels C (probeChildTransition ell false p a))

/-- Each lateral transition's labels belong to the child demand. -/
theorem probeChildLabels_transition (C : PacketCore Tag F n b) (ell : Space m)
    (p : Fin m) (a : ℝ) (sign : Bool) :
    probeTransitionLabels C (probeChildTransition ell sign p a) ⊆
      probeChildLabels C ell p a := by
  classical
  intro x hx
  apply Finset.mem_union_right
  cases sign with
  | true => exact Finset.mem_union_left _ hx
  | false => exact Finset.mem_union_right _ hx

/-- The child collar is among the actual new domain uses. -/
def probeChildUse (ell : Space m) (sign : Bool) (p : Fin m) (a : ℝ) : PacketDomainUse m :=
  ⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩

/-- Actual coefficient and core-item domains, including background labels. -/
def probeChildDomains (C : PacketCore Tag F n b) (ell : Space m) (p : Fin m) (a : ℝ) :
    List (Set (ComplexSpace n)) := by
  classical
  exact (probeChildLabels C ell p a).toList.flatMap
      (fun x => PacketRequest.labelTerminalDomains C x ++ C.labelDomains x) ++
    [probeChildTransition ell true p a, probeChildTransition ell false p a].flatMap
      C.transitionDomains ++
    [probeChildUse ell true p a, probeChildUse ell false p a].flatMap C.useDomains

/-- All finite child domains contain a neighbourhood of the germ point. -/
theorem probeChildDomains_nhds (C : PacketCore Tag F n b) (ell : Space m)
    (p : Fin m) (a : ℝ) (U : Set (ComplexSpace n))
    (hU : U ∈ probeChildDomains C ell p a) : U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  classical
  simp only [probeChildDomains, List.mem_append, List.mem_flatMap] at hU
  rcases hU with (⟨x, _, hx⟩ | ⟨t, _, ht⟩) | ⟨u, _, hu⟩
  · rcases hx with h | h
    · unfold PacketRequest.labelTerminalDomains at h
      split_ifs at h with hα
      · obtain rfl := List.mem_singleton.mp h
        exact (C.coefficient x.1 (x.2.terminalExponent hα)).domain_open.mem_nhds
          (C.coefficient x.1 (x.2.terminalExponent hα)).contains_germ
      · simp at h
    · exact C.labelDomains_nhds x U h
  · exact C.transitionDomains_nhds t U ht
  · exact C.useDomains_nhds u U hu

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
