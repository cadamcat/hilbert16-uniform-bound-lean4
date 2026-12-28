import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.TagValue
/-! # The value at one tag of a function pulled back along a lifted graph

A representative of the graph at a tag and a representative of the original function at the erased tag, which
contains the graph input, give a point of the pulled back function at that tag; near it, the value at the tag is
the original representative along the graph input.
Source: `04-calculus.tex:998–1004,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag Lift : Type} {n k q : ℕ}

theorem pullback_tagValue_eventually (G : LiftedVectorFunction Lift (n + k) q) (erase : Lift → Tag)
    (f : LiftedFunction Tag ((n + q) + k)) {M : Lift} {g : G.Representative} (hg : G.tag g = M)
    {s : f.Representative} (hs : f.tag s = erase M) {y : ComplexSpace (n + k)} (hy : y ∈ G.domain g)
    (hx : G.graphInput g y ∈ f.domain s) :
    y ∈ liftedTagDomain (G.pullback erase f) M ∧
      liftedTagValue (G.pullback erase f) M =ᶠ[𝓝 y] fun y' => f.value s (G.graphInput g y') := by
  let ρ : GraphPullbackRepresentative erase G f := ⟨g, s, hs.trans (congrArg erase hg.symm)⟩
  have tagged : (G.pullback erase f).tag ρ = M := hg
  have inside : y ∈ (G.pullback erase f).domain ρ := by
    show y ∈ G.domain g ∩ G.graphInput g ⁻¹' f.domain s
    exact ⟨hy, hx⟩
  refine ⟨?_, liftedTagValue_eventually (G.pullback erase f) tagged inside⟩
  exact (show ∃ r, (G.pullback erase f).tag r = M ∧ y ∈ (G.pullback erase f).domain r from ⟨ρ, tagged, inside⟩)

end Hilbert16.CleanRoom
