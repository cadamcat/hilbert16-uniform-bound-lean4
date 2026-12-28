import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.ResidualPartials
/-! # The single chain through a product restriction

Scalar stores and selections before the promotion retain the
independent coordinates. The absence of a background edge holds
on a smaller open domain about any subsequence of the same anchors.
Source: `05-elimination.tex:103–117,138–155,233–245,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N l m k r : ℕ} {a b : ℕ → Space N} {U W : Set (Space N)}
  {ξ : Fin N} {g g' : Space N → ℝ} {s : ℕ → ℕ}

theorem noBackgroundEdge.restrict
    (h : noBackgroundEdge a U ξ g) (ht : Tendsto s atTop atTop)
    (points : b =ᶠ[atTop] a ∘ s) (op : IsOpen W) (sub : W ⊆ U) (same : EqOn g g' W) :
    noBackgroundEdge b W ξ g' := by
  obtain ⟨ε, hε, localEq⟩ := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ht.eventually localEq, points] with t test eq x hx near
  have derivative : fderiv ℝ g x = fderiv ℝ g' x :=
    (same.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq
  rw [← derivative]
  rw [eq] at near
  exact test x (sub hx) near

theorem soleChain.restrict {F : FlagSignature m k} {p : Promotion l m k}
    {node : Fin r ↪o Fin m} {background background' : Fin m → Space N → ℝ}
    (h : soleChain F p node a U ξ background True)
    (ht : Tendsto s atTop atTop) (points : b =ᶠ[atTop] a ∘ s) (op : IsOpen W) (sub : W ⊆ U)
    (same : ∀ i, i ∉ range F.freeNode → EqOn (background i) (background' i) W) :
    soleChain F p node b W ξ background' True := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro _ j eq i used moves
  exact h.2.2.2.2 trivial j eq i used (fun old =>
    moves (old.restrict ht points op sub (same i used.1)))

#print axioms noBackgroundEdge.restrict
#print axioms soleChain.restrict

end Hilbert16.CleanRoom
