import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
noncomputable section

namespace Hilbert16.Blueprint.Packages

open Set
open scoped Topology

theorem regular_graph_recovery_proof {n k : ℕ} (G : RegularGraph n k)
    (S : Set (Space n)) (x : Space n) (hx : x ∈ G.base) :
    IsIsolated ((fun y => Fin.append y (G.branch y)) '' (S ∩ G.base))
      (Fin.append x (G.branch x)) ↔ IsIsolated (S ∩ G.base) x := by
  let g : Space n → Space (n + k) := fun y => Fin.append y (G.branch y)
  have hg_cont : ContinuousOn g G.base := by
    change ContinuousOn (fun y => Fin.append y (G.branch y)) G.base
    exact (Fin.continuous_append n k).comp_continuousOn
      (continuousOn_id.prodMk G.branch_analytic.continuousOn)
  have hg_inj : ∀ ⦃a b : Space n⦄, g a = g b → a = b := by
    intro a b hab
    funext i
    have hi := congrArg (fun z : Space (n + k) => z (Fin.castAdd k i)) hab
    simpa [g] using hi
  have hp_cont : Continuous (fun z : Space (n + k) =>
      fun i : Fin n => z (Fin.castAdd k i)) := by
    exact continuous_pi fun i => continuous_apply (Fin.castAdd k i)
  constructor
  · intro h
    obtain ⟨hmem, W, hW, hpoint, huniq⟩ := h
    obtain ⟨y, hy, hgraph⟩ := hmem
    have hxy : y = x := hg_inj hgraph
    subst y
    have hxS : x ∈ S ∩ G.base := hy
    refine ⟨hxS, G.base ∩ g ⁻¹' W, hg_cont.isOpen_inter_preimage G.base_open hW,
      ⟨hx, hpoint⟩, ?_⟩
    intro z hz hzW
    have hzgraph : g z ∈ g '' (S ∩ G.base) := ⟨z, hz, rfl⟩
    have hzg : g z = g x := huniq (g z) hzgraph hzW.2
    exact hg_inj hzg
  · intro h
    obtain ⟨hxS, W, hW, hxW, huniq⟩ := h
    let p : Space (n + k) → Space n := fun z i => z (Fin.castAdd k i)
    have hgproj (y : Space n) : p (g y) = y := by
      funext i
      simp [p, g]
    refine ⟨⟨x, hxS, rfl⟩, p ⁻¹' W, hW.preimage hp_cont,
      ?_, ?_⟩
    · simpa [p, g] using hxW
    · intro z hz hzW
      obtain ⟨y, hy, rfl⟩ := hz
      have hyW : y ∈ W := by
        change p (g y) ∈ W at hzW
        rw [hgproj y] at hzW
        exact hzW
      have hyx : y = x := huniq y hy hyW
      simp [hyx]

#print axioms Hilbert16.Blueprint.Packages.regular_graph_recovery_proof

end Hilbert16.Blueprint.Packages
