import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.TrackingLimit
/-! # The residual dependence test at corrected reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {N : ℕ} {a b : ℕ → Space N} {s : ℕ → ℕ} {room : Set (Space N)}
  {ξ : Fin N} {g : Space N → ℝ}

/-- A fixed neighborhood on which the background partial derivative
vanishes still contains a smaller neighborhood of any sufficiently
close corrected reference. -/
theorem noBackgroundEdge.on_tracking (edge : noBackgroundEdge a room ξ g)
    (hs : StrictMono s) (near : Tendsto (fun i => b i - a (s i)) atTop (𝓝 0)) :
    noBackgroundEdge b room ξ g := by
  obtain ⟨r,hr,h⟩ := edge
  have close := Metric.tendsto_nhds.mp near (r/2) (half_pos hr)
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually h,close] with i hi hn
  intro x hx hd
  apply hi x hx
  have hba : dist (b i) (a (s i)) < r/2 := by
    rw [dist_eq_norm]
    simpa [dist_eq_norm] using hn
  exact (dist_triangle x (b i) (a (s i))).trans_lt ((add_lt_add hd hba).trans_eq (add_halves r))

variable {m k l length : ℕ} {F : FlagSignature m k} {p : Promotion l m k}
  {node : Fin length ↪o Fin m} {background : Fin m → Space N → ℝ} {atInsertion : Prop}

/-- Moving the reference sequence by a vanishing displacement cannot
introduce a new background edge in the tested region. All remaining
conditions of the residual chain depend only on its flag and affine
remainder. -/
theorem soleChain.on_tracking (h : soleChain F p node a room ξ background atInsertion)
    (hs : StrictMono s) (near : Tendsto (fun i => b i - a (s i)) atTop (𝓝 0)) :
    soleChain F p node b room ξ background atInsertion := by
  obtain ⟨first,coeff,free,bounded,inserted⟩ := h
  refine ⟨first,coeff,free,bounded,fun active j hj i used notEdge => ?_⟩
  exact inserted active j hj i used (fun edge => notEdge (edge.on_tracking hs near))

#print axioms noBackgroundEdge.on_tracking
#print axioms soleChain.on_tracking

end Hilbert16.CleanRoom
