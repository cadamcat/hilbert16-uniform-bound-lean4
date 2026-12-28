import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.LocalExtr
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.RegularLevelChart
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Local minima on regular equation components

A regular local graph contains connected neighborhoods in its zero locus.
Consequently, a minimum on a connected component is a constrained local minimum.
-/

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Set Filter
open scoped ContDiff Topology

/-- A connected graph neighborhood places the component in the relative
neighborhood filter of the whole set. -/
theorem component_mem_nhdsWithin_of_local_graph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {M W : Set X} {B : Set Y} {x : X} {q : Y}
    (ψ : Y → X) (P : X → Y)
    (hW : W ∈ 𝓝 x) (hB : B ∈ 𝓝 q) (hconn : IsPreconnected B)
    (hψ : ContinuousOn ψ B) (hψq : ψ q = x) (hmap : MapsTo ψ B M)
    (hcover : ∀ z ∈ W, z ∈ M → ψ (P z) = z)
    (hP : ContinuousAt P x) (hPx : P x = q) :
    connectedComponentIn M x ∈ 𝓝[M] x := by
  have himage : ψ '' B ⊆ connectedComponentIn M x :=
    (hconn.image ψ hψ).subset_connectedComponentIn
      ⟨q, mem_of_mem_nhds hB, hψq⟩ hmap.image_subset
  have hpre : P ⁻¹' B ∈ 𝓝 x := by
    apply hP.preimage_mem_nhds
    rwa [hPx]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW,
    mem_nhdsWithin_of_mem_nhds hpre, self_mem_nhdsWithin] with z hzW hzB hzM
  exact himage ⟨P z, hzB, hcover z hzW hzM⟩

/-- A regular square equation block makes its zero component a relative
neighborhood, using a connected ball in the free-coordinate chart. -/
theorem regular_zero_component_mem_nhdsWithin
    {r n : ℕ} {U : Set (Space (r + n))} (hU : IsOpen U)
    (F : Space (r + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (q : Space r) (x : Space n)
    (hroot : Fin.append q x ∈ U) (hzero : F (Fin.append q x) = 0)
    (hreg : Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x)) :
    connectedComponentIn {z | z ∈ U ∧ F z = 0} (Fin.append q x) ∈
      𝓝[{z | z ∈ U ∧ F z = 0}] (Fin.append q x) := by
  obtain ⟨W, V, ψ, hW, hrootW, hWU, hV, hqV, hψ, hψq, hmap, hcover⟩ :=
    exists_regular_zero_level_chart hU F hF q x hroot hzero hreg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hqV)
  apply component_mem_nhdsWithin_of_local_graph ψ
    (parameterCoordinates (r := r) (n := n)) (hW.mem_nhds hrootW)
    (Metric.ball_mem_nhds q hε) Metric.isPreconnected_ball
    (hψ.continuousOn.mono hball) hψq
  · intro t ht
    exact ⟨hWU (hmap t (hball ht)).1, (hmap t (hball ht)).2.2⟩
  · intro z hz hzM
    exact (hcover z hz hzM.2).2
  · change ContinuousAt (fun z : Space (r + n) => fun j : Fin r =>
      z (Fin.castAdd n j)) (Fin.append q x)
    exact (continuous_pi fun j => continuous_apply (Fin.castAdd n j)).continuousAt
  · ext j
    simp [parameterCoordinates]

/-- A minimum on a component is locally a minimum on the whole set whenever
that component contains a relative neighborhood of the minimizing point. -/
theorem isLocalMinOn_of_component_minimum
    {X : Type*} [TopologicalSpace X] {M : Set X} {f : X → ℝ} {x : X}
    (hcomp : connectedComponentIn M x ∈ 𝓝[M] x)
    (hmin : IsMinOn f (connectedComponentIn M x) x) : IsLocalMinOn f M x := by
  filter_upwards [hcomp] with y hy
  exact isMinOn_iff.mp hmin y hy

/-- A component minimum at a regular zero is a local constrained minimum.
The open source restriction can be omitted from the local level set. -/
theorem regular_zero_component_minimum_isLocalMinOn
    {r n : ℕ} {U : Set (Space (r + n))} (hU : IsOpen U)
    (F : Space (r + n) → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (q : Space r) (x : Space n)
    (hroot : Fin.append q x ∈ U) (hzero : F (Fin.append q x) = 0)
    (hreg : Function.Bijective (fderiv ℝ (fun y => F (Fin.append q y)) x))
    (f : Space (r + n) → ℝ) {C : Set (Space (r + n))}
    (hC : C ∈ components {z | z ∈ U ∧ F z = 0}) (hxC : Fin.append q x ∈ C)
    (hmin : IsMinOn f C (Fin.append q x)) :
    IsLocalMinOn f {z | F z = 0} (Fin.append q x) := by
  obtain ⟨z₀, _, hCeq⟩ := hC
  have hxin : Fin.append q x ∈ connectedComponentIn {z | z ∈ U ∧ F z = 0} z₀ := by
    rwa [← hCeq]
  have hCroot : C = connectedComponentIn {z | z ∈ U ∧ F z = 0} (Fin.append q x) :=
    hCeq.trans (connectedComponentIn_eq hxin)
  rw [hCroot] at hmin
  have hlocal := isLocalMinOn_of_component_minimum
    (regular_zero_component_mem_nhdsWithin hU F hF q x hroot hzero hreg) hmin
  have hnhds : 𝓝[{z | z ∈ U ∧ F z = 0}] (Fin.append q x) =
      𝓝[{z | F z = 0}] (Fin.append q x) :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hroot))
  change ∀ᶠ z in 𝓝[{z | F z = 0}] (Fin.append q x), f (Fin.append q x) ≤ f z
  rw [← hnhds]
  exact hlocal

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.component_mem_nhdsWithin_of_local_graph
#print axioms Hilbert16.ProjectionCount.regular_zero_component_mem_nhdsWithin
#print axioms Hilbert16.ProjectionCount.isLocalMinOn_of_component_minimum
#print axioms Hilbert16.ProjectionCount.regular_zero_component_minimum_isLocalMinOn
