import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
/-!
# Real local homeomorphisms on connected components

A local homeomorphism from a Hausdorff space to the real line is injective on
each connected component. Continuous inverse branches agree on overlapping
intervals once they agree at one point. Their unions therefore give clopen
injective neighborhoods containing the whole connected component.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Set Topology

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ}

/-- A real local homeomorphism supplies open preconnected injective
neighborhoods by pulling back sufficiently small real balls. -/
theorem real_localHomeomorph_exists_connected_neighborhood
    (hf : IsLocalHomeomorph f) (x : X) :
    ∃ U : Set X, IsOpen U ∧ IsPreconnected U ∧ U.InjOn f ∧ x ∈ U := by
  obtain ⟨e, hx, rfl⟩ := hf x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let U : Set X := e.symm '' Metric.ball (e x) ε
  have hUS : U ⊆ e.source := by
    rintro z ⟨t, ht, rfl⟩
    exact e.map_target (hball ht)
  refine ⟨U, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hball,
    Metric.isPreconnected_ball.image e.symm (e.continuousOn_symm.mono hball),
    e.injOn.mono hUS, ?_⟩
  exact ⟨e x, Metric.mem_ball_self hε, e.left_inv hx⟩

/-- Two intersecting preconnected open injective regions can be joined: their
inverse branches agree on the connected intersection of their real images. -/
theorem real_localHomeomorph_injOn_union [T2Space X] (hf : IsLocalHomeomorph f)
    {U V : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hUi : U.InjOn f)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVi : V.InjOn f)
    (hUV : (U ∩ V).Nonempty) : (U ∪ V).InjOn f := by
  obtain ⟨x, hxU, hxV⟩ := hUV
  let : Nonempty X := ⟨x⟩
  let eU : OpenPartialHomeomorph X ℝ := OpenPartialHomeomorph.ofContinuousOpen
    (hUi.toPartialEquiv f U) hf.continuous.continuousOn hf.isOpenMap hU
  let eV : OpenPartialHomeomorph X ℝ := OpenPartialHomeomorph.ofContinuousOpen
    (hVi.toPartialEquiv f V) hf.continuous.continuousOn hf.isOpenMap hV
  have hI : IsPreconnected (eU.target ∩ eV.target) := by
    change IsPreconnected ((f '' U) ∩ (f '' V))
    exact ((hUc.image f hf.continuous.continuousOn).ordConnected.inter
      (hVc.image f hf.continuous.continuousOn).ordConnected).isPreconnected
  have hcomp : EqOn (f ∘ eU.symm) (f ∘ eV.symm) (eU.target ∩ eV.target) := by
    intro t ht
    exact (eU.right_inv ht.1).trans (eV.right_inv ht.2).symm
  have hxI : f x ∈ eU.target ∩ eV.target := ⟨eU.map_source hxU, eV.map_source hxV⟩
  have hxinv : eU.symm (f x) = eV.symm (f x) :=
    (eU.left_inv hxU).trans (eV.left_inv hxV).symm
  have hinv : EqOn eU.symm eV.symm (eU.target ∩ eV.target) :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective hI
      (eU.continuousOn_symm.mono inter_subset_left)
      (eV.continuousOn_symm.mono inter_subset_right) hcomp hxI hxinv
  have hmixed : ∀ u ∈ U, ∀ v ∈ V, f u = f v → u = v := by
    intro u hu v hv huv
    have ht : f u ∈ eU.target ∩ eV.target :=
      ⟨eU.map_source hu, by rw [huv]; exact eV.map_source hv⟩
    calc
      u = eU.symm (f u) := (eU.left_inv hu).symm
      _ = eV.symm (f u) := hinv ht
      _ = eV.symm (f v) := congrArg eV.symm huv
      _ = v := eV.left_inv hv
  intro u hu v hv huv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hUi hu hv huv
  · exact hmixed u hu v hv huv
  · exact (hmixed v hv u hu huv.symm).symm
  · exact hVi hu hv huv

/-- The union of all preconnected open injective regions through a point is
itself injective and clopen. A neighboring interval chart extends the union
across any alleged boundary point. -/
theorem real_localHomeomorph_exists_clopen_injective [T2Space X]
    (hf : IsLocalHomeomorph f) (x : X) :
    ∃ W : Set X, IsClopen W ∧ x ∈ W ∧ W.InjOn f := by
  let A : Set (Set X) := {U | IsOpen U ∧ IsPreconnected U ∧ U.InjOn f ∧ x ∈ U}
  let W : Set X := ⋃₀ A
  have hxW : x ∈ W := by
    obtain ⟨U, hU⟩ := real_localHomeomorph_exists_connected_neighborhood hf x
    exact mem_sUnion.mpr ⟨U, hU, hU.2.2.2⟩
  have hW : IsOpen W := isOpen_sUnion fun U hU => hU.1
  have hWc : IsPreconnected W :=
    isPreconnected_sUnion x A (fun U hU => hU.2.2.2) (fun U hU => hU.2.1)
  have hWi : W.InjOn f := by
    intro u hu v hv huv
    obtain ⟨U, hU, huU⟩ := mem_sUnion.mp hu
    obtain ⟨V, hV, hvV⟩ := mem_sUnion.mp hv
    exact real_localHomeomorph_injOn_union hf hU.1 hU.2.1 hU.2.2.1
      hV.1 hV.2.1 hV.2.2.1 ⟨x, hU.2.2.2, hV.2.2.2⟩ (Or.inl huU) (Or.inr hvV) huv
  have hWclosed : IsClosed W := isClosed_of_closure_subset (by
    intro y hy
    obtain ⟨V, hV, hVc, hVi, hyV⟩ := real_localHomeomorph_exists_connected_neighborhood hf y
    obtain ⟨z, hzV, hzW⟩ := mem_closure_iff.mp hy V hV hyV
    have hinter : (W ∩ V).Nonempty := ⟨z, hzW, hzV⟩
    have hjoin : W ∪ V ∈ A :=
      ⟨hW.union hV, hWc.union z hzW hzV hVc,
        real_localHomeomorph_injOn_union hf hW hWc hWi hV hVc hVi hinter, Or.inl hxW⟩
    exact mem_sUnion.mpr ⟨W ∪ V, hjoin, Or.inr hyV⟩)
  exact ⟨W, ⟨hWclosed, hW⟩, hxW, hWi⟩

/-- A real local homeomorphism on a Hausdorff space is injective on each
connected component. -/
theorem real_localHomeomorph_injOn_connectedComponent [T2Space X]
    (hf : IsLocalHomeomorph f) (x : X) : (connectedComponent x).InjOn f := by
  obtain ⟨W, hW, hxW, hWi⟩ := real_localHomeomorph_exists_clopen_injective hf x
  exact hWi.mono (hW.connectedComponent_subset hxW)

/-- A real local homeomorphism is injective on any preconnected subset of its
Hausdorff domain, with no global connectedness assumption on the domain. -/
theorem real_localHomeomorph_injOn_of_isPreconnected [T2Space X]
    (hf : IsLocalHomeomorph f) {s : Set X} (hs : IsPreconnected s) : s.InjOn f := by
  intro x hx y hy hxy
  exact real_localHomeomorph_injOn_connectedComponent hf x
    mem_connectedComponent (hs.subset_connectedComponent hx hy) hxy

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.real_localHomeomorph_injOn_union
#print axioms Hilbert16.ProjectionCount.real_localHomeomorph_exists_clopen_injective
#print axioms Hilbert16.ProjectionCount.real_localHomeomorph_injOn_connectedComponent
#print axioms Hilbert16.ProjectionCount.real_localHomeomorph_injOn_of_isPreconnected
