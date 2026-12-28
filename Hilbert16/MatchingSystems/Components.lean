import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Matching.WordData.ComponentSeparation
import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.FirstPoint
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordMinorChart
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.MatchingSystems.FiberCharts
import Hilbert16.MatchingSystems.FlowBox
import Hilbert16.MatchingSystems.LocalTarget
import Hilbert16.MatchingSystems.WordGeometry
import Hilbert16.Rotation.Neighborhoods
/-!
# Regular fiber components separate hyperbolic orbits

On a regular minor chart, the set of fiber points near which the first endpoint stays on a
target orbit is open, contains the target, and is closed in the fiber: at a limit point a
local analytic equation of the orbit, composed with an analytic chart of the regular fiber,
vanishes on an open set, hence everywhere on the chart by the identity theorem. A connected
fiber component therefore keeps its first endpoint on one orbit, and distinct periodic
orbits are disjoint.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- The first physical endpoint as a continuous linear map of the unknowns. -/
def firstPointCLM (W : WordMatchingSystem) : Space (2 * W.links + W.auxiliary) →L[ℝ] Plane :=
  (wordEndpointCLM W.links ⟨0, W.nonempty⟩).comp
    (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * W.links + W.auxiliary) => ℝ)
        (Fin.castAdd W.auxiliary i))

theorem firstPointCLM_apply (W : WordMatchingSystem) (y : Space (2 * W.links + W.auxiliary)) :
    firstPointCLM W y = W.firstPoint y := rfl

/-- A connected component of a regular minor fiber through a target keeps its first endpoint
on the target orbit. -/
theorem component_first_point {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (M : WordMinorChart W) (hx : x ∈ M.system.fiber (W.parameter V)) :
    ∀ y ∈ connectedComponentIn (M.system.fiber (W.parameter V)) x, W.firstPoint y ∈ C := by
  set p := W.parameter V with hp
  set Fb := M.system.fiber p with hFb
  set E := firstPointCLM W with hE
  set f : Space (2 * W.links + W.auxiliary) → Space (W.links + W.auxiliary) :=
    fun y => W.system.equation (Fin.append p y) with hf
  set Ofb : Set (Space (2 * W.links + W.auxiliary)) :=
    {y | Fin.append p y ∈ M.system.domain} with hOfb
  have hOfbopen : IsOpen Ofb := M.system.domain_open.preimage (continuous_append_right p)
  have hfib : ∀ y, y ∈ Fb ↔ y ∈ Ofb ∧ f y = 0 := by
    intro y
    simp only [hFb, OpenSystem.fiber, OpenSystem.zeros, Set.mem_ofPred_eq, hOfb, hf, M.equation]
  have hfan : AnalyticOnNhd ℝ f Ofb := by
    intro y hy
    have h := M.system.equation_analytic _ hy
    rw [M.equation] at h
    exact h.comp (analyticAt_append_right p y)
  have hCclosed : IsClosed C := by
    rw [R.image]
    exact (Hilbert16.Flows.periodicOrbit_isCompact R.solution R.period_positive R.periodic).isClosed
  -- the open set of points near which the first endpoint stays on the orbit
  set u : Set (Space (2 * W.links + W.auxiliary)) :=
    {z | ∃ O, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O, w ∈ Fb → E w ∈ C} with hu
  have huopen : IsOpen u := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨O, hO, hzO, hOC⟩
    exact ⟨O, fun w hw => ⟨O, hO, hw, hOC⟩, hO, hzO⟩
  -- closedness in the fiber
  have hclosed : ∀ q ∈ Fb, q ∈ closure (u ∩ Fb) → q ∈ u := by
    intro q hqF hqcl
    obtain ⟨hqO, hfq⟩ := (hfib q).mp hqF
    have hEq : E q ∈ C := by
      have himg : E '' (u ∩ Fb) ⊆ C := by
        rintro _ ⟨w, ⟨⟨O, -, hwO, hOC⟩, hwF⟩, rfl⟩
        exact hOC w hwO hwF
      have := image_closure_subset_closure_image (s := u ∩ Fb) E.continuous ⟨q, hqcl, rfl⟩
      exact hCclosed.closure_subset_iff.mpr himg this
    have hEq' : E q ∈ range R.curve := by rw [← R.image]; exact hEq
    obtain ⟨t₀, ht₀⟩ := hEq'
    obtain ⟨W', hW'open, hW'mem, h, hhan, hh⟩ := periodic_curve_local_equation R.solution
      R.period_positive R.periodic R.simple R.nonconstant t₀
    rw [ht₀] at hW'mem
    have hsurj : Function.Surjective (fderiv ℝ f q) := by
      have h := M.row_regular.2 p q hqF
      simp only [M.equation] at h
      exact h
    set f' := fderiv ℝ f q with hf'
    obtain ⟨π, ψ, r, hr, -, hψ0, hψan, hψlev, hN⟩ :=
      analytic_level_chart hOfbopen hfan hqO f' hf'.symm hsurj
    have hψc : ContinuousAt ψ 0 := (hψan 0 (Metric.mem_ball_self hr)).continuousAt
    have hEψ : ∀ᶠ s in 𝓝 (0 : f'.ker), E (ψ s) ∈ W' :=
      (E.continuous.continuousAt.comp hψc).eventually_mem
        (by simp only [Function.comp_apply, hψ0]; exact hW'open.mem_nhds hW'mem)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hEψ
    set r' := min r r₂ with hr'
    have hr'pos : 0 < r' := lt_min hr hr₂
    have hsub : Metric.ball (0 : f'.ker) r' ⊆ Metric.ball 0 r :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hsub₂ : Metric.ball (0 : f'.ker) r' ⊆ Metric.ball 0 r₂ :=
      Metric.ball_subset_ball (min_le_right _ _)
    obtain ⟨N₁, hN₁open, hqN₁, hN₁⟩ := hN r' hr'pos
    -- a point of the open set near the limit point
    obtain ⟨w, hwN₁, ⟨⟨Ow, hOw, hwOw, hOwC⟩, hwF⟩⟩ :=
      mem_closure_iff.mp hqcl N₁ hN₁open hqN₁
    obtain ⟨hwO, hfw⟩ := (hfib w).mp hwF
    obtain ⟨hs₁, hψs₁⟩ := hN₁ w hwN₁ hwO (by rw [hfw, hfq])
    set s₁ := π (w - q) with hs₁def
    -- the analytic composite vanishes near the chart point of that point
    set H : f'.ker → ℝ := fun s => h (E (ψ s)) with hH
    have hHan : AnalyticOnNhd ℝ H (Metric.ball 0 r') := by
      intro s hs
      have h1 : AnalyticAt ℝ (fun s => E (ψ s)) s :=
        (E.analyticAt _).comp (hψan s (hsub hs))
      exact AnalyticAt.comp (g := h) (f := fun s => E (ψ s)) (hhan _ (hball₂ s (hsub₂ hs))) h1
    have hHzero : H =ᶠ[𝓝 s₁] 0 := by
      have hψc₁ : ContinuousAt ψ s₁ := (hψan s₁ (hsub hs₁)).continuousAt
      have hev1 : ∀ᶠ s in 𝓝 s₁, ψ s ∈ Ow :=
        hψc₁.eventually_mem (by rw [hψs₁]; exact hOw.mem_nhds hwOw)
      have hev2 : ∀ᶠ s in 𝓝 s₁, s ∈ Metric.ball (0 : f'.ker) r' :=
        Metric.isOpen_ball.mem_nhds hs₁
      filter_upwards [hev1, hev2] with s hs1 hs2
      have hlev := hψlev s (hsub hs2)
      have hsF : ψ s ∈ Fb := (hfib _).mpr ⟨hlev.1, by rw [hlev.2, hfq]⟩
      have hEC : E (ψ s) ∈ C := hOwC _ hs1 hsF
      have hEC' : E (ψ s) ∈ range R.curve := by rw [← R.image]; exact hEC
      exact (hh _ (hball₂ s (hsub₂ hs2))).mpr hEC'
    have hHall := hHan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : f'.ker) r').isPreconnected hs₁ hHzero
    refine ⟨N₁, hN₁open, hqN₁, fun y hyN hyF => ?_⟩
    obtain ⟨hyO, hfy⟩ := (hfib y).mp hyF
    obtain ⟨hys, hψy⟩ := hN₁ y hyN hyO (by rw [hfy, hfq])
    have hHy := hHall hys
    simp only [hH, Pi.zero_apply, hψy] at hHy
    have hEW : E y ∈ W' := by
      have := hball₂ _ (hsub₂ hys)
      rwa [hψy] at this
    have := (hh _ hEW).mp hHy
    rw [R.image]
    exact this
  -- the target point lies in the open set
  have hxu : x ∈ u := by
    obtain ⟨O, hO, hxO, hOC⟩ := word_target_local_curve R M hx
    exact ⟨O, hO, hxO, fun w hw hwF => hOC w hw hwF⟩
  -- connectedness
  set K := connectedComponentIn Fb x with hK
  have hKpre : IsPreconnected K := isPreconnected_connectedComponentIn
  have hKsub : K ⊆ Fb := connectedComponentIn_subset _ _
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hcover : K ⊆ u ∪ (closure (u ∩ Fb))ᶜ := by
    intro q hq
    by_cases hcl : q ∈ closure (u ∩ Fb)
    · exact Or.inl (hclosed q (hKsub hq) hcl)
    · exact Or.inr hcl
  have hdisj : K ∩ (u ∩ (closure (u ∩ Fb))ᶜ) = ∅ := by
    ext q
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro hqK hqu
    exact subset_closure ⟨hqu, hKsub hqK⟩
  rcases (isPreconnected_iff_subset_of_disjoint.mp hKpre) u (closure (u ∩ Fb))ᶜ huopen
      isClosed_closure.isOpen_compl hcover hdisj with hKu | hKv
  · intro y hy
    obtain ⟨O, -, hyO, hOC⟩ := hKu hy
    exact hOC y hyO (hKsub hy)
  · have hxcl : x ∈ closure (u ∩ Fb) := subset_closure (⟨hxu, hx⟩ : x ∈ u ∩ Fb)
    exact absurd hxcl (hKv hxK)

end Hilbert16.MatchingSystems

open Hilbert16.Blueprint in
/-- A local endpoint on a compact nonsingular analytic periodic curve remains on that curve
throughout its connected regular analytic fiber component.
Source: 11-counting.tex:504–538. -/
theorem Hilbert16.Blueprint.Packages.matching_component_separation_proof {d : ℕ}
    (A : OpenWordAtlas d) : A.ComponentSeparation := by
  intro V _ j M C D x y hC hD Rx Ry hx hy hcomp
  have hyK : y ∈ connectedComponentIn (M.system.fiber ((A.word j).parameter V)) x := by
    rw [hcomp]; exact mem_connectedComponentIn hy
  have h1 := Hilbert16.MatchingSystems.component_first_point Rx M hx y hyK
  have h2 : (A.word j).firstPoint y ∈ D := by
    have h := Ry.endpoints ⟨0, (A.word j).nonempty⟩
    simp only [WordMatchingSystem.firstPoint]
    rw [h]
    exact (Set.ext_iff.mp Ry.image _).mpr ⟨_, rfl⟩
  have hCp : IsPeriodicOrbit V C := by
    obtain ⟨z, T, hz, hT, hper, hnc, himg, -⟩ := hC
    exact ⟨z, T, hz, hT, hper, hnc, himg⟩
  have hDp : IsPeriodicOrbit V D := by
    obtain ⟨z, T, hz, hT, hper, hnc, himg, -⟩ := hD
    exact ⟨z, T, hz, hT, hper, hnc, himg⟩
  exact Hilbert16.Rotation.periodic_orbits_eq_of_inter_nonempty hCp hDp
    (⟨_, h1, h2⟩ : (C ∩ D).Nonempty)

#print axioms Hilbert16.Blueprint.Packages.matching_component_separation_proof
