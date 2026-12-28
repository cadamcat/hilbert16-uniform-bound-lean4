import Hilbert16.ComplexExtension.StrongUnit
/-!
# Holomorphic extension near a compact set

A real-analytic function on an open set extends holomorphically to an open
complex neighborhood of any compact subset; on the real points of that
neighborhood the extension is the original function.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Metric Hilbert16.ComplexExtension
open scoped Topology

/- Proof sketch. Adapt `strong_unit_complex_extension_proof`
(ComplexExtension/StrongUnit.lean) with `argumentCube n` replaced by `K`: for each
`a ∈ K`, `LocalSeries.scalarLocal a (hf a (hKU ha))` gives `r a` and `F a`; first
shrink `r a` so that the real ball `ball a (r a) ⊆ U` (U open). Cover `K` by the
real balls of radius `r a / 2`, take a finite subcover, let `W` be the union of
the complex balls `ball (realIntoComplex a) (r a / 2)`, glue with
`local_extensions_agree` exactly as there (no nonvanishing condition). For a real
`x` with `realIntoComplex x ∈ W`, `x` lies in a real ball of radius `r a / 2`
(`norm_realIntoComplex_sub`), hence in `U`, and `V x = F a x = f x`. -/
/-- Holomorphic extension of a real-analytic function near a compact subset of
its domain, agreeing with it at every real point of the neighborhood. -/
theorem exists_complexExtension_near_compact {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (W : Set (Fin n → ℂ)) (V : (Fin n → ℂ) → ℂ), IsOpen W ∧
      (∀ x ∈ K, realIntoComplex x ∈ W) ∧ AnalyticOnNhd ℂ V W ∧
      ∀ x : Fin n → ℝ, realIntoComplex x ∈ W → x ∈ U ∧ V (realIntoComplex x) = (f x : ℂ) := by
  classical
  let A : Type := {a : Fin n → ℝ // a ∈ K}
  have hlocal (a : A) :
      ∃ (r : ℝ) (g : (Fin n → ℂ) → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ g (ball (realIntoComplex a.1) r) ∧
        (∀ x ∈ ball a.1 r, x ∈ U) ∧
        ∀ x ∈ ball a.1 r, g (realIntoComplex x) = (f x : ℂ) := by
    obtain ⟨r, g, hr, hg, hreal⟩ :=
      LocalSeries.scalarLocal a.1 (hf a.1 (hKU a.2))
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU a.2))
    let s : ℝ := min r δ
    have hs : 0 < s := lt_min hr hδ
    refine ⟨s, g, hs, ?_, ?_, ?_⟩
    · intro z hz
      exact hg z (Metric.ball_subset_ball (min_le_left _ _) hz)
    · intro x hx
      exact hδsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    · intro x hx
      exact hreal x (Metric.ball_subset_ball (min_le_left _ _) hx)
  choose r F hr hF hballU hreal using hlocal
  have hcover : K ⊆ ⋃ a : A, ball a.1 (r a / 2) := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    have hrx : 0 < r ⟨x, hx⟩ := hr ⟨x, hx⟩
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun a : A => ball a.1 (r a / 2)) (fun _ => isOpen_ball) hcover
  let J : Type := {a : A // a ∈ s}
  let W₀ : Set (Fin n → ℂ) :=
    ⋃ j : J, ball (realIntoComplex j.1.1) (r j.1 / 2)
  have hW₀open : IsOpen W₀ := by
    apply isOpen_iUnion
    intro j
    exact isOpen_ball
  have hKW₀ : ∀ x ∈ K, realIntoComplex x ∈ W₀ := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hcx : realIntoComplex x ∈ ball (realIntoComplex a.1) (r a / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrealnorm : ‖x - a.1‖ < r a / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxa
      rw [norm_realIntoComplex_sub]
      exact hrealnorm
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hcx⟩
  have hcompat (j k : J) :
      EqOn (F j.1) (F k.1)
        (ball (realIntoComplex j.1.1) (r j.1 / 2) ∩
          ball (realIntoComplex k.1.1) (r k.1 / 2)) := by
    intro z hz
    have hzA : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hz.1
    have hzB : z ∈ ball (realIntoComplex k.1.1) (r k.1) :=
      Metric.ball_subset_ball (by linarith [hr k.1]) hz.2
    exact (local_extensions_agree (hr j.1) (hr k.1) (hF j.1) (hF k.1)
      (hreal j.1) (hreal k.1) ⟨z, ⟨hzA, hzB⟩⟩) ⟨hzA, hzB⟩
  let V : (Fin n → ℂ) → ℂ := fun z =>
    if hz : z ∈ W₀ then
      F (Classical.choose (Set.mem_iUnion.mp hz)).1 z
    else 0
  have hVeq (z : Fin n → ℂ) (j : J) (hz : z ∈ W₀)
      (hj : z ∈ ball (realIntoComplex j.1.1) (r j.1 / 2)) :
      V z = F j.1 z := by
    simp only [V, dif_pos hz]
    exact hcompat (Classical.choose (Set.mem_iUnion.mp hz)) j
      ⟨Classical.choose_spec (Set.mem_iUnion.mp hz), hj⟩
  have hVanalytic : AnalyticOnNhd ℂ V W₀ := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    have hjbig : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hj
    have heventually : V =ᶠ[𝓝 z] F j.1 := by
      filter_upwards [(isOpen_ball.mem_nhds hj)] with w hw
      exact hVeq w j (Set.mem_iUnion.mpr ⟨j, hw⟩) hw
    exact (hF j.1 z hjbig).congr heventually.symm
  have hVreal (x : Fin n → ℝ) (hx : realIntoComplex x ∈ W₀) :
      x ∈ U ∧ V (realIntoComplex x) = (f x : ℂ) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have hxhalf : x ∈ ball j.1.1 (r j.1 / 2) := by
      have hjnorm : ‖realIntoComplex x - realIntoComplex j.1.1‖ < r j.1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hj
      rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
      exact hjnorm
    have hxfull : x ∈ ball j.1.1 (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hxhalf
    refine ⟨hballU j.1 x hxfull, ?_⟩
    rw [hVeq (realIntoComplex x) j hx hj, hreal j.1 x hxfull]
  exact ⟨W₀, V, hW₀open, hKW₀, hVanalytic,
    fun x hx => hVreal x hx⟩

end Hilbert16.OneRateLayers
