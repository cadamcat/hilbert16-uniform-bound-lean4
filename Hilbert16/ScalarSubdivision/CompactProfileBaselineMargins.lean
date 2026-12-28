import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CompactStateVariation
/-! # Compact regular baselines obtained after a uniform profile cut -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- A uniform positive margin on actual values passes to the compact
closure of sufficiently small-profile baselines. The unrestricted
baseline need only lie in the continuity domain.
Source: 09-subdivision.tex:384–401. -/
theorem compact_profile_baseline_margin {n r : ℕ} {X : Type*}
    (V : Set X) (b : X → Space n × ℝ) (profile : X → Space r)
    {W : Set ((Space n × Space r) × ℝ)} (hW : IsOpen W)
    (F : (Space n × Space r) × ℝ → ℝ) (hF : ContinuousOn F W)
    {K₀ : Set (Space n × ℝ)} (hK₀ : IsCompact K₀)
    (hb : ∀ x ∈ V, b x ∈ K₀)
    (hKW : ∀ q ∈ K₀, ((q.1, (0 : Space r)), q.2) ∈ W)
    {η : ℝ} (hη : 0 < η)
    (hmargin : ∀ x ∈ V, η ≤ F (((b x).1, profile x), (b x).2)) :
    ∃ δ : ℝ, 0 < δ ∧
      let K := closure (b '' {x | x ∈ V ∧ ‖profile x‖ < δ})
      IsCompact K ∧ K ⊆ K₀ ∧ ∀ q ∈ K, η / 2 ≤ F ((q.1, 0), q.2) := by
  obtain ⟨δ, hδ, hclose⟩ := compact_state_profile_variation hW F hF hK₀ hKW (half_pos hη)
  let S := b '' {x | x ∈ V ∧ ‖profile x‖ < δ}
  have hSK : S ⊆ K₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hb x hx.1
  have hclosure : closure S ⊆ K₀ := hK₀.isClosed.closure_subset_iff.mpr hSK
  have hbound : MapsTo (fun q : Space n × ℝ => F ((q.1, (0 : Space r)), q.2)) S (Ici (η / 2)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hc := (hclose (b x) (hb x hx.1) (profile x) 0 hx.2 (by simpa using hδ)).2
    simp only [add_zero] at hc
    have hm := hmargin x hx.1
    change η / 2 ≤ F (((b x).1, (0 : Space r)), (b x).2)
    linarith [(abs_lt.mp hc).2]
  have hcont : ContinuousOn (fun q : Space n × ℝ => F ((q.1, (0 : Space r)), q.2)) (closure S) :=
    hF.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun q hq => hKW q (hclosure hq))
  have hlim := hbound.closure_of_continuousOn hcont
  rw [isClosed_Ici.closure_eq] at hlim
  exact ⟨δ, hδ, hK₀.of_isClosed_subset isClosed_closure hclosure, hclosure, hlim⟩

#print axioms compact_profile_baseline_margin

end Hilbert16.ScalarSubdivision
