import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Uniform profile and state variation near compact baseline families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

/-- Continuity is uniform for simultaneous small profile and state
perturbations along a compact paired baseline. Source: 09-subdivision.tex:365–401. -/
theorem compact_state_profile_variation {n r : ℕ}
    {W : Set ((Space n × Space r) × ℝ)} (hW : IsOpen W)
    (F : (Space n × Space r) × ℝ → ℝ) (hF : ContinuousOn F W)
    {K : Set (Space n × ℝ)} (hK : IsCompact K)
    (hKW : ∀ q ∈ K, ((q.1, (0 : Space r)), q.2) ∈ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, ∀ X : Space r, ∀ t : ℝ,
      ‖X‖ < δ → |t| < δ →
      ((q.1, X), q.2 + t) ∈ W ∧
        |F ((q.1, X), q.2 + t) - F ((q.1, 0), q.2)| < ε := by
  let A : (Space n × ℝ) × (Space r × ℝ) → (Space n × Space r) × ℝ :=
    fun v => ((v.1.1, v.2.1), v.1.2 + v.2.2)
  let B : (Space n × ℝ) × (Space r × ℝ) → (Space n × Space r) × ℝ :=
    fun v => ((v.1.1, 0), v.1.2)
  have hA : Continuous A := (continuous_fst.fst.prodMk continuous_snd.fst).prodMk
    (continuous_fst.snd.add continuous_snd.snd)
  have hB : Continuous B := (continuous_fst.fst.prodMk continuous_const).prodMk continuous_fst.snd
  let V := A ⁻¹' W ∩ B ⁻¹' W
  have hV : IsOpen V := (hW.preimage hA).inter (hW.preimage hB)
  have hdiff : ContinuousOn (fun v => |F (A v) - F (B v)|) V :=
    ((hF.comp hA.continuousOn (fun _ hv => hv.1)).sub
      (hF.comp hB.continuousOn (fun _ hv => hv.2))).abs
  have hopen : IsOpen (V ∩ (fun v => |F (A v) - F (B v)|) ⁻¹' Iio ε) :=
    hdiff.isOpen_inter_preimage hV isOpen_Iio
  have hslice : K ×ˢ ({0} : Set (Space r × ℝ)) ⊆
      V ∩ (fun v => |F (A v) - F (B v)|) ⁻¹' Iio ε := by
    rintro ⟨q, u⟩ ⟨hq, hu⟩
    have hu0 : u = 0 := mem_singleton_iff.mp hu
    subst u
    simpa only [V, A, B, Prod.fst_zero, Prod.snd_zero, add_zero, mem_inter_iff,
      mem_preimage, sub_self, abs_zero, mem_Iio] using
      (show (((q.1, 0), q.2) ∈ W ∧ ((q.1, 0), q.2) ∈ W) ∧ 0 < ε from
        ⟨⟨hKW q hq, hKW q hq⟩, hε⟩)
  obtain ⟨O, Q, _, hQ, hKO, h0Q, hOQ⟩ := generalized_tube_lemma hK isCompact_singleton hopen hslice
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hQ 0 (h0Q (mem_singleton 0))
  refine ⟨δ, hδ, fun q hq X t hX ht => ?_⟩
  have hmem : (X, t) ∈ Q := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
      using And.intro hX ht)
  have h := hOQ (show (q, (X, t)) ∈ O ×ˢ Q from ⟨hKO hq, hmem⟩)
  exact ⟨h.1.1, h.2⟩

#print axioms compact_state_profile_variation

end Hilbert16.ScalarSubdivision
