import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.AdjustedPacketBackgrounds
import Hilbert16.EliminationCharts.BackgroundEvaluation
import Hilbert16.EliminationCharts.PacketPerturbationHierarchy
import Hilbert16.FlagSequences.BackgroundEnvelope
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.FreeBackgroundCut
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.UniformBackgrounds
/-!
# Saturation cuts at fixed free scales

Mutual finite exponential envelopes preserve height classes. The uniform
leading-child estimates then transfer the dependent/free logarithmic cut
between actual flags with the same independent free values.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences

variable {m k : ℕ} {F : FlagSignature m k}

/-- Convergent actual backgrounds eventually lie in one fixed box. -/
theorem flag_background_eventually_bounded (A : FlagSequence F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q in atTop, ∀ i, |A.background q i| ≤ M := by
  obtain ⟨K, hK⟩ := eventually_abs_bound A.background_converges.norm
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK] with q hq i
  exact (norm_le_pi_norm (A.background q) i).trans (by
    simpa only [Real.norm_eq_abs, abs_norm] using hq.trans (le_max_left K 0))

/-- Same-free actual scales are precisely triangular reevaluations at
their actual backgrounds. Source: `02-flags.tex:192–217`. -/
theorem sameFree_scale_eq_reevaluation (A B : FlagSequence F)
    (hfree : ∀ q i, i ∈ Set.range F.freeNode → B.scale q i = A.scale q i)
    (q : ℕ) : B.scale q = (flagBackgroundVariation A).scale q (B.background q) := by
  apply triangular_scale_unique (F := F) _ _ (B.background q)
    (B.positive q) ((flagBackgroundVariation A).positive q _)
  · intro i hi
    rw [variation_free_value (flagBackgroundVariation A) i hi]
    exact hfree q i hi
  · exact B.exact_dependency q
  · exact (flagBackgroundVariation A).dependent q _

/-- A bounded actual background change has a fixed finite exponential
envelope at each node. Source: `02-flags.tex:223–229`. -/
theorem sameFree_exponential_envelope (A B : FlagSequence F)
    (hfree : ∀ q i, i ∈ Set.range F.freeNode → B.scale q i = A.scale q i)
    (i : Fin m) : ∀ᶠ q in atTop,
      B.scale q i ≤ (Real.exp^[2 * (m - i.val)]) (A.scale q i) := by
  obtain ⟨M, hM, hb⟩ := flag_background_eventually_bounded B
  have h := (backgroundSequence_tendsto B.background M hb).eventually
    (background_exponential_envelope A (flagBackgroundVariation A) M hM i)
  filter_upwards [h] with q hq
  simpa only [← sameFree_scale_eq_reevaluation A B hfree q] using hq

/-- Nodewise mutual finite exponential bounds transport height classes. -/
theorem sameHeight_of_mutual_envelopes (A B : FlagSequence F)
    (hAB : ∀ i, ∃ N : ℕ, ∀ᶠ q in atTop, A.scale q i ≤ (Real.exp^[N]) (B.scale q i))
    (hBA : ∀ i, ∃ N : ℕ, ∀ᶠ q in atTop, B.scale q i ≤ (Real.exp^[N]) (A.scale q i))
    (i j : Fin m) (h : SameHeight B i j) : SameHeight A i j := by
  have bound (i j : Fin m)
      (hij : ∃ N : ℕ, ∀ᶠ q in atTop, B.scale q i ≤ (Real.exp^[N]) (B.scale q j)) :
      ∃ N : ℕ, ∀ᶠ q in atTop, A.scale q i ≤ (Real.exp^[N]) (A.scale q j) := by
    obtain ⟨p, hp⟩ := hAB i
    obtain ⟨r, hr⟩ := hBA j
    obtain ⟨s, hs⟩ := hij
    refine ⟨p + (s + r), ?_⟩
    filter_upwards [hp, hs, hr] with q hqp hqs hqr
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact hqp.trans ((Real.exp_monotone.iterate p)
      (hqs.trans ((Real.exp_monotone.iterate s) hqr)))
  exact ⟨bound i j h.1, bound j i h.2⟩

/-- Background changes at fixed free values preserve every actual height
class, in both directions. Source: `02-flags.tex:223–230`. -/
theorem sameFree_sameHeight_iff (A B : FlagSequence F)
    (hfree : ∀ q i, i ∈ Set.range F.freeNode → B.scale q i = A.scale q i)
    (i j : Fin m) : SameHeight B i j ↔ SameHeight A i j := by
  have hBA (l : Fin m) := sameFree_exponential_envelope A B hfree l
  have hAB (l : Fin m) := sameFree_exponential_envelope B A
    (fun q i hi => (hfree q i hi).symm) l
  exact ⟨sameHeight_of_mutual_envelopes A B
      (fun l => ⟨_, hAB l⟩) (fun l => ⟨_, hBA l⟩) i j,
    sameHeight_of_mutual_envelopes B A
      (fun l => ⟨_, hBA l⟩) (fun l => ⟨_, hAB l⟩) i j⟩

/-- The dependent/free cut survives an actual bounded-background change
at fixed free inputs. Height selection for the new flag is independent.
Source: `02-flags.tex:232–247`. -/
theorem sameFree_saturation_cut (A B : FlagSequence F) (hA : Saturated A)
    (hfree : ∀ q i, i ∈ Set.range F.freeNode → B.scale q i = A.scale q i)
    (i j : Fin m) (hi : i ∉ Set.range F.freeNode) (hj : j ∈ Set.range F.freeNode)
    (hclass : SameHeight B i j) :
    i < j ∧ Tendsto (fun q => Real.log (B.scale q j) / Real.log (B.scale q i))
      atTop (𝓝 0) := by
  have hij := (hA.2 i j hi hj ((sameFree_sameHeight_iff A B hfree i j).mp hclass)).1
  refine ⟨hij, ?_⟩
  obtain ⟨M, hM, hb⟩ := flag_background_eventually_bounded B
  let V := flagBackgroundVariation A
  let T : BackgroundTail V M i := {
    divergent := fun l _ => (background_uniform_hierarchy A V hA M hM l).1
    separated := fun l r _ hlr => (background_uniform_hierarchy A V hA M hM l).2 r hlr }
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hn := tail_free_log_negligible A V hA M i hi T first hafter hbefore j hj hij
  have hd := tail_dependent_log_limit V M i hi T first hafter hbefore
  have h := ((hn.div hd hpositive.ne').comp
    (backgroundSequence_tendsto B.background M hb))
  simp only [zero_div] at h
  apply h.congr' (Eventually.of_forall fun q => ?_)
  change (Real.log (V.scale q (B.background q) j) / V.scale q (B.background q) first) /
    (Real.log (V.scale q (B.background q) i) / V.scale q (B.background q) first) = _
  rw [← sameFree_scale_eq_reevaluation A B hfree q]
  field_simp [(B.positive q first).ne']

end Hilbert16.EliminationCharts

#print axioms Hilbert16.EliminationCharts.flag_background_eventually_bounded
#print axioms Hilbert16.EliminationCharts.sameFree_scale_eq_reevaluation
#print axioms Hilbert16.EliminationCharts.sameFree_exponential_envelope
#print axioms Hilbert16.EliminationCharts.sameHeight_of_mutual_envelopes
#print axioms Hilbert16.EliminationCharts.sameFree_sameHeight_iff
#print axioms Hilbert16.EliminationCharts.sameFree_saturation_cut
