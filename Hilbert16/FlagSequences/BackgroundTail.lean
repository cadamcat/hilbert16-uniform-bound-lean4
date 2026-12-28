import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.FlagSequences.UniformBackgrounds
/-!
# The processed suffix of a background variation

Descending induction retains the actual uniform divergence and scale ratios
of all later nodes. An exact dependent relation then gives the current
logarithm's positive leading asymptotic and divergence.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Actual uniform hierarchy information strictly after a given node. -/
structure BackgroundTail {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F}
    (V : RealBackgroundVariation A) (M : ℝ) (i : Fin m) : Prop where
  divergent : ∀ j, i < j → Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j)
    (backgroundVariationFilter m M) atTop
  separated : ∀ j l, i < j → j < l →
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 l / V.scale t.1 t.2 j)
      (backgroundVariationFilter m M) (𝓝 0)

/-- The current dependent logarithm has the asymptotic value of its actual
leading child, using only the already processed suffix. -/
theorem tail_dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A) (M : ℝ) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (T : BackgroundTail V M i)
    (first : Fin m) (hafter : i < first) (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun t : ℕ × Space m => Real.log (V.scale t.1 t.2 i) / V.scale t.1 t.2 first)
      (backgroundVariationFilter m M) (𝓝 (F.coefficient i first)) := by
  have h := suffix_affine_limit (fun j (t : ℕ × Space m) => V.scale t.1 t.2 j)
    first (fun t => V.positive t.1 t.2 first) (T.divergent first hafter)
    (fun j hj => T.separated first j hafter hj) (F.coefficient i) hbefore
    (fun t => t.2 i) ⟨M, (background_box_eventually m M).mono fun _ h => h i⟩
  apply h.congr' (Eventually.of_forall fun t => ?_)
  rw [V.dependent t.1 t.2 i hi]

/-- Every dependent node diverges once its actual leading suffix has been
processed. Source: 02-flags.tex:232–237. -/
theorem tail_dependent_divergent {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A) (M : ℝ) (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (T : BackgroundTail V M i) :
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) atTop := by
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hlog := divergent_of_positive_ratio (T.divergent first hafter) hpositive
    (tail_dependent_log_limit V M i hi T first hafter hbefore)
  have h := Real.tendsto_exp_atTop.comp hlog
  apply h.congr' (Eventually.of_forall fun t => ?_)
  exact Real.exp_log (V.positive t.1 t.2 i)

/-- The same leading relation on the original selected sequence, without
any background variation. -/
theorem original_dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (first : Fin m) (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun q => Real.log (A.scale q i) / A.scale q first)
      atTop (𝓝 (F.coefficient i first)) := by
  have h := suffix_affine_limit (fun j q => A.scale q j) first (fun q => A.positive q first)
    (A.diverges first) (fun j hj => A.hierarchy first j hj) (F.coefficient i) hbefore
    (fun q => A.background q i)
    (eventually_abs_bound ((tendsto_pi_nhds.mp A.background_converges) i))
  apply h.congr' (Eventually.of_forall fun q => ?_)
  rw [A.exact_dependency q i hi]

#print axioms tail_dependent_log_limit
#print axioms tail_dependent_divergent
#print axioms original_dependent_log_limit

end Hilbert16.FlagSequences
