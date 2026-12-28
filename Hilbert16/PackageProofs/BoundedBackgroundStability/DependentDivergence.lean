import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
/-! # Divergence from the positive leading child of a triangular relation -/

noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A current dependent logarithm is asymptotic to its actual leading child,
using only the hierarchy already established in its later suffix.
Source: 02-flags.tex:232–237. -/
theorem dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    (Z : ℕ → Space m → Space m) (hpos : ∀ q b i, 0 < Z q b i)
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (M : ℝ) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hdiv : ∀ j, i < j → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j)
      (boundedBackgroundFilter m M) atTop)
    (hsep : ∀ j l, i < j → j < l →
      Tendsto (fun t : ℕ × Space m => Z t.1 t.2 l / Z t.1 t.2 j)
        (boundedBackgroundFilter m M) (𝓝 0))
    (first : Fin m) (hafter : i < first)
    (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun t : ℕ × Space m => Real.log (Z t.1 t.2 i) / Z t.1 t.2 first)
      (boundedBackgroundFilter m M) (𝓝 (F.coefficient i first)) := by
  have h := suffix_affine_limit (fun j (t : ℕ × Space m) => Z t.1 t.2 j)
    first (fun t => hpos t.1 t.2 first) (hdiv first hafter)
    (fun j hj => hsep first j hafter hj) (F.coefficient i) hbefore
    (fun t => t.2 i) ⟨M, (background_box_eventually m M).mono fun _ h => h i⟩
  apply h.congr' (Eventually.of_forall fun t => ?_)
  rw [hdep t.1 t.2 i hi]

/-- A dependent node diverges when its actual positive leading suffix has
already been processed on the full bounded-background box.
Source: 02-flags.tex:232–237. -/
theorem dependent_divergent {m k : ℕ} {F : FlagSignature m k}
    (Z : ℕ → Space m → Space m) (hpos : ∀ q b i, 0 < Z q b i)
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (M : ℝ) (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hdiv : ∀ j, i < j → Tendsto (fun t : ℕ × Space m => Z t.1 t.2 j)
      (boundedBackgroundFilter m M) atTop)
    (hsep : ∀ j l, i < j → j < l →
      Tendsto (fun t : ℕ × Space m => Z t.1 t.2 l / Z t.1 t.2 j)
        (boundedBackgroundFilter m M) (𝓝 0)) :
    Tendsto (fun t : ℕ × Space m => Z t.1 t.2 i)
      (boundedBackgroundFilter m M) atTop := by
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hlog := divergent_of_positive_ratio (hdiv first hafter) hpositive
    (dependent_log_limit Z hpos hdep M i hi hdiv hsep first hafter hbefore)
  have h := Real.tendsto_exp_atTop.comp hlog
  apply h.congr' (Eventually.of_forall fun t => ?_)
  exact Real.exp_log (hpos t.1 t.2 i)

#print axioms dependent_log_limit
#print axioms dependent_divergent

end Hilbert16.PackageProofs.BoundedBackgroundStability
