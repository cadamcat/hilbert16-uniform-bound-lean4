import Mathlib.Analysis.Analytic.Linear
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
/-!
# Linear pullback of real analytic germs

Composition with a continuous linear map preserves analytic germs at the
origin and their ring operations. The construction uses composition on
function germs, so it is independent of the representative.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Pullback of analytic germs along a continuous linear map preserving the origin. -/
noncomputable def analyticGermPullback {m n : ℕ}
    (L : Space m →L[ℝ] Space n) : AnalyticGerm n →+* AnalyticGerm m := by
  have hL : Tendsto L (𝓝 (0 : Space m)) (𝓝 (0 : Space n)) := by
    simpa only [map_zero] using L.continuous.tendsto (0 : Space m)
  refine
    { toFun := fun a => ⟨a.val.compTendsto L hL, ?_⟩
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · rcases a.property with ⟨f, hf, hfa⟩
    refine ⟨f ∘ L, hf.comp_of_eq (L.analyticAt 0) (map_zero L), ?_⟩
    rw [← hfa]
    rfl
  · apply Subtype.ext
    rfl
  · rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl
  · rintro ⟨a, f, hf, rfl⟩ ⟨b, g, hg, rfl⟩
    apply Subtype.ext
    rfl

/-- A splitting of linear maps induces a splitting of analytic-germ pullbacks. -/
theorem analyticGermPullback_leftInverse {m n : ℕ}
    (L : Space m →L[ℝ] Space n) (J : Space n →L[ℝ] Space m)
    (hLJ : L.comp J = ContinuousLinearMap.id ℝ (Space n)) :
    Function.LeftInverse (analyticGermPullback J) (analyticGermPullback L) := by
  rintro ⟨a, f, hf, rfl⟩
  apply Subtype.ext
  change ((fun x : Space n => f (L (J x))) : Germ (𝓝 (0 : Space n)) ℝ) =
    (f : Germ (𝓝 (0 : Space n)) ℝ)
  apply Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun x => by
    have hpoint := congrArg (fun T : Space n →L[ℝ] Space n => T x) hLJ
    change L (J x) = x at hpoint
    exact congrArg f hpoint

end Hilbert16.Preparation
