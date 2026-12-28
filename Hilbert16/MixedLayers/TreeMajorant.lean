import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Explicit majorants of ordered mixed trees

Each event contributes a Cauchy bound of the original field on fixed fast and
state polydisks, its amplitude monomial and one compensated fast-profile
integral; each homogeneous input leaf contributes the input bound.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The explicit Cauchy majorant of one ordered tree weight, including the
compensated fast-profile factor of every event.
Source: `08-mixed.tex:363–382`. -/
def mixedTreeMajorant (S : MixedSpec) (amplitude inputRadius : ℝ) (T : OrderedMixedTree S) : ℝ :=
  (4 * inputRadius) ^ T.inputCount * (1 + 4 / S.fastLower) ^ T.eventCount *
    ∏ e, (S.field.bound * (8 * amplitude / S.profileRadius) ^ additiveFastDegree (T.index e) *
      (2 / S.stateRadius) ^ (T.children e).length)

theorem mixedTreeMajorant_nonneg (S : MixedSpec) {amplitude inputRadius : ℝ}
    (ha : 0 ≤ amplitude) (hi : 0 ≤ inputRadius) (T : OrderedMixedTree S) :
    0 ≤ mixedTreeMajorant S amplitude inputRadius T := by
  unfold mixedTreeMajorant
  have hb := S.field.bound_positive.le
  have hf := S.fastLower_positive.le
  have hp := S.profileRadius_positive.le
  have hs := S.stateRadius_positive.le
  refine mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _)) ?_
  exact Finset.prod_nonneg fun e _ => by positivity

/-- The ordered-tree expansion of the actual kernel output on every admitted
real point, for every certificate within the given rooms.
Source: `08-mixed.tex:306–325,1491–1508`. -/
def MixedTreeRealExpansion (S : MixedSpec) (amplitude inputRadius parameterRadius : ℝ) : Prop :=
  ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
    C.amplitude ≤ amplitude → C.inputRadius ≤ inputRadius → C.parameterSlack ≤ parameterRadius →
    ∀ x ∈ K.domain,
    let (L, W, _, _, _, _) := C.layout x
    HasSum (fun T : OrderedMixedTree S => T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x))
      ((K.transfer x : ℂ) - mixedFreeOutput S (W : ℂ) (mixedKernelPoint C x))

theorem MixedTreeRealExpansion.mono {S : MixedSpec} {a i p a' i' p' : ℝ}
    (h : MixedTreeRealExpansion S a i p) (ha : a' ≤ a) (hi : i' ≤ i) (hp : p' ≤ p) :
    MixedTreeRealExpansion S a' i' p' :=
  fun n K C h1 h2 h3 x hx => h n K C (h1.trans ha) (h2.trans hi) (h3.trans hp) x hx

end Hilbert16.MixedLayers
