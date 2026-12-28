import Hilbert16.AdditivePrimitives.ImproperParametric
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialPackage
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Construction of the canonical infinite-anchor primitive jets

At zero positive profiles the jets of a word primitive are obtained by
subtracting a formal truncation of a fixed reference order, which pays every
fixed power of the finite system, and integrating the residual of the
differentiated triangular equation from positive-real infinity. The
recursion runs on the length of the subword ending at a fixed letter.
Source: `06-additive.tex:978–1002`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

section Zero

variable {S : SlowProfileList} {p : ℕ}

theorem zeroPositiveArguments_idem (z : ComplexSpace (S.count + 1 + p)) :
    zeroPositiveArguments S (zeroPositiveArguments S z) = zeroPositiveArguments S z := by
  funext i; unfold zeroPositiveArguments; split_ifs <;> rfl

/-- Erasing the positive profiles is linear. -/
def zeroCLM (S : SlowProfileList) (p : ℕ) :
    ComplexSpace (S.count + 1 + p) →L[ℂ] ComplexSpace (S.count + 1 + p) :=
  ContinuousLinearMap.pi fun i =>
    if 0 < Fin.append (additiveSlowWeight S) (fun _ : Fin p => 0) i then 0
    else ContinuousLinearMap.proj i

theorem zeroCLM_apply (z : ComplexSpace (S.count + 1 + p)) :
    zeroCLM S p z = zeroPositiveArguments S z := by
  funext i; simp only [zeroCLM, zeroPositiveArguments, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

theorem continuous_zeroPositiveArguments :
    Continuous (zeroPositiveArguments S (p := p)) := by
  rw [show zeroPositiveArguments S (p := p) = zeroCLM S p from
    funext fun z => (zeroCLM_apply z).symm]
  exact (zeroCLM S p).continuous

theorem analyticAt_zeroPositiveArguments (z : ComplexSpace (S.count + 1 + p)) :
    AnalyticAt ℂ (zeroPositiveArguments S (p := p)) z := by
  rw [show zeroPositiveArguments S (p := p) = zeroCLM S p from
    funext fun z => (zeroCLM_apply z).symm]
  exact (zeroCLM S p).analyticAt z

variable {length D : ℕ} {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
  (C : RadialSlowCoefficients A B D)

theorem zeroPos_mem_box {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox)
    (R : ℝ) : zeroPositiveArguments S z ∈ C.box R := by
  have h : zeroPositiveArguments S z ∈ C.box 1 := hz
  refine ⟨?_, h.2⟩
  have heq : (fun i : Fin (S.count + 1) => zeroPositiveArguments S z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) =
      (fun i : Fin (S.count + 1) => zeroPositiveArguments S z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight S i then
        (Real.rpow 1 (additiveSlowWeight S i : ℝ) : ℂ) else 1)) := by
    funext i
    by_cases hi : 0 < additiveSlowWeight S i
    · have : zeroPositiveArguments S z (Fin.castAdd p i) = 0 := by
        simp [zeroPositiveArguments, Fin.append_left, hi]
      simp [this]
    · simp [hi]
  rw [heq]; exact h.1

theorem isOpen_zeroProfileBox : IsOpen C.zeroProfileBox :=
  (isOpen_coefBox C 1).preimage continuous_zeroPositiveArguments

theorem zeroPos_mem_zeroProfileBox {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.zeroProfileBox) : zeroPositiveArguments S z ∈ C.zeroProfileBox := by
  show zeroPositiveArguments S (zeroPositiveArguments S z) ∈ C.box 1
  rw [zeroPositiveArguments_idem]; exact hz

end Zero

section Construction

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/-- The fixed reference slow order of the residual integration. It exceeds
every word degree plus jet weight of the request by more than half the word
length plus one. -/
def infiniteOrder (A : AdditiveSlowSeries S p length) (D : ℕ) : ℕ :=
  comparisonOrder (A := A) (D := D) + 1

/-- Jets at zero positive profiles of the radial derivative of a formal
truncation, written with the truncated coefficients of the first letter. -/
def formalJetDerivative (B : FormalSlowPrimitives A) (e : Fin length) (k J : ℕ)
    (word : List (Fin (S.count + 1 + p))) (q w : ℝ) (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  complexProfileJet word (formalWordDeriv B e k J q w) (zeroPositiveArguments S z)

/-- The residual of the differentiated triangular equation against the formal
truncation of reference order. -/
def infiniteIntegrand (T : InfiniteRadialCoefficientJets C) (U : InfiniteWordJets S p)
    (e : Fin length) (k : ℕ) (word : List (Fin (S.count + 1 + p))) (q t : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  infiniteWordDerivative A T.value U e k word q t z -
    formalJetDerivative B e k (infiniteOrder A D) word q t z

/-- The infinite-anchor jets of the subword of length `d` ending at `k`. -/
def infiniteSolution (T : InfiniteRadialCoefficientJets C) :
    ℕ → ℕ → List (Fin (S.count + 1 + p)) → ℝ → ℝ → ComplexSpace (S.count + 1 + p) → ℂ
  | 0, _ => fun word _ _ _ => if word = [] then 1 else 0
  | d + 1, k =>
    if h : k - (d + 1) < length then fun word q w z =>
      formalRadialWordJet B (k - (d + 1)) k (infiniteOrder A D) word q w z -
        ∫ t in Ioi w, infiniteIntegrand T (fun _ _ => infiniteSolution T d k)
          ⟨k - (d + 1), h⟩ k word q t z
    else fun _ _ _ _ => 0

/-- The canonical infinite-anchor jets of the word `[i,k)`. -/
def infiniteValue (T : InfiniteRadialCoefficientJets C) : InfiniteWordJets S p :=
  fun i k word q w z => infiniteSolution T (k - i) k word q w z

end Construction

end Hilbert16.AdditiveA
