import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Finite pair prefactors on the actual source list -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
For each original transition enumerate TWO copies of its actual finite
source list, the two canonical child sets and R.derivatives. Include the
product child count, the parent-fiber count at the sum of the two prefixes,
and absolute pair prefactors in a finite nonnegative sum, adding one.
Each requested datum is a term of that sum. This counts two occurrences
also when the source tuples coincide; no distinctness or test is chosen.
-/
/-- One finite envelope bounds the pair counts, parent fibers and all
actual combined-weight prefactors before any test is chosen.
Source: 04-calculus.tex:280–309. -/
theorem polySourcePair_finite_bounds (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) (B D : ℝ) :
    ∃ V : ℝ, 1 ≤ V ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ),
        (f, α, Mf) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget →
        ∀ (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ),
        (g, β, Mg) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget →
        ((sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band α Mf).terms.card : ℝ) *
            ((sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band β Mg).terms.card : ℝ) ≤ V ∧
          (Fintype.card (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
            t.sign t.band.castSucc (α + β)) : ℝ) ≤ V ∧
          ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band α Mf).terms,
            ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band β Mg).terms,
              ∀ word ∈ R.derivatives,
                polySourcePairJetFactor F t.band (a + c) B D word ≤ V := by
  classical
  let pairBound := fun (t : TransitionRequest m)
      (x y : PacketPolynomial s × Space t.band.val × ℝ) =>
    let X := (sourcePrefixTruncation (polyRawFamily A x.1).tree
      t.sign t.band x.2.1 x.2.2).terms
    let Y := (sourcePrefixTruncation (polyRawFamily A y.1).tree
      t.sign t.band y.2.1 y.2.2).terms
    ((X.card : ℝ) * (Y.card : ℝ)) +
      ((Fintype.card (RawProductIndex (polyRawFamily A x.1) (polyRawFamily A y.1)
        t.sign t.band.castSucc (x.2.1 + y.2.1)) : ℝ) +
        ∑ a ∈ X, ∑ c ∈ Y, ∑ word ∈ R.derivatives,
          |polySourcePairJetFactor F t.band (a + c) B D word|)
  let transitionBound := fun (t : TransitionRequest m) =>
    ∑ x ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
      ∑ y ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
        pairBound t x y
  let totalBound :=
    ∑ t ∈ R.transitions.toFinset, transitionBound t
  have hpairBound_nonneg : ∀ (t : TransitionRequest m)
      (x y : PacketPolynomial s × Space t.band.val × ℝ),
      0 ≤ pairBound t x y := by
    intro t x y
    dsimp [pairBound]
    positivity
  have htransitionBound_nonneg : ∀ t : TransitionRequest m,
      0 ≤ transitionBound t := by
    intro t
    dsimp [transitionBound]
    exact Finset.sum_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => hpairBound_nonneg t x y
  have htotalBound_nonneg : 0 ≤ totalBound := by
    dsimp [totalBound]
    exact Finset.sum_nonneg fun t ht => htransitionBound_nonneg t
  refine ⟨1 + totalBound,
    le_add_of_nonneg_right htotalBound_nonneg, ?_⟩
  intro t ht f α Mf hf g β Mg hg
  let x : PacketPolynomial s × Space t.band.val × ℝ := (f, α, Mf)
  let y : PacketPolynomial s × Space t.band.val × ℝ := (g, β, Mg)
  have hx : x ∈
      (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset :=
    List.mem_toFinset.mpr hf
  have hy : y ∈
      (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset :=
    List.mem_toFinset.mpr hg
  have hinner : pairBound t x y ≤
      ∑ y' ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
        pairBound t x y' := by
    apply Finset.single_le_sum
    · intro y' hy'
      exact hpairBound_nonneg t x y'
    · exact hy
  have houter :
      (∑ y' ∈ (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
        pairBound t x y') ≤ transitionBound t := by
    dsimp [transitionBound]
    refine Finset.single_le_sum
      (f := fun x' => ∑ y' ∈
        (polyTransitionSources A t.sign p t.band t.prefixValues t.budget).toFinset,
          pairBound t x' y')
      ?_ hx
    intro x' hx'
    exact Finset.sum_nonneg fun y' hy' => hpairBound_nonneg t x' y'
  have ht : t ∈ R.transitions.toFinset := List.mem_toFinset.mpr ht
  have htotal : transitionBound t ≤ totalBound := by
    dsimp [totalBound]
    exact Finset.single_le_sum
      (fun t' ht' => htransitionBound_nonneg t') ht
  have hbudget : pairBound t x y ≤ 1 + totalBound :=
    (hinner.trans houter).trans
      (htotal.trans (le_add_of_nonneg_left zero_le_one))
  let X := (sourcePrefixTruncation (polyRawFamily A f).tree
    t.sign t.band α Mf).terms
  let Y := (sourcePrefixTruncation (polyRawFamily A g).tree
    t.sign t.band β Mg).terms
  let pairCount : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  let parentCount : ℝ :=
    (Fintype.card (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
      t.sign t.band.castSucc (α + β)) : ℝ)
  let factorSum : ℝ :=
    ∑ a ∈ X, ∑ c ∈ Y, ∑ word ∈ R.derivatives,
      |polySourcePairJetFactor F t.band (a + c) B D word|
  have hbudget' : pairCount + (parentCount + factorSum) ≤ 1 + totalBound := by
    simpa [pairBound, pairCount, parentCount, factorSum, X, Y, x, y] using hbudget
  have hpairCount_nonneg : 0 ≤ pairCount := by
    dsimp [pairCount]
    positivity
  have hparentCount_nonneg : 0 ≤ parentCount := by
    dsimp [parentCount]
    positivity
  have hfactorSum_nonneg : 0 ≤ factorSum := by
    dsimp [factorSum]
    exact Finset.sum_nonneg fun a ha =>
      Finset.sum_nonneg fun c hc =>
        Finset.sum_nonneg fun word hw => abs_nonneg _
  have hpairCount_bound : pairCount ≤ 1 + totalBound := by
    linarith
  have hparentCount_bound : parentCount ≤ 1 + totalBound := by
    linarith
  constructor
  · change pairCount ≤ 1 + totalBound
    exact hpairCount_bound
  constructor
  · change parentCount ≤ 1 + totalBound
    exact hparentCount_bound
  · intro a ha c hc word hw
    have habs :
        |polySourcePairJetFactor F t.band (a + c) B D word| ≤ factorSum := by
      dsimp [factorSum]
      calc
        |polySourcePairJetFactor F t.band (a + c) B D word| ≤
            ∑ word' ∈ R.derivatives,
              |polySourcePairJetFactor F t.band (a + c) B D word'| :=
          by
            refine Finset.single_le_sum
              (f := fun word' =>
                |polySourcePairJetFactor F t.band (a + c) B D word'|)
              ?_ hw
            intro word' hw'
            exact abs_nonneg _
        _ ≤ ∑ c' ∈ Y, ∑ word' ∈ R.derivatives,
              |polySourcePairJetFactor F t.band (a + c') B D word'| :=
          by
            refine Finset.single_le_sum
              (f := fun c' => ∑ word' ∈ R.derivatives,
                |polySourcePairJetFactor F t.band (a + c') B D word'|)
              ?_ hc
            intro c' hc'
            exact Finset.sum_nonneg fun word' hw' => abs_nonneg _
        _ ≤ ∑ a' ∈ X, ∑ c' ∈ Y, ∑ word' ∈ R.derivatives,
              |polySourcePairJetFactor F t.band (a' + c') B D word'| :=
          by
            refine Finset.single_le_sum
              (f := fun a' => ∑ c' ∈ Y, ∑ word' ∈ R.derivatives,
                |polySourcePairJetFactor F t.band (a' + c') B D word'|)
              ?_ ha
            intro a' ha'
            exact Finset.sum_nonneg fun c' hc' =>
              Finset.sum_nonneg fun word' hw' => abs_nonneg _
    have hfactor_bound :
        polySourcePairJetFactor F t.band (a + c) B D word ≤ 1 + totalBound := by
      exact (le_abs_self _).trans (habs.trans (by linarith))
    exact hfactor_bound

end Hilbert16.PacketCalculus.SourceAlgebra
