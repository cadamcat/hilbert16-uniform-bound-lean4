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
import Hilbert16.PacketCalculus.Pending.SourcePairFiniteBounds
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
/-! # A common finite envelope at every actual product source -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:280–309.
Take the envelope from polySourcePair_finite_bounds. For every actual u,
polySourceProductFactors_mem supplies both exact factor source occurrences,
and u.property identifies their prefix sum with alpha. This gives the child
pair count and prefactors. For the parent fiber count, split empty/nonempty;
an empty fiber has cardinal zero, while one chosen u gives the same bound on
its full fiber. Choose the envelope BEFORE tests; count repeated factors twice.
-/
/-- The original finite source list uniformly bounds every actual product
fiber, pair count and combined-weight prefactor.
Source: 04-calculus.tex:280–309. -/
theorem polySourceProduct_finite_bounds (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) (B D : ℝ) :
    ∃ V : ℝ, 1 ≤ V ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ),
        (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget →
        (Fintype.card (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          t.sign t.band.castSucc α) : ℝ) ≤ V ∧
        ∀ u : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          t.sign t.band.castSucc α,
          ((sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band u.val.1
              (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms.card : ℝ) *
            ((sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band u.val.2
              (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms.card : ℝ) ≤ V ∧
          ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band u.val.1
              (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms,
            ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band u.val.2
              (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms,
              ∀ word ∈ R.derivatives,
                polySourcePairJetFactor F t.band (a + c) B D word ≤ V := by
  classical
  obtain ⟨V, hV, hPair⟩ := polySourcePair_finite_bounds A p R B D
  refine ⟨V, hV, ?_⟩
  intro t ht f g α M hmul
  have hFactors := polySourceProductFactors_mem A t.sign t.band p f g
    t.prefixValues α t.budget M hmul
  have hsum (u : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
      t.sign t.band.castSucc α) : u.val.1 + u.val.2 = α := by
    have hu : u.val ∈ rawPrefixProductFiber (polyRawFamily A f).tree
        (polyRawFamily A g).tree t.sign (Nat.le_of_lt t.band.isLt) α := by
      exact (finite_rawPrefixProductFiber (polyRawFamily A f).tree
        (polyRawFamily A g).tree t.sign (Nat.le_of_lt t.band.isLt) α).mem_toFinset.mp
          u.property
    exact hu.2.2
  have hEach (u : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
      t.sign t.band.castSucc α) :
      ((sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms.card : ℝ) *
        ((sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms.card : ℝ) ≤ V ∧
      ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)).terms,
        ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band u.val.2
            (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)).terms,
          ∀ word ∈ R.derivatives,
            polySourcePairJetFactor F t.band (a + c) B D word ≤ V := by
    have h := hPair t ht f u.val.1
      (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
      (hFactors u).1
      g u.val.2
      (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
      (hFactors u).2
    exact ⟨h.1, h.2.2⟩
  have hParent :
      (Fintype.card (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        t.sign t.band.castSucc α) : ℝ) ≤ V := by
    by_cases hne : Nonempty (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
    · let u := Classical.choice hne
      have h := hPair t ht f u.val.1
        (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
        (hFactors u).1
        g u.val.2
        (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
        (hFactors u).2
      have hu := hsum u
      simpa [hu] using h.2.1
    · haveI : IsEmpty (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        t.sign t.band.castSucc α) := ⟨fun u => hne ⟨u⟩⟩
      have hzero :
          (Fintype.card (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
            t.sign t.band.castSucc α) : ℝ) = 0 := by
        simp
      rw [hzero]
      exact (show (0 : ℝ) ≤ 1 by norm_num).trans hV
  exact ⟨hParent, hEach⟩

end Hilbert16.PacketCalculus.SourceAlgebra
