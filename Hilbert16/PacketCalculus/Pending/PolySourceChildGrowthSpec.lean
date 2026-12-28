import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # A common growth coefficient for all recursive source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem le_sum_abs_of_mem {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (a : α) (ha : a ∈ S) : f a ≤ ∑ x ∈ S, |f x| := by
  calc
    f a ≤ |f a| := le_abs_self _
    _ ≤ ∑ x ∈ S, |f x| :=
      Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) ha

/- Source: 04-calculus.tex:280–309.
Unfold the actual finite sum polySourceChildGrowth. Each requested t and
recursive tuple is in its toFinset index; the corresponding nonnegative
polyGrowthConst is bounded by its absolute value and the two enclosing sums.
The side-need assertion is its actual polyFringeSideNeed summand, bounded by
its absolute value and the nonnegative remaining terms of polySideNeed.
-/
/-- The actual source-child coefficient bounds every recursive source and
its margin contribution is included in the polynomial side demand.
Source: 04-calculus.tex:280–309. -/
theorem polySourceChildGrowth_spec (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ) :
    0 ≤ polySourceChildGrowth A p R K ∧
      (∀ t : TransitionRequest m, t ∈ R.transitions →
        ∀ (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ),
          (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
            t.prefixValues t.budget →
          polyGrowthConst A.toPacketTuple q
            (polySourceChildLabels A.toPacketTuple q t.sign t.band α M)
            R.derivatives (polyInputGrowth A p R K) 1 ≤ polySourceChildGrowth A p R K) ∧
      4 * (polySourceChildGrowth A p R K + 1) / polySourceMargin A.toPacketTuple p R ≤
        polySideNeed A p R K := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold polySourceChildGrowth
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro q hq
    exact abs_nonneg _
  · intro t ht q α M hq
    unfold polySourceChildGrowth
    let childCoeff (u : TransitionRequest m)
        (v : PacketPolynomial s × Space u.band.val × ℝ) : ℝ :=
      polyGrowthConst A.toPacketTuple v.1
        (polySourceChildLabels A.toPacketTuple v.1 u.sign u.band v.2.1 v.2.2)
        R.derivatives (polyInputGrowth A p R K) 1
    let sources := polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget
    change childCoeff t (q, α, M) ≤
      ∑ u ∈ R.transitions.toFinset,
        ∑ v ∈ (polyTransitionSources A.toPacketTuple u.sign p u.band
          u.prefixValues u.budget).toFinset, |childCoeff u v|
    have ht' : t ∈ R.transitions.toFinset := List.mem_toFinset.mpr ht
    have hq' : (q, α, M) ∈ sources.toFinset := List.mem_toFinset.mpr hq
    have hqsum : childCoeff t (q, α, M) ≤
        ∑ v ∈ sources.toFinset, |childCoeff t v| :=
      le_sum_abs_of_mem sources.toFinset (childCoeff t) (q, α, M) hq'
    calc
      _ ≤ ∑ v ∈ sources.toFinset, |childCoeff t v| := hqsum
      _ ≤ ∑ u ∈ R.transitions.toFinset,
            ∑ v ∈ (polyTransitionSources A.toPacketTuple u.sign p u.band
              u.prefixValues u.budget).toFinset, |childCoeff u v| := by
          apply Finset.single_le_sum (f := fun u =>
            ∑ v ∈ (polyTransitionSources A.toPacketTuple u.sign p u.band
              u.prefixValues u.budget).toFinset, |childCoeff u v|)
          · intro u hu
            apply Finset.sum_nonneg
            intro v hv
            exact abs_nonneg _
          · exact ht'
  · have htransport : 0 ≤ polyGrowthTransport A p R K := by
      unfold polyGrowthTransport
      have hconst : 0 ≤ polyGrowthConst A.toPacketTuple p (polyGrowthLabels R) R.derivatives
          (polyInputGrowth A p R K) 1 :=
        polyGrowthConst_nonneg A.toPacketTuple p (polyGrowthLabels R) R.derivatives
          (polyInputGrowth A p R K) (by norm_num)
      positivity
    unfold polySideNeed
    calc
      polyFringeSideNeed A p R K ≤ |polyFringeSideNeed A p R K| := le_abs_self _
      _ ≤ 4 * (polyGrowthTransport A p R K + 1) +
            |polyFringeSideNeed A p R K| +
            ∑ e, |(A.evaluationMap e).sideNeed
              (polyOrdinarySourceRequest A.toPacketTuple p
                (polyTransitionClosure A.toPacketTuple p R)) K| := by
          have hbase : 0 ≤ 4 * (polyGrowthTransport A p R K + 1) := by
            positivity
          have hsum : 0 ≤ ∑ e, |(A.evaluationMap e).sideNeed
              (polyOrdinarySourceRequest A.toPacketTuple p
                (polyTransitionClosure A.toPacketTuple p R)) K| :=
            Finset.sum_nonneg fun e _ => abs_nonneg _
          linarith

end Hilbert16.PacketCalculus.SourceAlgebra
