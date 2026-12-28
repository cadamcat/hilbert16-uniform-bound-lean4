import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTaylorEquiv
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningTruncation
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Exact full positive owning fibers of completed Taylor coefficients -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {sign : Bool} {j : Fin m}
  {a budget : ℝ} {N : ℕ} {c : ℝ}

/-- Reindexing the completed word fiber preserves the exact finite
coefficient, with every ordered coloring and factorial left intact. -/
theorem sum_completed_owning_coefficients
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (hc : 0 < c) (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (value : Fin s → ℝ → ℂ) :
    (∑ p : CompletedPrefixTaylorIndex A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a),
      (1 / (p.1.val.length.factorial : ℂ)) *
        analyticCoordinateJet (List.ofFn p.2.val) f y *
        ∏ q, value (p.2.val q) (completedOwningScalar p q)) =
      finiteTaylorFiberCoefficient (fun i => (trunc i).terms.filter (0 < ·)) N f y value a := by
  classical
  let e := completedOwningTaylorEquiv trunc ha hc hgap hcutoff
  calc
    _ = ∑ u : {u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N //
        finiteTaylorExponent u = a}, finiteTaylorCoefficient f y value u.val := by
      apply Fintype.sum_equiv e
      intro p
      exact (completedToFiniteOwningTaylorIndex_coefficient trunc ha hc hgap hcutoff p f y value).symm
    _ = _ := by
      unfold finiteTaylorFiberCoefficient
      symm
      exact Finset.sum_subtype _ (by simp) (finiteTaylorCoefficient f y value)

/-- The SAME completed representative has the finite owning-fiber
formula whenever its original factors have the supplied actual values.
No representative or ordinary coefficient is replaced. -/
theorem completedRawTaylorRepresentative_owning_value
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 budget) (ha : a ≤ budget)
    (hc : 0 < c) (hgap : ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → c ≤ v)
    (hcutoff : a < (N : ℝ) * c)
    (R : CompletedRawTaylorRepresentative A sign ⟨j.val + 1, by omega⟩ (Fin.snoc 0 a))
    (f : ComplexSpace s → ℂ) (x : ComplexSpace (n + k)) (value : Fin s → ℝ → ℂ)
    (hfactor : ∀ p q,
      ((A.core (p.2.val q)).raw sign
        ⟨⟨j.val + 1, by omega⟩, exponentCoordinates (j.val + 1) (p.1.val.get q)⟩).value
          (R.factor p q) x = value (p.2.val q) (completedOwningScalar p q)) :
    R.value f x = finiteTaylorFiberCoefficient (fun i => (trunc i).terms.filter (0 < ·)) N f
      (R.base.tuple x) value a := by
  rw [← sum_completed_owning_coefficients trunc ha hc hgap hcutoff f (R.base.tuple x) value]
  unfold CompletedRawTaylorRepresentative.value
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (fun z => (1 / (p.1.val.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x) * z)
  exact Finset.prod_congr rfl (fun q _ => hfactor p q)

end Hilbert16.AnalyticOperations
