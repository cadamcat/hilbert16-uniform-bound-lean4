import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Reference rates with matched background jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- Matching the background values and first derivatives at a real
coordinate preserves the reference logarithms and rates at that coordinate
when the free logarithms agree. Source: `02-flags.tex:338–364,735–773`;
`04-calculus.tex:795–812`. -/
theorem referenceLogs_rates_eq_at_sample
    {m k : ℕ} {F : FlagSignature m k} (P Q : FreePath F) {u : ℝ}
    (pastP : P.start < u) (pastQ : Q.start < u) (freeLog : P.freeLog = Q.freeLog)
    (background : P.referenceBackground u = Q.referenceBackground u)
    (backgroundRate : ∀ l, deriv (fun v => P.referenceBackground v l) u =
      deriv (fun v => Q.referenceBackground v l) u) :
    ∀ i, P.referenceLog i u = Q.referenceLog i u ∧ P.rate i u = Q.rate i u := by
  classical
  have dependentRate (S : FreePath F) (past : S.start < u) (i : Fin m)
      (dependent : i ∉ Set.range F.freeNode) :
      S.rate i u =
        (∑ j, F.coefficient i j * (Real.exp (S.referenceLog j u) * S.rate j u)) +
          deriv (fun v => S.referenceBackground v i) u := by
    have logs (j : Fin m) : HasDerivAt (S.referenceLog j) (S.rate j u) u :=
      ((S.referenceLog_smooth j).differentiable (by simp) u).hasDerivAt
    have bg : Differentiable ℝ (fun v => S.referenceBackground v i) :=
      ((contDiff_apply ℝ ℝ i).comp S.referenceBackground_smooth).differentiable (by simp)
    have sum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      ((logs j).exp).const_mul (F.coefficient i j))
    have agreement : S.referenceLog i =ᶠ[𝓝 u]
        (fun v => (∑ j, F.coefficient i j * Real.exp (S.referenceLog j v)) +
          S.referenceBackground v i) := by
      filter_upwards [Ioi_mem_nhds past] with v hv
      exact S.dependent_agreement i v hv dependent
    exact agreement.deriv_eq.trans (sum.add (bg u).hasDerivAt).deriv
  suffices agrees : ∀ d (i : Fin m), m - i.val = d →
      P.referenceLog i u = Q.referenceLog i u ∧ P.rate i u = Q.rate i u by
    intro i
    exact agrees (m - i.val) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d earlier =>
    intro i distance
    by_cases free : i ∈ Set.range F.freeNode
    · obtain ⟨j, rfl⟩ := free
      have eq : P.referenceLog (F.freeNode j) =ᶠ[𝓝 u] Q.referenceLog (F.freeNode j) := by
        filter_upwards [Ioi_mem_nhds pastP, Ioi_mem_nhds pastQ] with v hvP hvQ
        rw [P.free_agreement j v hvP, Q.free_agreement j v hvQ, freeLog]
      exact ⟨eq.eq_of_nhds, eq.deriv_eq⟩
    · have children (j : Fin m) (higher : i < j) :
          P.referenceLog j u = Q.referenceLog j u ∧ P.rate j u = Q.rate j u :=
        earlier (m - j.val) (by omega) j rfl
      constructor
      · rw [P.dependent_agreement i u pastP free, Q.dependent_agreement i u pastQ free,
          background]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        by_cases higher : i < j
        · rw [(children j higher).1]
        · simp only [F.triangular i j (le_of_not_gt higher), zero_mul]
      · rw [dependentRate P pastP i free, dependentRate Q pastQ i free, backgroundRate i]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        by_cases higher : i < j
        · rw [(children j higher).1, (children j higher).2]
        · simp only [F.triangular i j (le_of_not_gt higher), zero_mul]

#print axioms referenceLogs_rates_eq_at_sample

end Hilbert16.OneRateLayers
