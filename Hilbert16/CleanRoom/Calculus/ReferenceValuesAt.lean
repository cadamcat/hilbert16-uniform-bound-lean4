import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.BackgroundSensitivity.LeadingDerivative
/-! # The real logarithms of two paths at one column

Two paths with the same free logarithms and the same value and slope of their real backgrounds at a
column have the same real logarithms and rates there.
Source: `02-flags.tex:338–364,735–747`; `04-calculus.tex:795–803`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem FreePath.log_rate_eq_at {P Q : FreePath F} (free : Q.freeLog = P.freeLog) {u : ℝ}
    (hP : P.start < u) (hQ : Q.start < u)
    (value : ∀ i, Q.referenceBackground u i = P.referenceBackground u i)
    (slope : ∀ i, deriv (fun t => Q.referenceBackground t i) u = deriv (fun t => P.referenceBackground t i) u) :
    ∀ i, Q.referenceLog i u = P.referenceLog i u ∧ Q.rate i u = P.rate i u := by
  have key : ∀ d (i : Fin m), m - i.val = d →
      Q.referenceLog i u = P.referenceLog i u ∧ Q.rate i u = P.rate i u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i depth
      by_cases node : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := node
        have germ : Q.referenceLog (F.freeNode l) =ᶠ[𝓝 u] P.referenceLog (F.freeNode l) := by
          filter_upwards [Ioi_mem_nhds hP, Ioi_mem_nhds hQ] with t tp tq
          rw [Q.free_agreement l t tq, P.free_agreement l t tp, free]
        exact ⟨germ.eq_of_nhds, Filter.EventuallyEq.deriv_eq germ⟩
      have later (l : Fin m) (hl : i < l) :
          Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u := by
        have := Fin.lt_def.mp hl
        exact ih (m - l.val) (by omega) l rfl
      have term (l : Fin m) : F.coefficient i l * Real.exp (Q.referenceLog l u) =
          F.coefficient i l * Real.exp (P.referenceLog l u) := by
        by_cases hl : i < l
        · rw [(later l hl).1]
        · simp [F.triangular i l (not_lt.mp hl)]
      have rateTerm (l : Fin m) : F.coefficient i l * (Real.exp (Q.referenceLog l u) * Q.rate l u) =
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
        by_cases hl : i < l
        · rw [(later l hl).1, (later l hl).2]
        · simp [F.triangular i l (not_lt.mp hl)]
      constructor
      · rw [Q.dependent_agreement i u hQ node, P.dependent_agreement i u hP node, value i]
        exact congrArg (· + _) (Finset.sum_congr rfl fun l _ => term l)
      · rw [Hilbert16.PackageProofs.BackgroundSensitivity.rate_eq_of_dependent Q node hQ,
          Hilbert16.PackageProofs.BackgroundSensitivity.rate_eq_of_dependent P node hP, slope i]
        exact congrArg (· + _) (Finset.sum_congr rfl fun l _ => rateTerm l)
  exact fun i => key _ i rfl

#print axioms FreePath.log_rate_eq_at

end Hilbert16.CleanRoom
