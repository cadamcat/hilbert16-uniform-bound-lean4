import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Terminal data of the residual additive passage

The terminal coefficient data of the residual passage have the same shape as
those of the damped passage: at each charge, finitely many prefactors
`q^{a/d} Q^{b/d} (log q)^e (log Q)^f` and coefficient functions of the bounded
arguments in the small clock generators. Only the closed box of bounded
arguments differs: the residual model also has the two fast amplitude tuples,
and its input lies in a disk about the reference state.
Source: `06-additive.tex:79–100,1173–1434`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.AdditiveA

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}

/-- The bounded arguments of the closed input box of a residual certificate: both clock slots
erased, every other slot within its closed bound. -/
def additiveBBoundedClosure (C : AdditiveBCertificate K S) : Set (Space a) :=
  {y | (C.layout y).1 = 0 ∧ (C.layout y).2.1 = 0 ∧ |(C.layout y).2.2.1| ≤ C.amplitude ∧
    ‖(C.layout y).2.2.2.1‖ ≤ C.amplitude ∧ ‖(C.layout y).2.2.2.2.1‖ ≤ C.amplitude ∧
    ‖(C.layout y).2.2.2.2.2.1‖ ≤ C.amplitude ∧
    |(C.layout y).2.2.2.2.2.2.1 - S.stateCenter| ≤ C.inputRadius ∧
    ‖(C.layout y).2.2.2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack}

/-- Admissible terminal data of a residual certificate: finitely many prefactors at each
charge, and coefficient functions analytic on the closed bounded box (and, for a bounded
inner clock, at every clock value beyond the threshold).
Source: `06-additive.tex:1173–1252`. -/
structure AdditiveBTerminalAdmissible (X : AdditiveATerminalData a)
    (C : AdditiveBCertificate K S) : Prop where
  large_prefactors : ∀ word sign n, {π | ∃ κ, X.large word sign n π κ ≠ 0}.Finite
  bounded_prefactors : ∀ word sign n, {π | ∃ κ, X.bounded word sign n π κ ≠ 0}.Finite
  large_analytic : ∀ word sign n π κ, ∀ y ∈ additiveBBoundedClosure C,
    AnalyticAt ℝ (X.large word sign n π κ) y
  bounded_analytic : ∀ word sign n π κ (q : ℝ), C.threshold ≤ q → ∀ y ∈ additiveBBoundedClosure C,
    AnalyticAt ℝ (fun z : ℝ × Space a => X.bounded word sign n π κ z.1 z.2) (q, y)

end Hilbert16.AdditiveB
