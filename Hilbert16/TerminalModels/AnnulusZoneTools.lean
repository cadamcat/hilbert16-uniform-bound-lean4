import Hilbert16.TerminalModels.AnnulusMasterFamily
/-! # Composed analytic fields and center covers

A bounded analytic field composed with an analytic map that preserves real
points is a bounded analytic field. A compact set inside an open set has a
finite cover by balls whose eightfold enlargements stay in the open set.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint

/-- A bounded analytic field composed with an analytic real-preserving map. -/
def compMapField {m n : ℕ} (M : BoundedAnalyticField n)
    (L : ComplexSpace m → ComplexSpace n) (hL : ∀ y, AnalyticAt ℂ L y)
    (Lr : Space m → Space n) (hLr : ∀ x, L (complexify x) = complexify (Lr x)) :
    BoundedAnalyticField m where
  domain := L ⁻¹' M.domain
  domain_open := M.domain_open.preimage
    (continuous_iff_continuousAt.mpr fun y => (hL y).continuousAt)
  value := fun y => M.value (L y)
  analytic := fun y hy => (M.analytic _ hy).comp (hL y)
  bound := M.bound
  bound_positive := M.bound_positive
  bounded := fun y hy => M.bounded _ hy
  real_values := fun x hx => by
    have hx' : L (complexify x) ∈ M.domain := hx
    rw [hLr] at hx'
    show (M.value (L (complexify x))).im = 0
    rw [hLr]
    exact M.real_values _ hx'

theorem compMapField_realValue {m n : ℕ} (M : BoundedAnalyticField n)
    (L : ComplexSpace m → ComplexSpace n) (hL : ∀ y, AnalyticAt ℂ L y)
    (Lr : Space m → Space n) (hLr : ∀ x, L (complexify x) = complexify (Lr x)) (x : Space m) :
    (compMapField M L hL Lr hLr).realValue x = M.realValue (Lr x) := by
  show (M.value (L (complexify x))).re = _
  rw [hLr]; rfl

end Hilbert16.TerminalModels
