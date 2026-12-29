import Hilbert16.ImplicitRoots.ComplexJets
/-!
# Anti-Cauchy–Riemann defects of implicit graphs

The anti-Cauchy–Riemann defect of a real linear map `u` is `u (I x) - I u x`.
Differentiated defects are the iterated derivative with its last argument
twisted by `I`. Applying this operator to the differentiated implicit equation
expresses every graph defect through ambient defects of the equation, with
otherwise bounded factors.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

/-- Multiplication by `I` as a real linear map. -/
def jmap (n : ℕ) : ComplexSpace n →L[ℝ] ComplexSpace n :=
  (Complex.I • ContinuousLinearMap.id ℂ (ComplexSpace n)).restrictScalars ℝ

@[simp] theorem jmap_apply {n : ℕ} (x : ComplexSpace n) : jmap n x = Complex.I • x := rfl

/-- The anti-Cauchy–Riemann part of a real linear map. -/
def anti {a b : ℕ} (u : ComplexSpace a →L[ℝ] ComplexSpace b) : ComplexSpace a →L[ℝ] ComplexSpace b :=
  u.comp (jmap a) - (jmap b).comp u

@[simp] theorem anti_apply {a b : ℕ} (u : ComplexSpace a →L[ℝ] ComplexSpace b)
    (x : ComplexSpace a) : anti u x = u (Complex.I • x) - Complex.I • u x := rfl

theorem complexIndependentJet_congr {n : ℕ} {f g : ComplexSpace n → ℂ} {O : Set (ComplexSpace n)}
    (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot n), EqOn (complexIndependentJet word f)
      (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[𝓝 z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact complexIndependentJet_congr hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

end Hilbert16.ImplicitRoots
