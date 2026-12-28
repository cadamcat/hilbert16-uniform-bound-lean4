import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyDomainOpen
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueAnalytic
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueBounded
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueReal
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyValueZero
/-!
# The residual layer field as a bounded analytic field

Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint

variable {k r : ℕ}

/-- The residual layer field with coefficient `c` on its domain. -/
def lyField (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ) (σ : Bool) (c : ℝ) :
    BoundedAnalyticField (1 + r + r + 1 + lyDim k r) where
  domain := lyDomain G a b σ
  domain_open := lyDomain_open G a b σ
  value := lyValue G a b σ c
  analytic := lyValue_analytic G a b σ c
  bound := |c| * 4 * (2 * G.bound) + 1
  bound_positive := by have := G.bound_positive; positivity
  bounded := fun w hw => (lyValue_bounded G a b σ c w hw).trans (le_add_of_nonneg_right zero_le_one)
  real_values := fun x hx => lyValue_real G a b σ c x hx

theorem lyField_zero_layers (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) (c : ℝ) (t z : ℂ) (η : ComplexSpace (lyDim k r)) :
    (lyField G a b σ c).value (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace r)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z)) η) = 0 :=
  lyValue_zero_layers G a b σ c t z η

end Hilbert16.PowerAnnuli
