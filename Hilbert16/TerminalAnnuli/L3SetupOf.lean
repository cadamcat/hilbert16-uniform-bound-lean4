import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3StraightData
/-!
# Straightening cells from their data

A straightening cell is determined by a real-symmetric factor normalized at
a real center, its weights and exponents; the inverse slow profile map is
supplied by the uniform analytic inverse of the diagonal exponential change.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

variable {k r : ℕ} {S0 : Finset (Fin r)}

theorem slowBeta_le_of (D : ℕ) (Ws : Fin S0.card → ℤ) (β : Fin r → ℝ)
    (β_slow : ∀ i, β ((S0.orderIsoOfFin rfl i).1) = slowBeta S0 D Ws i)
    (βmax : ℝ) (β_le : ∀ j, |β j| ≤ βmax) :
    ∀ i, |slowBeta S0 D Ws i| ≤ βmax := fun i => by
  rw [← β_slow i]; exact β_le _

/-- The straightening cell of the given data. -/
def l3SetupOf (F : BoundedAnalyticField (k + r + 1)) (c : ComplexSpace (k + r + 1))
    (ρ : ℝ) (ρ_pos : 0 < ρ) (room : ball c (2 * ρ) ⊆ F.domain)
    (sym : ∀ z ∈ F.domain, conjV z ∈ F.domain → F.value (conjV z) = conj (F.value z))
    (o0 : ComplexSpace k) (o0_real : conjV o0 = o0)
    (center : dist (slowArgs S0 (Fin.append o0 (0 : ComplexSpace S0.card))) c ≤ ρ)
    (norm : slowFactor F S0 (Fin.append o0 (0 : ComplexSpace S0.card)) = 1)
    (D : ℕ) (D_pos : 0 < D) (Ws : Fin S0.card → ℤ) (β : Fin r → ℝ)
    (β_slow : ∀ i, β ((S0.orderIsoOfFin rfl i).1) = slowBeta S0 D Ws i)
    (βmax : ℝ) (βmax_nonneg : 0 ≤ βmax) (β_le : ∀ j, |β j| ≤ βmax) : L3Setup k r S0 :=
  have h := shiftProd_inverse F S0 c ρ ρ_pos room sym o0 o0_real center norm D Ws βmax
    βmax_nonneg (slowBeta_le_of D Ws β β_slow βmax β_le)
  { F := F, c := c, ρ := ρ, ρ_pos := ρ_pos, room := room, sym := sym, o0 := o0,
    o0_real := o0_real, center := center, norm := norm, D := D, D_pos := D_pos, Ws := Ws,
    β := β, β_slow := β_slow, βmax := βmax, βmax_nonneg := βmax_nonneg, β_le := β_le,
    Ψ := Classical.choose h
    Ψ_analytic := (Classical.choose_spec h).1
    Ψ_inv := (Classical.choose_spec h).2.1
    Ψ_unique := (Classical.choose_spec h).2.2 }

#print axioms l3SetupOf

end Hilbert16.TerminalAnnuli
