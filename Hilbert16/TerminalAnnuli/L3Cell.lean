import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3SetupOf
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Straightening cells of a scalar factor

At a real ordinary center where the factor is normalized and which lies
within one and a half radii of the factor center, the real-symmetric version
of the factor field has a conjugation-invariant room of half a radius around
the real center point, and the cell data follow.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

variable {a r : ℕ}

/-- The real center point of the factor arguments. -/
def cellCenter {k : ℕ} (q : Space k) : ComplexSpace (k + r + 1) :=
  complexify (Fin.append (Fin.append q (0 : Space r)) (fun _ : Fin 1 => (0 : ℝ)))

theorem cellCenter_real {k : ℕ} (q : Space k) : conjV (cellCenter (r := r) q) = cellCenter q :=
  conjV_complexify _

/-- The room of the symmetric factor around the real center. -/
theorem cell_room (f : ScalarFactor a r) (q : Space f.ordinaryCount)
    (hq : dist (cellCenter (r := r) q) f.center ≤ 3 * f.radius / 2) :
    ball (cellCenter (r := r) q) (2 * (f.radius / 4)) ⊆ (symmField f.field).domain := by
  have hR := f.radius_positive
  have hin : ∀ z ∈ ball (cellCenter (r := r) q) (2 * (f.radius / 4)), z ∈ f.field.domain := by
    intro z hz
    apply f.larger_room
    rw [mem_ball] at hz ⊢
    calc dist z f.center ≤ dist z (cellCenter q) + dist (cellCenter q) f.center :=
          dist_triangle _ _ _
      _ < 2 * (f.radius / 4) + 3 * f.radius / 2 := by linarith
      _ = 2 * f.radius := by ring
  intro z hz
  refine ⟨hin z hz, ?_⟩
  show conjV z ∈ f.field.domain
  apply hin
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rw [L3Setup.conjV_sub_real z _ (cellCenter_real q), norm_conjV]
  exact hz

theorem cell_norm (f : ScalarFactor a r) (q : Space f.ordinaryCount)
    (hq : dist (cellCenter (r := r) q) f.center ≤ 3 * f.radius / 2)
    (hnorm : f.field.realValue (Fin.append (Fin.append q (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1) (S0 : Finset (Fin r)) :
    slowFactor (symmField f.field) S0
      (Fin.append (complexify q) (0 : ComplexSpace S0.card)) = 1 := by
  have hR := f.radius_positive
  have hdom : cellCenter (r := r) q ∈ f.field.domain :=
    (cell_room f q hq (mem_ball_self (by linarith))).1
  have hargs : slowArgs S0 (Fin.append (complexify q) (0 : ComplexSpace S0.card)) =
      cellCenter (r := r) q := by
    rw [slowArgs_append, slowEmbed_zero]
    unfold cellCenter
    rw [complexify_append, complexify_append]
    congr 2
  unfold slowFactor
  rw [hargs]
  unfold cellCenter at hdom ⊢
  rw [symmField_real _ _ hdom]
  have him := f.field.real_values _ hdom
  apply Complex.ext
  · exact hnorm
  · exact him

theorem cell_center_dist (f : ScalarFactor a r) (q : Space f.ordinaryCount) (S0 : Finset (Fin r)) :
    dist (slowArgs S0 (Fin.append (complexify q) (0 : ComplexSpace S0.card)))
      (cellCenter (r := r) q) ≤ f.radius / 4 := by
  have hargs : slowArgs S0 (Fin.append (complexify q) (0 : ComplexSpace S0.card)) =
      cellCenter (r := r) q := by
    rw [slowArgs_append, slowEmbed_zero]
    unfold cellCenter
    rw [complexify_append, complexify_append]
    congr 2
  rw [hargs, dist_self]
  have := f.radius_positive
  positivity

/-- The straightening cell of a scalar factor at a real ordinary center. -/
def l3CellOf (f : ScalarFactor a r) (q : Space f.ordinaryCount)
    (hq : dist (cellCenter (r := r) q) f.center ≤ 3 * f.radius / 2)
    (hnorm : f.field.realValue (Fin.append (Fin.append q (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (S0 : Finset (Fin r)) (D : ℕ) (D_pos : 0 < D) (Ws : Fin S0.card → ℤ) (β : Fin r → ℝ)
    (β_slow : ∀ i, β ((S0.orderIsoOfFin rfl i).1) = slowBeta S0 D Ws i)
    (βmax : ℝ) (βmax_nonneg : 0 ≤ βmax) (β_le : ∀ j, |β j| ≤ βmax) :
    L3Setup f.ordinaryCount r S0 :=
  l3SetupOf (symmField f.field) (cellCenter q) (f.radius / 4)
    (by have := f.radius_positive; positivity) (cell_room f q hq)
    (fun z _ _ => symmField_conj f.field z) (complexify q) (conjV_complexify q)
    (cell_center_dist f q S0) (cell_norm f q hq hnorm S0) D D_pos Ws β β_slow βmax
    βmax_nonneg β_le

theorem l3CellOf_F (f : ScalarFactor a r) (q : Space f.ordinaryCount)
    (hq : dist (cellCenter (r := r) q) f.center ≤ 3 * f.radius / 2)
    (hnorm : f.field.realValue (Fin.append (Fin.append q (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (S0 : Finset (Fin r)) (D : ℕ) (D_pos : 0 < D) (Ws : Fin S0.card → ℤ) (β : Fin r → ℝ)
    (β_slow : ∀ i, β ((S0.orderIsoOfFin rfl i).1) = slowBeta S0 D Ws i)
    (βmax : ℝ) (βmax_nonneg : 0 ≤ βmax) (β_le : ∀ j, |β j| ≤ βmax) :
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).F =
      symmField f.field ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).ρ = f.radius / 4 ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).o0 = complexify q ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).D = D ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).Ws = Ws ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).β = β ∧
    (l3CellOf f q hq hnorm S0 D D_pos Ws β β_slow βmax βmax_nonneg β_le).βmax = βmax :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms l3CellOf
#print axioms l3CellOf_F

end Hilbert16.TerminalAnnuli
