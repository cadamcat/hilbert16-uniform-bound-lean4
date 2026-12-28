import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3StraightData
/-!
# The straightened factor: definition and flatness

Given the inverse slow profile map `Ψ`, the straightened factor at an
ordinary block `o` and straightened profiles `Y` recovers the original slow
profiles `Ψ(o, Y_slow)`, the state shift `h` there, the original fast
profiles `Y_j e^{-β_j h}`, and returns the original factor divided by the
slow factor. When all fast straightened profiles vanish the original fast
profiles vanish and the quotient is one.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

section

variable {k r : ℕ} (S0 : Finset (Fin r))

/-- Ordinary block of factor arguments. -/
def wo (w : ComplexSpace (k + r + 1)) : ComplexSpace k := fun i => w (Fin.castAdd 1 (Fin.castAdd r i))

/-- Profile block of factor arguments. -/
def wy (w : ComplexSpace (k + r + 1)) : ComplexSpace r := fun j => w (Fin.castAdd 1 (Fin.natAdd k j))

/-- Slow coordinates of a profile vector. -/
def slowRestrict (Y : ComplexSpace r) : ComplexSpace S0.card :=
  fun i => Y ((S0.orderIsoOfFin rfl i).1)

theorem slowRestrict_slowEmbed (Xs : ComplexSpace S0.card) : slowRestrict S0 (slowEmbed S0 Xs) = Xs := by
  funext i
  have hi : ((S0.orderIsoOfFin rfl i).1) ∈ S0 := (S0.orderIsoOfFin rfl i).2
  simp only [slowRestrict, slowEmbed, hi, dite_true]
  have e : (⟨(S0.orderIsoOfFin rfl i).1, hi⟩ : S0) = S0.orderIsoOfFin rfl i := rfl
  rw [e, OrderIso.symm_apply_apply]

@[simp] theorem wo_append (o : ComplexSpace k) (Y : ComplexSpace r) (z : ℂ) :
    wo (Fin.append (Fin.append o Y) (fun _ : Fin 1 => z)) = o := by
  funext i; simp [wo]

@[simp] theorem wy_append (o : ComplexSpace k) (Y : ComplexSpace r) (z : ℂ) :
    wy (Fin.append (Fin.append o Y) (fun _ : Fin 1 => z)) = Y := by
  funext j; simp [wy]

variable (F : BoundedAnalyticField (k + r + 1)) (D : ℕ) (Ws : Fin S0.card → ℤ) (β : Fin r → ℝ)
  (Ψ : ComplexSpace k × ComplexSpace S0.card → ComplexSpace S0.card)

/-- Original slow profiles recovered from straightened profiles. -/
def l3Xs (o : ComplexSpace k) (Y : ComplexSpace r) : ComplexSpace S0.card := Ψ (o, slowRestrict S0 Y)

/-- The state shift at the recovered slow profiles. -/
def l3h (o : ComplexSpace k) (Y : ComplexSpace r) : ℂ :=
  stateShift F S0 D Ws (Fin.append o (l3Xs S0 Ψ o Y))

/-- All original profiles recovered from straightened profiles. -/
def l3X (o : ComplexSpace k) (Y : ComplexSpace r) : ComplexSpace r := fun j =>
  if hj : j ∈ S0 then l3Xs S0 Ψ o Y ((S0.orderIsoOfFin rfl).symm ⟨j, hj⟩)
  else Y j * Complex.exp (-(β j : ℂ) * l3h S0 F D Ws Ψ o Y)

/-- The straightened factor value. -/
def l3Value (w : ComplexSpace (k + r + 1)) : ℂ :=
  F.value (Fin.append (Fin.append (wo w) (l3X S0 F D Ws β Ψ (wo w) (wy w))) (fun _ : Fin 1 => 0)) *
    (slowFactor F S0 (Fin.append (wo w) (l3Xs S0 Ψ (wo w) (wy w))))⁻¹

/-- Fast-zero straightened profiles give recovered profiles supported on the
slow coordinates. -/
theorem l3X_fast_zero (o : ComplexSpace k) (Y : ComplexSpace r) (hY : ∀ j ∉ S0, Y j = 0) :
    l3X S0 F D Ws β Ψ o Y = slowEmbed S0 (l3Xs S0 Ψ o Y) := by
  funext j
  by_cases hj : j ∈ S0
  · simp [l3X, slowEmbed, hj]
  · simp [l3X, slowEmbed, hj, hY j hj]

theorem slowArgs_append (o : ComplexSpace k) (Xs : ComplexSpace S0.card) :
    slowArgs S0 (Fin.append o Xs) =
      Fin.append (Fin.append o (slowEmbed S0 Xs)) (fun _ : Fin 1 => (0 : ℂ)) := by
  unfold slowArgs
  congr 2
  · funext i; simp
  · congr 1; funext i; simp

/-- Flatness: with vanishing fast straightened profiles the factor is one,
wherever the slow factor is nonzero. -/
theorem l3Value_fast_zero (w : ComplexSpace (k + r + 1)) (hY : ∀ j ∉ S0, wy w j = 0)
    (hne : slowFactor F S0 (Fin.append (wo w) (l3Xs S0 Ψ (wo w) (wy w))) ≠ 0) :
    l3Value S0 F D Ws β Ψ w = 1 := by
  unfold l3Value
  rw [l3X_fast_zero S0 F D Ws β Ψ _ _ hY]
  have : F.value (Fin.append (Fin.append (wo w) (slowEmbed S0 (l3Xs S0 Ψ (wo w) (wy w))))
      (fun _ : Fin 1 => 0)) = slowFactor F S0 (Fin.append (wo w) (l3Xs S0 Ψ (wo w) (wy w))) := by
    unfold slowFactor; rw [slowArgs_append]
  rw [this, mul_inv_cancel₀ hne]

end

#print axioms l3Value_fast_zero

end Hilbert16.TerminalAnnuli
