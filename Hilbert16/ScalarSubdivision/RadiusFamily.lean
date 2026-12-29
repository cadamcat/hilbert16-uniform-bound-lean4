import Hilbert16.ScalarSubdivision.RadiusDefinability
/-! # A fixed finite family containing every pole and balance radius -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

abbrev RadiusIndex (q N : ℕ) :=
  Fin q ⊕ {lr : Fin (N + 1) × Fin (N + 1) // lr.1 < lr.2}

/-- Zero entries are retained as dormant functions; every positive radius
of the complete list occurs. Source: 09-subdivision.tex:174–204. -/
def radiusFamily {n q N : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) : RadiusIndex q N → Space n → ℝ
  | Sum.inl j => fun x => ‖pole j x‖
  | Sum.inr lr => fun x => balanceRadius (fun i => coefficient i x) lr.val

theorem radiusFamily_definable {n q N : ℕ} {B : Set (Space n)}
    (pole : Fin q → Space n → ℂ) (coefficient : Fin (N + 1) → Space n → ℝ)
    (hre : ∀ j, GloballySubanalyticOn B (fun x => (pole j x).re))
    (him : ∀ j, GloballySubanalyticOn B (fun x => (pole j x).im))
    (hcoeff : ∀ j, GloballySubanalyticOn B (coefficient j)) (j : RadiusIndex q N) :
    GloballySubanalyticOn B (radiusFamily pole coefficient j) := by
  rcases j with j | ⟨⟨l, r⟩, hlr⟩
  · exact globallySubanalyticOn_complex_norm (hre j) (him j)
  · exact globallySubanalyticOn_balanceRadius coefficient hcoeff l r hlr

theorem radiusFamily_nonnegative {n q N : ℕ} (pole : Fin q → Space n → ℂ)
    (coefficient : Fin (N + 1) → Space n → ℝ) (j : RadiusIndex q N) (x : Space n) :
    0 ≤ radiusFamily pole coefficient j x := by
  rcases j with j | lr
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (abs_nonneg _) _

end Hilbert16.ScalarSubdivision
