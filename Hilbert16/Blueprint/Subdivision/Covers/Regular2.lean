import Hilbert16.Blueprint.Subdivision.LiteralCharts

/-!
# `AnnulusForm.Regular`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A monomial annulus form is regular when its ordinary inputs, profile
coefficients, and parameter amplitude are globally subanalytic on `univ`.
Source: 09-subdivision.tex:50–67,233–254,597–650. -/
def AnnulusForm.Regular {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) : Prop :=
  (∀ k, Preparation.GloballySubanalyticOn Set.univ (fun p => N.factor.ordinary p k)) ∧
  (∀ j, Preparation.GloballySubanalyticOn Set.univ (fun p => N.profiles.coefficient j p)) ∧
  Preparation.GloballySubanalyticOn Set.univ N.amplitude
