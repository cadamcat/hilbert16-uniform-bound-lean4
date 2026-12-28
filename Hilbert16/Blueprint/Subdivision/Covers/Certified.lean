import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements

/-!
# `UniformBoxForm.Certified`

One declaration of `Hilbert16.Blueprint.Subdivision.Covers`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Hilbert16.Graphs

/-- A uniform box form is certified when it retains the finite-degree
definable rational scalar representation and pole-free complex disk over a
globally subanalytic parameter-clock base produced by the rational scalar
subdivision. Source: 09-subdivision.tex:271–340,350–353. -/
def UniformBoxForm.Certified {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (B : UniformBoxForm P) : Prop :=
  ∃ (M q : ℕ) (numerator denominator : Space (a + 1) → Polynomial ℝ)
    (base : Set (Space (a + 1))),
    B.order ≤ M ∧
    (∀ v, (numerator v).natDegree ≤ M) ∧
    (∀ v, (denominator v).natDegree ≤ q) ∧
    (∀ x ∈ P.region,
      let v := Fin.snoc (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
      (denominator v).eval (P.coordinate x).2 ≠ 0) ∧
    (∀ x ∈ P.region,
      let v := Fin.snoc (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
      P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) =
        (numerator v).eval (P.coordinate x).2 /
          (denominator v).eval (P.coordinate x).2) ∧
    Preparation.GloballySubanalytic base ∧
    (∀ x ∈ P.region,
      Fin.snoc (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 ∈ base) ∧
    (∀ v ∈ base, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      (denominator v).eval₂ Complex.ofRealHom z ≠ 0) ∧
    (∀ k : ℕ, Preparation.GloballySubanalyticOn base (fun v => (numerator v).coeff k)) ∧
    (∀ k : ℕ, Preparation.GloballySubanalyticOn base (fun v => (denominator v).coeff k))
