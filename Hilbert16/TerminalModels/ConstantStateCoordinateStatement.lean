import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateAtlas
/-! # Finite state-coordinate realization for constant scalar fields -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- The finite coordinate realization needed before selecting the
zero-displacement letters. It includes every physical point of the original
piece, including preparation-cell boundaries and zero shifted states.
Source: 09-subdivision.tex:23–76,749–757; 11-counting.tex:315–338. -/
def constantStateCoordinateAtlasClaim : Prop :=
  ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A),
    (∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) →
        Nonempty (FiniteStateCoordinateAtlas P)

/-- The full finite coordinate production includes literal systems on the
independent endpoint domains. Geometric coordinate coverage remains a
separate, weaker conclusion.
Source: 09-subdivision.tex:23–76,749–757; 11-counting.tex:315–434. -/
def constantStateLiteralAtlasClaim : Prop :=
  ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A),
    (∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) →
        ∃ C : FiniteStateCoordinateAtlas P, Nonempty (StateAtlasLiteralSystems C)

/-- A supplied joint analytic state representation supplies an actual
one-chart realization. This does not require joint analyticity of the
physical clock or any other coordinate function. -/
def jointStateCoordinateAtlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (D : Set (Space (a + 2))) (hD : IsOpen D)
    (hf : AnalyticOnNhd ℝ (fun x => (P.coordinate x).2) D)
    (hregion : P.region ⊆ D) : FiniteStateCoordinateAtlas P where
  parameterCount := a
  parameter := A.parameter
  count := 1
  domain := fun _ => D
  domain_open := fun _ => hD
  state := fun _ x => (P.coordinate x).2
  state_analytic := fun _ => hf
  identity := fun _ _ _ _ _ _ => rfl
  covered := fun _ _ _ hz => ⟨0, hregion hz⟩

#print axioms jointStateCoordinateAtlas

end Hilbert16.TerminalModels
