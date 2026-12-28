import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge

/-!
# `OpenWordAtlas`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A finite family before restriction to maximal-minor charts. Its equations
are actual terminal expressions with complete original strict domains.
Source: 11-counting.tex:221–247,249–430. -/
structure OpenWordAtlas (d : ℕ) where
  count : ℕ
  word : Fin count → WordMatchingSystem
  exceptionBound : ℕ
  exceptions : PolynomialVectorField → Set (Set Plane)
  exception_count : ∀ V, V.DegreeLE d → (exceptions V).encard ≤ exceptionBound
  complete : ∀ V, V.DegreeLE d → ∀ C, IsHyperbolicOrbit V C → C ⊆ square →
    C ∉ exceptions V → ∃ j x, Nonempty (WordRepresentation (word j) V C x)
