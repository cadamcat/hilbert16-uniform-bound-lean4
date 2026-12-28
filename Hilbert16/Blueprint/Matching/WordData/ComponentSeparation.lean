import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordMinorChart
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge

/-!
# `OpenWordAtlas.ComponentSeparation`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Analytic continuation of the first physical endpoint distinguishes target
orbits throughout an entire regular fiber component, including remote points
which need not be physical passage representations.
Source: 11-counting.tex:504–538. -/
def OpenWordAtlas.ComponentSeparation {d : ℕ} (A : OpenWordAtlas d) : Prop :=
  ∀ V, V.DegreeLE d → ∀ j (M : WordMinorChart (A.word j)) C D x y,
    IsHyperbolicOrbit V C → IsHyperbolicOrbit V D →
    WordRepresentation (A.word j) V C x → WordRepresentation (A.word j) V D y →
    x ∈ M.system.fiber ((A.word j).parameter V) →
    y ∈ M.system.fiber ((A.word j).parameter V) →
    connectedComponentIn (M.system.fiber ((A.word j).parameter V)) x =
      connectedComponentIn (M.system.fiber ((A.word j).parameter V)) y → C = D
