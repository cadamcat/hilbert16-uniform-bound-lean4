import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge

/-!
# `OpenWordAtlas.TargetRegular`

One declaration of `Hilbert16.Blueprint.Matching.WordData`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Local row rank follows from the actual cyclic holonomy and graph blocks.
It is only asserted at target representations before selecting minor charts. -/
def OpenWordAtlas.TargetRegular {d : ℕ} (A : OpenWordAtlas d) : Prop :=
  ∀ V, V.DegreeLE d → ∀ j C x, IsHyperbolicOrbit V C →
    WordRepresentation (A.word j) V C x →
    Function.Surjective (fderiv ℝ
      (fun y => (A.word j).system.equation (Fin.append ((A.word j).parameter V) y)) x)
