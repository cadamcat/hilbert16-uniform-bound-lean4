import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas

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
