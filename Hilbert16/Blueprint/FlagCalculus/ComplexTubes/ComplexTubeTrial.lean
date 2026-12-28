import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.Systems

/-!
# `ComplexTubeTrial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A finite working request supplies the actual composite real path and
the narrow Taylor ball. Every point of that closed ball is in the fixed
old comparison tube, including all segments used by contraction.
Source: 04-calculus.tex:831–855,900–925. -/
structure ComplexTubeTrial {p q : ℕ} (P : ComplexTubeEquation p q) (N : ℕ) where
  order_positive : 0 < N
  reference : ComplexSpace p → ℝ → Space q
  anchor : ComplexSpace p → ℝ
  reference_smooth : ∀ y ∈ P.sourceDomain, ContDiffAt ℝ N (reference y) (anchor y)
  height : ComplexSpace p → ℝ
  constant : ℝ
  constant_positive : 0 < constant
  trial_room : ∀ y ∈ P.sourceDomain, ∀ x,
    ‖x - (fun j => realTaylor (N - 1) (fun u => (reference y u j : ℂ)) (anchor y) (height y))‖ ≤
      constant * |height y| ^ N → (y, x) ∈ P.tube
