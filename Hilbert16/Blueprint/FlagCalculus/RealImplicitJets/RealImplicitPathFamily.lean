import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathEquation
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealTimeUnknownPoint
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealVectorIndependentJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RealImplicitPathFamily`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealImplicitJets`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {p q : ℕ}

/-- Common finite controls on the actual composed equations. Every mixed
word containing the time slot is small on the entire independent unknown
ball. In packet applications these estimates pay the free-path chain
factors before invoking implicit differentiation.
Source: 04-calculus.tex:683–687,847–855,943–967. -/
structure RealImplicitPathFamily (P : RealRegularImplicitProblem p q)
    (d : ℕ) (M : ℝ) (ι : Type) where
  start : ι → ℝ
  path : ι → ℝ → Space p
  path_smooth : ∀ i, ContDiffOn ℝ (d + 1) (path i) (Set.Ioi (start i))
  path_room : ∀ i u, start i < u → path i u ∈ P.sourceDomain
  small : VanishingModulus
  small_le_one : ∀ i u, start i < u → small.value u ≤ 1
  derivative_bound : ∀ i word, 0 < word.length → word.length ≤ d + 1 →
    ∀ u, start i < u → ∀ x ∈ Metric.closedBall P.root P.radius,
      ‖realVectorIndependentJet word (realImplicitPathEquation P (path i))
        (realTimeUnknownPoint u x)‖ ≤ M
  time_small : ∀ i word, 0 ∈ word → word.length ≤ d + 1 →
    ∀ u, start i < u → ∀ x ∈ Metric.closedBall P.root P.radius,
      ‖realVectorIndependentJet word (realImplicitPathEquation P (path i))
        (realTimeUnknownPoint u x)‖ ≤ small.value u
  residual_return : ∀ i,
    Tendsto (fun u => P.linearization.symm (P.equation (Fin.append (path i u) P.root)))
      atTop (𝓝 0)
