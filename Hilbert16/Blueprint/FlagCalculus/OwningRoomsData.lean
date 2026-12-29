import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.RootSeams.ComplexRootSeamEstimate
/-!
# Common finite raw rooms and adjacent implicit roots

Finite old child lists are chosen before families. The construction returns
actual inner and outer equations on a common convex room, their roots,
the original current rate and the differentiated exponentially short seam.
At the last owning coordinate the outer equation is analytic ordinary data.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Actual roots and all selected old coefficients on one finite common
room. The outer equation is the original zero child, rather than a new
unrelated regular equation. The rate is evaluated in the inner band's
actual background. Its inner-root value measures the seam precision.
Source: 04-calculus.tex:971–1031. -/
structure ActualFiniteOwningPair (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {O : PacketRequest m n k b} (U : PacketTest F n b O)
    (sign : Bool) (band : Fin m) (z : ℂ) (budget : ℝ)
    (selected : FiniteOwningTruncations P sign band budget)
    (N r broadOrder : ℕ) (M L broadConstant seamConstant precision : ℝ) where
  inner : ActualPacketComplexTrial S R B U sign band z N r broadOrder M L broadConstant
  innerRoot : ComplexTubeRoot inner.trial
  outer : FiniteOwningCoefficientField P sign band
  selected_terms : outer.terms = selected.terms
  same_source : inner.equation.sourceDomain = outer.outer.sourceDomain
  same_tube : inner.equation.tube = outer.outer.tube
  inner_point : inner.equation.sourcePoint = U.input z
  outer_point : outer.outer.sourcePoint = U.input z
  same_linearization : outer.limitingJacobian = inner.limitingJacobian
  outer_fields : ComplexRootFieldBounds outer.outer r M L
  outer_center : outer.trial.center (U.input z) = branchTaylor B.value U (N - 1) z
  outer_accuracy : ‖outer.outerRoot.value (U.input z) -
    branchTaylor B.value U (broadOrder - 1) z‖ ≤ broadConstant * |z.im| ^ broadOrder
  rate : (ComplexSpace (n + k) × ComplexSpace q) → ℂ
  /-- Retained rate with every finite independent derivative.
  Source: 04-calculus.tex:101–109,1012–1048. -/
  rate_smooth : ContDiffOn ℝ (⊤ : ℕ∞) rate inner.equation.tube
  actual_rate : ∀ y x, (y, x) ∈ inner.equation.tube →
    ∃ log : RepresentativeAt (S.context.logarithm sign band band) inner.chart.lift
        (ordinaryGraphInput y x), rate (y, x) = Complex.exp log.value
  rate_positive : ∀ y ∈ inner.equation.sourceDomain, 0 < (rate (y, innerRoot.value y)).re
  seam : ComplexRootSeamEstimate innerRoot outer.outerRoot r
    (fun y => Real.exp (-precision * (rate (y, innerRoot.value y)).re)) seamConstant
  terminal_room : band.val + 1 = m → ∀ y x, (y, x) ∈ outer.outer.tube → ∀ i,
    Fin.append (fun j : Fin n => y (Fin.castAdd k j)) x ∈
      ((P.equation i).coefficient sign 0).domain
  terminal_equation : band.val + 1 = m → ∀ y x, (y, x) ∈ outer.outer.tube → ∀ i,
    outer.outer.equation (y, x) i = ((P.equation i).coefficient sign 0).value
      (Fin.append (fun j : Fin n => y (Fin.castAdd k j)) x)
  terminal_analytic : band.val + 1 = m → AnalyticOnNhd ℂ outer.outer.equation outer.outer.tube
  terminal_first : band.val + 1 = m → outer.outer.sourceDomain ⊆ outer.outer.firstDomain
  terminal_coefficients : band.val + 1 = m → ∀ a ∈ insert 0 outer.terms,
    AnalyticOnNhd ℂ (outer.coefficient a) outer.outer.tube

end Hilbert16.Blueprint
