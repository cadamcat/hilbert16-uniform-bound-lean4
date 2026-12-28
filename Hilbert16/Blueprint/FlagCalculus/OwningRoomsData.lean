import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.PacketComplexTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RootSeams.ComplexRootSeamEstimate
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagCalculus.TubeCoherence
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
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

/-- Joint preparation fixes the finite raw child lists and their actual
old requests before any family. The numerical source construction is the
one already used for complex trials and coherence. Actual real reference
backgrounds are required, rather than arbitrary backgrounds on the same
free logarithms. At least one such controlled source family is supplied
for every prepared request.
Source: 04-calculus.tex:795–855,971–1048. -/
structure FiniteOwningRoomConstruction (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    (K : SheetComparisonTubeConstruction P B.value)
    (T : PacketComplexTrialConstruction S R B K) where
  prepare : PacketRequest m n k b → ℝ → PacketRequest m n k b
  refines : ∀ (O : PacketRequest m n k b) (budget : ℝ) (N : ℕ),
    O.Refines (K.plan (T.prepare (prepare O budget) N)).working
  selected : ∀ (_O : PacketRequest m n k b) (budget : ℝ) (sign : Bool) (band : Fin m),
    FiniteOwningTruncations P sign band budget
  oldRequest : PacketRequest m n k b → ℝ → PacketRequest m (n + q) k (Fin.append b root)
  child_labels : ∀ O budget sign band i a, a ∈ insert 0 (selected O budget sign band).terms →
    (sign, PacketLabel.child band 0 a) ∈ ((P.data i).plan (oldRequest O budget)).working.labels
  child_uses : ∀ O budget sign band i a, a ∈ insert 0 (selected O budget sign band).terms →
    owningChildUse sign band a ∈
        ((P.data i).plan (oldRequest O budget)).working.domainUses
  source_family : ∀ (O : PacketRequest m n k b) (budget : ℝ) (N : ℕ), K.order < N →
    ∃ A : ControlledPacketTests F b (K.plan (T.prepare (prepare O budget) N)).working Unit,
      A.Covers (K.plan (T.prepare (prepare O budget) N)).comparisons ∧
      Nonempty (RealImplicitReferenceFamily S R.problem B A)
  construct : ∀ (O : PacketRequest m n k b) (budget : ℝ) (N : ℕ), K.order < N →
    ∀ (ι : Type) (A : ControlledPacketTests F b
      (K.plan (T.prepare (prepare O budget) N)).working ι),
    A.Covers (K.plan (T.prepare (prepare O budget) N)).comparisons →
    ∀ reference : RealImplicitReferenceFamily S R.problem B A,
    ∀ broadConstant : ℝ, 0 < broadConstant →
      ∃ (H : RateThreshold m) (M L C precision : ℝ) (start : ι → ℝ),
        1 ≤ M ∧ 1 ≤ L ∧ 0 < C ∧ 0 < precision ∧
        (∀ i, max (reference.start i) (A.test i).workingAnchor ≤ start i) ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ i sign band z, z ∈ ((A.test i).geometry.room sign band).fringe →
          start i < z.re → 0 < signedHeight sign z →
          A.threshold.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
          Nonempty (ActualFiniteOwningPair S R B (A.test i) sign band z budget
            (selected O budget sign band) N O.jetOrder K.tubeOrder M L broadConstant C precision)

end Hilbert16.Blueprint
