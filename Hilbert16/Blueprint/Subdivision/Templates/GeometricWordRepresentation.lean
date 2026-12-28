import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs

/-!
# `GeometricWordRepresentation`

One declaration of `Hilbert16.Blueprint.Subdivision.Templates`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A word representation retains a simple periodic trajectory and each
actual subarc. Connector clocks have nonzero velocity on an open room.
Source: 09-subdivision.tex:716–744,746–795. -/
structure GeometricWordRepresentation {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (C : Set Plane)
    (word : List (GeometricLetter S.count)) where
  degree : V.DegreeLE d
  curve : ℝ → Plane
  period : ℝ
  period_positive : 0 < period
  solution : IsSolution V curve
  periodic : Function.Periodic curve period
  nonconstant : ∃ s t, curve s ≠ curve t
  image : C = Set.range curve
  simple : Set.InjOn curve (Set.Ico 0 period)
  nonempty : 0 < word.length
  time : Fin (word.length + 1) → ℝ
  time_first : time 0 = 0
  time_last : time (Fin.last word.length) = period
  time_increasing : StrictMono time
  admissible : ∀ j : Fin word.length,
    match word.get j with
    | .interior i _ => ∀ t ∈ Set.Icc (time j.castSucc) (time j.succ),
        Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ (S.piece i).region
    | .connector horizontal _ => ∃ U : Set Plane, IsOpen U ∧
        (∀ t ∈ Set.Icc (time j.castSucc) (time j.succ), curve t ∈ U) ∧
        ∀ z ∈ U, physicalClock horizontal (V.toFun z) ≠ 0
  orientation : ∀ j : Fin word.length,
    match word.get j with
    | .interior i forward => ∀ t ∈ Set.Icc (time j.castSucc) (time j.succ),
        0 < (if forward then (1 : ℝ) else -1) * (S.piece i).clockVelocity
          (Fin.append (A.parameter V) (planeCoordinates (curve t)))
    | .connector horizontal forward => ∀ t ∈ Set.Icc (time j.castSucc) (time j.succ),
        0 < (if forward then (1 : ℝ) else -1) * physicalClock horizontal (V.toFun (curve t))
