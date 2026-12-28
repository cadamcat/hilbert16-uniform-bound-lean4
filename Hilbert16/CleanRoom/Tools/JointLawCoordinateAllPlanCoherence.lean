import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineStarts
import Hilbert16.CleanRoom.Tools.JointLawComparisonOnlyPlan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
/-! # The coordinate's local coherence at every finite plan -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Filter
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (P : RealPacketField Tag F n b) (j : Fin n)

/-- The actual flags of the coordinate leaf keep every atom of the
original context, including its original cutoff occurrences. -/
private def coordinateFlagAtoms {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation (coordinateCore P j) T) : PacketFlagAtomEvaluation P.core T :=
  { E with }

/-- The coordinate leaves inherit the original context's uniform
identifying order across arbitrary finite plans. The main raw value
function is independent of its representative; the remaining atoms
are compared on the exact original flags and cutoff determinations.
Source: 04-calculus.tex:95–109,185–196,223–241,662–673,927–939. -/
theorem coordinateCoherence_of_allPlans (order : ℕ)
    (coherent : ∀ plan : ∀ R, PlannedPacketRequest P.core R, PacketCoherence P.core order plan)
    (plan : ∀ R, PlannedPacketRequest (coordinateCore P j) R) :
    PacketCoherence (coordinateCore P j) order plan := by
  have flag : PacketFlagCoherence (coordinateCore P j) order plan := by
    intro R Q ι κ tests later E G _ _
    obtain ⟨H, K, left, right, compare⟩ := coreFlagGerms_of_coherence_onAllPlans order coherent tests later
      (fun i => coordinateFlagAtoms P j (E i)) (fun l => coordinateFlagAtoms P j (G l))
    refine ⟨H, K, left, right, ?_⟩
    intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
    cases atom with
    | backgroundRaw node sign label =>
      exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | background sign band node =>
      exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | logarithm sign band node =>
      exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
    | cutoff c =>
      exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB
        r ⟨t.representative, t.contains, t.same_lift⟩
  refine ⟨?_, flag⟩
  intro R Q ι κ tests later E G covers names
  obtain ⟨H, K, left, right, compare⟩ := flag R Q ι κ tests later
    (fun i => (E i).flagAtoms) (fun l => (G l).flagAtoms) covers names
  refine ⟨H, K, left, right, ?_⟩
  intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
  cases atom with
  | raw _ _ => exact EventuallyEq.rfl
  | backgroundRaw node sign label =>
    exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB r t
  | background sign band node =>
    exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
  | logarithm sign band node =>
    exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
  | cutoff c =>
    exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB r t

#print axioms coordinateCoherence_of_allPlans

end Hilbert16.OrdinaryPacketPackages
