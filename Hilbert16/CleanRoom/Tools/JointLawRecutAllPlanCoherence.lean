import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Room
/-! # Local coherence on a restricted real product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {B : Set (Space n)} {X : Set (Space k)} (inside : Inside C B X)

/-- The restriction preserves all finite plan cuts, local functions,
primitive lifts and tested determinations. The original identifying
order therefore works on every finite plan of the restricted core.
Source: 04-calculus.tex:95–109,223–241,623–652. -/
theorem recutCoherence_of_allPlans (order : ℕ)
    (coherent : ∀ plan : ∀ R, PlannedPacketRequest C R, PacketCoherence C order plan)
    (plan : ∀ R, PlannedPacketRequest (recut C B X inside) R) :
    PacketCoherence (recut C B X inside) order plan := by
  let sourcePlan : ∀ R, PlannedPacketRequest C R := fun R => { plan R with }
  have source := coherent sourcePlan
  refine ⟨?_, ?_⟩
  · intro R Q ι κ tests later E G covers names
    let E₀ : ∀ i, PacketEvaluation C (tests.test i) := fun i => { E i with }
    let G₀ : ∀ l, PacketEvaluation C (later.test l) := fun l => { G l with }
    obtain ⟨H, K, left, right, compare⟩ := source.identifies R Q ι κ tests later E₀ G₀ covers names
    refine ⟨H, K, left, right, ?_⟩
    intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
    cases atom with
    | raw sign label =>
      exact compare i l z (.raw sign label) orderA orderB realA realB jets marks here there readyA readyB r t
    | backgroundRaw node sign label =>
      exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB r t
    | background sign band node =>
      exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
    | logarithm sign band node =>
      exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
    | cutoff c =>
      exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB r t
  · intro R Q ι κ tests later E G covers names
    let E₀ : ∀ i, PacketFlagAtomEvaluation C (tests.test i) := fun i => { E i with }
    let G₀ : ∀ l, PacketFlagAtomEvaluation C (later.test l) := fun l => { G l with }
    obtain ⟨H, K, left, right, compare⟩ := source.identifies_flag R Q ι κ tests later E₀ G₀ covers names
    refine ⟨H, K, left, right, ?_⟩
    intro i l z atom orderA orderB realA realB jets marks here there readyA readyB r t
    cases atom with
    | backgroundRaw node sign label =>
      exact compare i l z (.backgroundRaw node sign label) orderA orderB realA realB jets marks here there readyA readyB r t
    | background sign band node =>
      exact compare i l z (.background sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
    | logarithm sign band node =>
      exact compare i l z (.logarithm sign band node) orderA orderB realA realB jets marks here there readyA readyB r t
    | cutoff c =>
      exact compare i l z (.cutoff c) orderA orderB realA realB jets marks here there readyA readyB r t

#print axioms recutCoherence_of_allPlans

end Hilbert16.CleanRoom.JointGrowth
