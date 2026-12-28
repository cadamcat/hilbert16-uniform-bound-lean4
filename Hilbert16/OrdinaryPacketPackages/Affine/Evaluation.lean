import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Evaluations under an affine ordinary change

An evaluation of an old lifted function along an old test gives an evaluation of
its affine pullback along the carried test: the representatives are the same and
every jet is the fixed combination of old jets given by the expansion of words.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

/-- The expanded jet: the combination of old jets along the expansions of a word. -/
def expandJet (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ∑ σ : Fin word.length → ComplexDerivativeSlot (n + k),
    (wordCoeff L word (List.ofFn σ) : ℂ) * J (List.ofFn σ) z

@[simp] theorem expandJet_nil (J : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ) (z : ℂ) :
    expandJet L J [] z = J [] z := by
  simp [expandJet, wordCoeff]

theorem expandJet_congr {J J' : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ} {z : ℂ}
    (h : ∀ word, J word z = J' word z) (word : List (ComplexDerivativeSlot (n + k))) :
    expandJet L J word z = expandJet L J' word z := by
  simp only [expandJet, h]

/-- Pull an evaluation back along the affine change of inputs. -/
def pullLifted {g : LiftedFunction Tag (n + k)} {D : Set ℂ} {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation g D input) : LiftedEvaluation (affinePull b c L g) D input' where
  lift := V.lift
  jet := expandJet L V.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := V.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, fun w hw => ?_⟩
    obtain ⟨hdom, hjet⟩ := hrep w hw
    have hdom' : complexAffinePacketInput k b c L (input' w) ∈ g.domain r := by
      rw [hinput]; exact hdom
    refine ⟨hdom', fun word => ?_⟩
    change expandJet L V.jet word w =
      complexIndependentJet word (g.value r ∘ complexAffinePacketInput k b c L) (input' w)
    rw [complexIndependentJet_affine b c L (g.domain_open r) (g.smooth r) word (input' w) hdom',
      hinput]
    simp only [expandJet, hjet]

@[simp] theorem pullLifted_jet {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation g D input) : (pullLifted b c L hinput V).jet = expandJet L V.jet := rfl

@[simp] theorem pullLifted_lift {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)}
    (hinput : ∀ z, complexAffinePacketInput k b c L (input' z) = input z)
    (V : LiftedEvaluation g D input) : (pullLifted b c L hinput V).lift = V.lift := rfl

/-- Pull an old packet evaluation back to the transported core along the carried test. -/
def pullEvaluation {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) :
    PacketEvaluation (affineCore b c L C) (pullPacketTest b c L T) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α := pullLifted b c L (pullPacketTest_input b c L T) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background sign j l := pullLifted b c L (pullPacketTest_input b c L T) (E.background sign j l)
  logarithm sign j l := pullLifted b c L (pullPacketTest_input b c L T) (E.logarithm sign j l)
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := by
    intro sign j l z hz
    change expandJet L (E.background sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    change expandJet L (E.logarithm sign j l).jet [] z = _
    rw [expandJet_nil]
    exact E.logarithm_identity sign j l z hz
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    pullLifted b c L (pullPacketTest_input b c L T) (E.backgroundRaw l sign α)
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := by
    intro l sign j word z hz
    change expandJet L _ word z = expandJet L _ word z
    exact expandJet_congr L (fun w => E.background_zero_value l sign j w z hz) word
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff r := pullLifted b c L (pullPacketTest_input b c L T) (E.cutoff r)

end Hilbert16.OrdinaryPacketPackages
