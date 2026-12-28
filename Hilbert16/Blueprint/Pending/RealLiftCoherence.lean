import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Intrinsic coherence under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

/-- Reverse-map the given complex evaluations and atom, and apply the old
coherence certificate with its SAME two thresholds. Constructor cases identify
the actual representative types, primitive lifts and all independent jets.
No equality of the two global real-lift functions is asserted.
Source: 04-calculus.tex:95–109,223–241,663–694,927–939. -/
theorem packetCoherence_reselect_identifies {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (K : PacketCoherence C order plan) :
    ∀ (R R' : PacketRequest m n k b) (ι ι' : Type)
      (A : ControlledPacketTests F b (plan R).working ι)
      (A' : ControlledPacketTests F b (plan R').working ι')
      (E : ∀ i, PacketEvaluation (C.reselectRealLift L hL) (A.test i))
      (E' : ∀ i, PacketEvaluation (C.reselectRealLift L hL) (A'.test i)),
      A.Covers (plan R).comparisons → A'.Covers (plan R').comparisons →
      ∃ H H' : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        (∀ e ∈ H'.comparisons, ∃ t ∈ A'.threshold.comparisons, e.1 = t.1) ∧
        ∀ i i' z (a : PacketAtom (C.reselectRealLift L hL)),
        order ≤ (plan R).working.jetOrder → order ≤ (plan R').working.jetOrder →
        ((z.re : ℂ) ∈ (A.test i).ordinary.domain) →
        ((z.re : ℂ) ∈ (A'.test i').ordinary.domain) →
        TestsJetEquivalent order (A.test i) (A'.test i') z →
        (C.reselectRealLift L hL).primitiveLift ((a.evaluation (E i)).lift) =
          (C.reselectRealLift L hL).primitiveLift ((a.evaluation (E' i')).lift) →
        z ∈ a.domain (E i) → z ∈ a.domain (E' i') →
        H.Ready (A.test i).path z.re → H'.Ready (A'.test i').path z.re →
        ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input z))
          (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift) ((A'.test i').input z)),
          a.function.value r.representative =ᶠ[𝓝 ((A.test i).input z)]
            a.function.value r'.representative := by
  intro R R' ι ι' A A' E E' hcover hcover'
  obtain ⟨H, H', hH, hH', hid⟩ := K.identifies R R' ι ι' A A'
    (fun i => (E i).toOriginalRealLift C L hL)
    (fun i => (E' i).toOriginalRealLift C L hL) hcover hcover'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  cases a with
  | raw s α => exact hid i i' z (.raw s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | backgroundRaw l s α =>
    exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | background s j l =>
    exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | logarithm s j l =>
    exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'

/-- The same flag atom evaluation read in the original core; functions,
representatives, tags, domains and jets are copied exactly.
Source: 04-calculus.tex:95–109,141–158,337–354. -/
def PacketFlagAtomEvaluation.toOriginalRealLift {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagAtomEvaluation (C.reselectRealLift L hL) T) :
    PacketFlagAtomEvaluation C T where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value

/-- The flag atoms under real-lift reselection: reverse-map the flag atom
evaluations and apply the old flag coherence with its same two thresholds.
Source: 04-calculus.tex:95–109,223–241,663–694,927–939. -/
theorem packetCoherence_reselect_identifies_flag {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (order : ℕ) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (K : PacketCoherence C order plan) :
    PacketFlagCoherence (C.reselectRealLift L hL) order
      (fun R => (plan R).reselectRealLift C L hL) := by
  intro R R' ι ι' A A' E E' hcover hcover'
  obtain ⟨H, H', hH, hH', hid⟩ := K.identifies_flag R R' ι ι' A A'
    (fun i => (E i).toOriginalRealLift C L hL)
    (fun i => (E' i).toOriginalRealLift C L hL) hcover hcover'
  refine ⟨H, H', hH, hH', ?_⟩
  intro i i' z a ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  cases a with
  | backgroundRaw l s α =>
    exact hid i i' z (.backgroundRaw l s α) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | background s j l =>
    exact hid i i' z (.background s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | logarithm s j l =>
    exact hid i i' z (.logarithm s j l) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'
  | cutoff c => exact hid i i' z (.cutoff c) ho ho' hre hre' hjet hlift hz hz' hr hr' r r'

end Hilbert16.Blueprint
