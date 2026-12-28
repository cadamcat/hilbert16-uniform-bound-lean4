import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Literal packet-data copies under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Plans keep their exact working request, comparisons, guards and truncations.
Source: 04-calculus.tex:95–109,280–313. -/
def PlannedPacketRequest.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) :
    PlannedPacketRequest (C.reselectRealLift L hL) R where
  toQuantitativePacketPlan := P.toQuantitativePacketPlan
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use

/-- Complex flag evaluations keep every actual representative, jet and cutoff.
Source: 04-calculus.tex:95–109,141–158. -/
def PacketFlagEvaluation.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation C T) : PacketFlagEvaluation (C.reselectRealLift L hL) T where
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

/-- Raw evaluations keep the same complex domains and all independent jets.
Source: 04-calculus.tex:95–109,141–158,280–313. -/
def PacketEvaluation.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) : PacketEvaluation (C.reselectRealLift L hL) T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

/-- Transfer actual targets without changing points, lifts or flag sequences.
Only the on-domain lift certificate is composed with the supplied equality.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–109,280–313. -/
def PacketTargets.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} (T : PacketTargets (C.reselectRealLift L hL) R) :
    PacketTargets C R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := fun q => (T.lift_real q).trans (hL (T.point_admissible q))
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

/-- Transfer actual targets without changing points, lifts or flag sequences.
Only the on-domain lift certificate is composed with the supplied equality.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–109,280–313. -/
def PacketTargets.ofOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} (T : PacketTargets C R) :
    PacketTargets (C.reselectRealLift L hL) R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point := T.point
  point_admissible := T.point_admissible
  lift := T.lift
  lift_real := fun q => (T.lift_real q).trans (hL (T.point_admissible q)).symm
  central := T.central
  logarithm := T.logarithm
  background := T.background
  logarithm_real := T.logarithm_real
  background_real := T.background_real
  ordinary_range := T.ordinary_range
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale := T.flag_scale
  flag_background := T.flag_background

/-- The exact original regime sequence and physical flag are retained.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–109. -/
def PacketRegimeWitness.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (A : PacketRegimeWitness C) : PacketRegimeWitness (C.reselectRealLift L hL) where
  point := A.point
  admissible := A.admissible
  ordinary_converges := A.ordinary_converges
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale := A.flag_scale
  flag_background := A.flag_background

/-- The same complex evaluation read in the original core; actual functions,
representatives, tags, domains and jets are copied exactly.
Source: 04-calculus.tex:95–109,141–158,280–313. -/
def PacketFlagEvaluation.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (C.reselectRealLift L hL) T) : PacketFlagEvaluation C T where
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

/-- The same complex evaluation read in the original core; actual functions,
representatives, tags, domains and jets are copied exactly.
Source: 04-calculus.tex:95–109,141–158,280–313. -/
def PacketEvaluation.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (C.reselectRealLift L hL) T) : PacketEvaluation C T where
  domain := E.domain
  domain_open := E.domain_open
  raw := E.raw
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := E.requested_band
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := E.raw_lift
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift := E.raw_terminal_lift
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := E.requested_domains
  cutoffDomain := E.cutoffDomain
  cutoff := E.cutoff

end Hilbert16.Blueprint
