import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.CanonicalWorkingRefines
/-!
# A planned request selected from a canonical finite demand

The plan retains the comparisons, truncations, finite demands and ordinary
room of one selected unit-cap plan. Its actual caps are restricted by the
original request's caps.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replan a finite request by a single canonical choice before restoring
the requested cap restrictions. -/
def canonicalPlan {C : PacketCore Tag F n b}
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (R : PacketRequest m n k b) : PlannedPacketRequest C R where
  working := canonicalWorking plan R
  refines := canonicalWorking_refines plan R
  comparisons := (plan (withUniformCaps R 1 zero_lt_one)).comparisons
  comparisons_clockFree := (plan (withUniformCaps R 1 zero_lt_one)).comparisons_clockFree
  buffer_requests := (plan (withUniformCaps R 1 zero_lt_one)).buffer_requests
  safe_interval := (plan (withUniformCaps R 1 zero_lt_one)).safe_interval
  collar_window := (plan (withUniformCaps R 1 zero_lt_one)).collar_window
  truncation := (plan (withUniformCaps R 1 zero_lt_one)).truncation
  truncation_terms := (plan (withUniformCaps R 1 zero_lt_one)).truncation_terms
  child_use := (plan (withUniformCaps R 1 zero_lt_one)).child_use
  backgroundTruncation := (plan (withUniformCaps R 1 zero_lt_one)).backgroundTruncation
  backgroundTruncation_terms := (plan (withUniformCaps R 1 zero_lt_one)).backgroundTruncation_terms
  background_child_use := (plan (withUniformCaps R 1 zero_lt_one)).background_child_use

end Hilbert16.PacketCalculus.SourceDemand
