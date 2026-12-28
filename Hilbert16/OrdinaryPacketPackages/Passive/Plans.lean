import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
/-!
# Plans of a passively extended core

A new request is planned through the old plan of its push: the working request
is the old working request extended by the new words and cut to the new room;
comparisons, child uses and truncations are the old ones (the extended trees
have the old children).
Source: 03-separation.tex:91–105; 04-calculus.tex:34–77,101–158,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- A truncation of a tree is a truncation of its passive extension. -/
def passiveTruncation {b : Space n} (r : Space q) {T : PacketTree m n b} {sign : Bool}
    {j : Fin m} {α : Space j.val} {M : ℝ} (Pt : PrefixTruncation T sign j α M) :
    PrefixTruncation (passiveTree r T) sign j α M :=
  ⟨Pt.cutoff, Pt.deeper, Pt.terms, Pt.exact_terms⟩

/-- The old working request of the push of a new request. -/
abbrev passiveOldPlan {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) :
    PlannedPacketRequest P.core (passivePushRequest r R) :=
  P.data.plan (passivePushRequest r R)

/-- Plan a new request through the old plan of its push. -/
def passivePlan {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) :
    PlannedPacketRequest (passiveCore P q r) R where
  working := passiveWorkingRequest r R (passiveOldPlan P r R).working
  refines := (passiveRequestFacts r).1 R _ (passiveOldPlan P r R).refines
  comparisons := (passiveOldPlan P r R).comparisons
  comparisons_clockFree := (passiveOldPlan P r R).comparisons_clockFree
  buffer_requests := (passiveOldPlan P r R).buffer_requests
  safe_interval := (passiveOldPlan P r R).safe_interval
  collar_window := (passiveOldPlan P r R).collar_window
  truncation t ht := passiveTruncation r ((passiveOldPlan P r R).truncation t ht)
  truncation_terms := (passiveOldPlan P r R).truncation_terms
  child_use := (passiveOldPlan P r R).child_use
  backgroundTruncation l sign j t ht matchAt :=
    passiveTruncation r ((passiveOldPlan P r R).backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms := (passiveOldPlan P r R).backgroundTruncation_terms
  background_child_use := (passiveOldPlan P r R).background_child_use

end Hilbert16.OrdinaryPacketPackages
