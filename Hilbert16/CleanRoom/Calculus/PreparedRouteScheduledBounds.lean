import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The real bound and ordinary limit of a prepared result -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState.Reading

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {v : Space (n + k) → ℝ} (read : Reading Y A v)

/-- The selected result uses the original context restricted by the
actual finite calculation. Source: `04-calculus.tex:223–241,623–652`. -/
theorem restriction : PacketRestriction (Y 0).core (read.next.fields read.slot).core :=
  packetRestriction_comp read.next.context (read.next.ready.2.2.1 read.slot)

theorem value_on_result : EqOn (read.next.fields read.slot).value v (read.next.fields read.slot).core.realDomain :=
  fun _ hx => read.value ((read.next.ready.2.2.2 read.slot).subset hx)

/-- Real boundedness of the formula on the original ordinary
neighborhood makes its actual computed field positive on its cut.
Source: `04-calculus.tex:197–205,561–586,607–615`. -/
theorem positive_of_bound (bound : BoundedNear A.point b v) :
    (read.next.fields read.slot).Positive :=
  positive_on_cut read.restriction read.value_on_result
    (realLeadingSeparation (read.next.ready.1.complex read.slot).choose) bound

/-- The selected positive field has its ordinary limiting germ and
the real convergence estimates of its own prepared datum.
Source: `04-calculus.tex:197–205,561–586`. -/
theorem ordinary_limit (positive : (read.next.fields read.slot).Positive) :
    Nonempty (OrdinaryPacketLimit (read.next.fields read.slot)) :=
  limit_of_positive _ (read.next.ready.1.complex read.slot) positive

#print axioms positive_of_bound
#print axioms ordinary_limit

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState.Reading
