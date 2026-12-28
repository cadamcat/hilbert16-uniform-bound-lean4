import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The real bound and ordinary limit of a prepared result -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {S : PreparedState LaterWords Y A} {v : Space (n + k) → ℝ} (read : S.Reading v)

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

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}

/-- The formation premise is scoped to an expression on the actual
reached raw stack. Its successful read keeps the final prepared product.
Source: `04-calculus.tex:185–241,561–652,1068–1105`. -/
def PreparedFormationOn (later : LaterWordsFamily) (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : PreparedRawStack later source free Y B) (f : PacketFormula (d + 1) n m k), Stage.wellFormed Y B f →
    Nonempty ((PreparedState.initial (A := B) H.ready).Reading (f.value Y))

end Hilbert16.CleanRoom.Route
