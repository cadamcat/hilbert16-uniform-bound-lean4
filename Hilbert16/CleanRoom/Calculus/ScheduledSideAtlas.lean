import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAtlasFromSelectedReplies
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The real atlas reads of each positive occurrence

The ordinary neighbourhood in this read is chosen after the words.
Only an individual return of a path to this neighbourhood will be used.
Source: `04-calculus.tex:46–77,199–241,494–605,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {members : Fin v → FrameAtom K}

theorem ScheduledSourcedChart.sideAtlas (H : ScheduledSourcedChart V near order members)
    (close : UsesPaidContinuations K) (operands : DerivativeRule.PreparedOperands K)
    (e : Fin v) (positive : (members e).core.tree.array.IsPositive) :
    AtlasFarReads V.chart (members e).core.toPacketAtlas := by
  have carried : CarriedOn (H.datum e) V.chart V.power := by
    unfold CarriedOn
    rw [H.carriers]
    exact ⟨rfl, rfl, rfl⟩
  exact atlasFarReads_of_selectedBoundedReply H.context.regime V.level_nonneg V.region
    ((members e).background_frame.trans V.background.symm)
    ((members e).logarithm_frame.trans V.logarithm.symm) H.law.service
    (H.data e).2.2.2.2 (fun _ {_} _ held => carried.carries held) (H.equationReplies close operands e positive)

#print axioms ScheduledSourcedChart.sideAtlas

end Hilbert16.CleanRoom.Route
