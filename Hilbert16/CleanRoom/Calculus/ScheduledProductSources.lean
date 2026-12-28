import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessExtension
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledProductPlans
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledUniformRecut
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedRebase
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.Separation.SuccessorFamilies
/-! # The registered native paths after a product restriction

The smaller product keeps the available histories. Send the original
source family to the corresponding restricted evaluations, preserving
its comparison names, working angles and power. For a restricted
member, its flag on the strip supplies the original flag at the
same mark, so the earlier chart reads that very strip.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`,
`04-calculus.tex:34–77,223–241,623–652,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
open private ProductRoom.rebaseSelected ProductRoom.rebaseSelected_certificate
  from Hilbert16.OrdinaryPacketPackages.Pending.RestrictedRebase

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {V : ServedChart C} {ctx : PacketData C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {growth : PacketRequest m n k b → ℝ} {chart : ServedChart Out}
  {near : Set (ComplexSpace n)} {P : ScheduledScalarData chart.carrier Out growth} {a : P.Answer}

theorem ScheduledWindowCohort.HasSource.on_product (D : ProductRoom C)
    (regime : PacketRegimeWitness D.core)
    {Q : ScheduledWindowCohort P near a ctx.uniform_forward_anchors.rateConstant} (h : Q.HasSource ctx) :
    Q.HasSource (D.restrictedData ctx regime) := by
  obtain ⟨R, A, index, cofinal, certificate, fit, joins, names, back, onSource⟩ := h
  exact ⟨R, ProductRoom.rebaseSelected D ctx.plan ctx.availability A, index, cofinal,
    ProductRoom.rebaseSelected_certificate D ctx.plan ctx.availability ctx.uniform_forward_anchors A certificate,
    fit, joins, names, back, onSource⟩

namespace PreparedListAnswerData

variable {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
  (inside : ∀ e, Inside (Y e).core U X) (nonempty : X.Nonempty)
  (regime : PacketRegimeWitness (Hilbert16.CleanRoom.recut C U X context))
  {S : PreparedListAnswerData V Y G}
  {shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q}

theorem productCarrier (same : ctx.carrier = V.carrier) :
    ((productOfInside context nonempty).restrictedData ctx regime).carrier =
      (V.recut context).carrier := by
  let D := productOfInside context nonempty
  change ctx.carrier.transfer D.core D.core_real_subset (fun _ _ => rfl) (fun _ _ => rfl) = _
  rw [same]
  rfl

include regime in
set_option maxHeartbeats 3200000 in
theorem LocalSources.recut {e : Fin v} {old : (Y e).core.realDomain ⊆ C.realDomain}
    (sources : S.LocalSources shape e old) :
    (S.recut context inside nonempty).LocalSources shape e Subset.rfl := by
  obtain ⟨source, make⟩ := sources
  refine ⟨source, fun cap pos low => ?_⟩
  obtain ⟨base, frame, rate, carried, domains, records⟩ := make cap pos low
  let D := productOfInside context nonempty
  let room := productOfInside (inside e) nonempty
  refine ⟨D.restrictedData base regime, productCarrier context nonempty regime frame, rate, carried,
    D.restrictedForward_rebaseDomains base.plan base.uniform_forward_anchors regime domains, ?_⟩
  intro area sub
  let P := (S.recut context inside nonempty).cappedMember shape e Subset.rfl cap pos
  let B := S.cappedMember shape e old cap pos
  intro a within Q
  let x : B.Answer := ⟨(a.val.1.val, a.val.2), a.property⟩
  have fit : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  have earlier : Q.HasSource base :=
    Q.hasSource_of_flags (base := base) (fun seed => room.ofFlagEval seed) (fun _ => rfl) rfl rfl le_rfl
      subset_rfl fit (records area sub x within)
  exact earlier.on_product D regime

set_option maxHeartbeats 3200000 in
theorem joinlessSources_recut {old : ∀ e, (Y e).core.realDomain ⊆ C.realDomain} {e : Fin v}
    (sources : (S.memberScalar shape old e).JoinlessSources ctx) :
    ((S.recut context inside nonempty).memberScalar shape (fun _ => Subset.rfl) e).JoinlessSources
      ((productOfInside context nonempty).restrictedData ctx regime) := by
  let D := productOfInside context nonempty
  let room := productOfInside (inside e) nonempty
  let P := (S.recut context inside nonempty).memberScalar shape (fun _ => Subset.rfl) e
  let B := S.memberScalar shape old e
  intro bound
  obtain ⟨source, make⟩ := sources bound
  refine ⟨source, fun area sub a joins within jet taylor angles Q => ?_⟩
  let x : B.Answer := (⟨(a.1.val.1.val, a.1.val.2), a.1.property⟩, a.2)
  have fit : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  have earlier : Q.HasSource ctx :=
    Q.hasSource_of_flags (base := ctx) (fun seed => room.ofFlagEval seed) (fun _ => rfl) rfl rfl le_rfl
      subset_rfl fit (make area sub x joins within jet taylor angles)
  exact earlier.on_product D regime

#print axioms ScheduledWindowCohort.HasSource.on_product
#print axioms productCarrier
#print axioms LocalSources.recut
#print axioms joinlessSources_recut

end PreparedListAnswerData
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
