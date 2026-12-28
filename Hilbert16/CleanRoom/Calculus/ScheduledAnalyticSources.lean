import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticLater
import Hilbert16.CleanRoom.Calculus.ScheduledFreeSources
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledSettledSelection
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # Native sources for an analytic occurrence

For the new output use its frame operand. For a copied entry use
its own occurrence. In both cases the angle at each retained join
is unchanged, and the extra admission for the cleanup includes
the entire earlier admission.
Source: `03-separation.tex:91–112,142–147,191–205,1335–1354`,
`04-calculus.tex:34–77,223–241,407–432,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (free : rm.free = C.freeDomain) (S : PreparedListAnswerData V Y G)
  (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (place : Fin w → Option (Fin v))
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)
  (old : ∀ i, (Y i).core.realDomain ⊆ C.realDomain)
  (inside : ∀ i, (extendedList Y (analyticAtom H rm free) (place i)).core.realDomain ⊆ C.realDomain)

local notation "settled" => S.settle shape
local notation "dataAt" => scheduledAnalyticData c₀ input H rm free (settled) place
  isContext isInput ordinary marks backgrounds positive
local notation "shapes" => analyticGrowth_shape c₀ input H place G shape

set_option maxHeartbeats 3200000 in
theorem scheduledAnalyticLocalSources (sources : ∀ i, S.LocalSources shape i (old i)) (e : Fin w) :
    (dataAt).LocalSources shapes e (inside e) := by
  let x := appendOperand c₀ input (place e) none
  let Z := extendedList Y (analyticAtom H rm free) (place e)
  have same : SameFrame Z.core (Y x).core :=
    ⟨(Y x).background_frame.trans Z.background_frame.symm, (Y x).logarithm_frame.trans Z.logarithm_frame.symm,
      (Y x).realLift_frame.trans Z.realLift_frame.symm, (Y x).freeDomain_frame.trans Z.freeDomain_frame.symm⟩
  obtain ⟨bounds, make⟩ := sources x
  refine ⟨bounds, fun cap pos low => ?_⟩
  obtain ⟨ctx, frame, rate, carried, domains, register⟩ := make cap pos low
  refine ⟨ctx, frame, rate, carried, domains, fun area sub => ?_⟩
  let P := (dataAt).cappedMember shapes e (inside e) cap pos
  let B := S.cappedMember shape x (old x) cap pos
  intro a within Q
  let A : ScheduledAnalyticAnswer (settled) w := a.val.1
  have on := ScheduledAnalyticAnswer.single c₀ input H rm (settled) place A e a.property.1 none
  let b₀ : B.Answer := ⟨(A.inner.inner, a.val.2), on, a.property.2⟩
  have advance := PreparedListAnswerData.Settlement.later shape A.inner x
  have controls := (refines_iff.mp advance.1).1
  have credit : S.reserve A.inner.inner ≤ A.reserve (settled) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have fit : ScheduledWindowCohort.FitsSource P a B b₀ :=
    ⟨⟨controls.side, fun j => min_le_min (controls.angle j) le_rfl, le_rfl, le_rfl,
      add_le_add_right credit _⟩, subset_rfl, le_rfl,
      fun j hj => min_le_min (advance.2.1 j hj) le_rfl, rfl⟩
  exact Q.hasSource_of_earlier same rfl rfl le_rfl subset_rfl fit (register area sub b₀ within)

set_option maxHeartbeats 3200000 in
theorem scheduledAnalyticJoinless {ctx : PacketData C} (sources : S.FreeSources shape old ctx)
    (e : Fin w) : ((dataAt).memberScalar shapes inside e).JoinlessSources ctx := by
  let x := appendOperand c₀ input (place e) none
  let Z := extendedList Y (analyticAtom H rm free) (place e)
  have same : SameFrame Z.core (Y x).core :=
    ⟨(Y x).background_frame.trans Z.background_frame.symm, (Y x).logarithm_frame.trans Z.logarithm_frame.symm,
      (Y x).realLift_frame.trans Z.realLift_frame.symm, (Y x).freeDomain_frame.trans Z.freeDomain_frame.symm⟩
  let P := (dataAt).memberScalar shapes inside e
  let B := S.memberScalar shape old x
  intro bound
  obtain ⟨U, opened, centre, register⟩ := sources x bound
  refine ⟨⟨U, opened, centre, fun _ => 1, fun _ => one_pos⟩, ?_⟩
  intro area sub a joins within jet taylor _ Q
  let A : ScheduledAnalyticAnswer (settled) w := a.1.val.1
  have on := ScheduledAnalyticAnswer.single c₀ input H rm (settled) place A e a.1.property.1 none
  let b₀ : B.Answer := (⟨(A.inner.inner, a.1.val.2), on, a.1.property.2⟩, a.2)
  have advance := PreparedListAnswerData.Settlement.later shape A.inner x
  have controls := (refines_iff.mp advance.1).1
  have credit : S.reserve A.inner.inner ≤ A.reserve (settled) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have fit : ScheduledWindowCohort.FitsSource P a B b₀ :=
    ⟨⟨controls.side, controls.angle, le_rfl, le_rfl, add_le_add_right (add_le_add_left credit a.2.1) _⟩,
      subset_rfl, le_rfl, advance.2.1, rfl⟩
  exact Q.hasSource_of_earlier same rfl rfl le_rfl subset_rfl fit
    (register area sub b₀ joins within jet taylor)

#print axioms scheduledAnalyticLocalSources
#print axioms scheduledAnalyticJoinless

end Hilbert16.CleanRoom.PositiveAnalytic
