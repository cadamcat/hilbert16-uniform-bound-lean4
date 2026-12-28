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
import Hilbert16.CleanRoom.Calculus.ScheduledAllActive
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The common native source at the head of the solved list

Every occurrence uses the same working controls and admission reserve.
The marked strip for an arbitrary member therefore reads the head at
the very same start, with the same jets and the same angles.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,795–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {D : PreparedListAnswerData V Y g}
  {shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q}
  (inside : ∀ e, (Y e).core.realDomain ⊆ C.realDomain)
  {head : Fin v}

private theorem toHead (e : Fin v) : SameFrame (Y e).core (Y head).core :=
  ⟨(Y head).background_frame.trans (Y e).background_frame.symm,
    (Y head).logarithm_frame.trans (Y e).logarithm_frame.symm,
    (Y head).realLift_frame.trans (Y e).realLift_frame.symm,
    (Y head).freeDomain_frame.trans (Y e).freeDomain_frame.symm⟩

theorem LocalSources.of_head (sources : D.LocalSources shape head (inside head)) (e : Fin v) :
    D.allActive.LocalSources shape e (inside e) := by
  obtain ⟨bounds, make⟩ := sources
  refine ⟨bounds, fun cap pos low => ?_⟩
  obtain ⟨ctx, frame, rate, carried, domains, register⟩ := make cap pos low
  refine ⟨ctx, frame, rate, carried, domains, fun area sub => ?_⟩
  let P := D.allActive.cappedMember shape e (inside e) cap pos
  let B := D.cappedMember shape head (inside head) cap pos
  intro a within Q
  have on := D.allActive_on (e := e) a.property.1
  let x : B.Answer := ⟨a.val, D.on_subset _ _ _ (subset_univ _) on, a.property.2⟩
  have fit : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier (B := B) (x := x) (toHead (Y := Y) (head := head) e) rfl rfl le_rfl subset_rfl fit (register area sub x within)

theorem joinless_of_head {ctx : PacketData C}
    (sources : (D.memberScalar shape inside head).JoinlessSources ctx) (e : Fin v) :
    (D.allActive.memberScalar shape inside e).JoinlessSources ctx := by
  let P := D.allActive.memberScalar shape inside e
  let B := D.memberScalar shape inside head
  intro bound
  obtain ⟨source, read⟩ := sources bound
  refine ⟨source, ?_⟩
  intro area sub a joins within jet taylor angles Q
  have on := D.allActive_on (e := e) a.1.property.1
  let x : B.Answer := (⟨a.1.val, D.on_subset _ _ _ (subset_univ _) on, a.1.property.2⟩, a.2)
  have fit : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier (B := B) (x := x) (toHead (Y := Y) (head := head) e) rfl rfl le_rfl subset_rfl fit
    (read area sub x joins within jet taylor angles)

theorem joinless_of_capped {ctx : PacketData C} (bounds : ScheduledSourceBounds m b)
    (source : ∀ area ⊆ bounds.area, D.SourcesAt shape head (inside head) ctx area bounds.ceiling bounds.positive) :
    (D.memberScalar shape inside head).JoinlessSources ctx := by
  let P := D.memberScalar shape inside head
  let B := D.cappedMember shape head (inside head) bounds.ceiling bounds.positive
  intro bound
  refine ⟨bounds, ?_⟩
  intro area sub a _ within _ _ angles Q
  let x : B.Answer := a.1
  have fit : ScheduledWindowCohort.FitsSource P a B x :=
    ⟨⟨le_rfl, fun j => le_min le_rfl (angles j), le_rfl, le_rfl,
      add_le_add le_rfl (le_add_of_nonneg_right a.2.2)⟩,
      subset_rfl, le_rfl, fun _ _ => min_le_left _ _, rfl⟩
  exact Q.hasSource_of_earlier (toHead head) rfl rfl le_rfl subset_rfl fit (source area sub x within)

#print axioms joinless_of_capped
#print axioms LocalSources.of_head
#print axioms joinless_of_head

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
