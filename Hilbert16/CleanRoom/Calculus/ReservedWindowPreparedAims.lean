import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.AimedProfiles
import Hilbert16.CleanRoom.Calculus.GaussianStrips
import Hilbert16.CleanRoom.Calculus.ReservedWindowAnchorStates
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartHistories
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.ValueOffsetProfiles
/-! # Exact selected histories of the prepared aimed tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OrdinaryPacketPackages Hilbert16.PacketCalculus
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The selected cuts and their reference requests. Recording a family
at these requests does not require the later selector. -/
structure WindowReading (C : PacketCore Tag F n b) where
  Answer : Type
  working : Answer → PacketRequest m n k b
  cuts : ∀ a, WorkingCuts C (working a)
  ordinary : ∀ a (t : Space n), (fun j => (t j : ℂ)) ∈ (working a).ordinary.larger → t ∈ C.ordinaryDomain
  reserve : Answer → ℝ
  reserve_nonnegative : ∀ a, 0 ≤ reserve a

abbrev WindowReading.admission (P : WindowReading C) (a : P.Answer) :=
  replyReferenceRequest (P.working a) (P.reserve a) (P.reserve_nonnegative a)

abbrev WindowReading.reading (P : WindowReading C) (a : P.Answer) {ι : Type}
    (B : ControlledPacketTests F b (P.admission a) ι) :=
  B.weaken (refines_replyReference (P.working a) (P.reserve_nonnegative a)) rfl

def PreparedScalarAnswers.windowReading (P : PreparedScalarAnswers V.carrier C growth) : WindowReading C :=
  ⟨P.Answer, P.working, P.cuts, P.ordinary, P.reserve, P.reserve_nonnegative⟩

def WindowReading.Aims (P : WindowReading C) (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) {plan : ∀ R, PlannedPacketRequest C R}
    (H : PacketAvailability C plan) : Prop :=
  ∀ (a : P.Answer) {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (X : AimedTests V near (P.admission a) x p lead),
    ∃ S : SelectedHistoryFamily H 2 (P.working a),
      S.family = P.reading a X.family ∧ S.Exact ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ R, R.Refines (P.working a) → S.GrowthAt R growth) ∧
      (∀ q, (S.evaluation q).lift = (X.seed q).lift) ∧
      ∃ far : RateThreshold m,
        (∀ e ∈ far.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q (z : ℂ), (S.family.test q).InWindow far z.re →
          (S.family.test q).CoverAt (S.evaluation q).domain (S.evaluation q).backgroundRawDomain z

set_option maxHeartbeats 4500000 in
/-- The selected prepared aim has exact recorded histories on the literal
reply. Its times, ordinary test and free paths are those of the admission,
which supplies the uniform forward inequalities.
Source: `02-flags.tex:288–407,429–487`; `03-separation.tex:91–112,1131–1166,1288–1299`;
`04-calculus.tex:42–77,704–794`. -/
theorem AimedTests.exists_preparedSelectedHistory
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) (a : P.Answer)
    {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (X : AimedTests V near (P.admission a) x p lead) :
    let H := P.windowHistoryStates first paid joins service regime within below
    ∃ S : SelectedHistoryFamily H.availability 2 (P.working a),
      S.family = P.reading a X.family ∧ S.Exact ∧
      WindowTrackedFamily V near growth S.family S.evaluation ∧
      (∀ R, R.Refines (P.working a) → S.GrowthAt R growth) ∧
      (∀ q, (S.evaluation q).lift = (X.seed q).lift) ∧
      (∀ q, (S.history q : PreparedTrackedState near P).answer = a) ∧
      ∃ far : RateThreshold m,
        (∀ e ∈ far.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
        ∀ q (z : ℂ), (S.family.test q).InWindow far z.re →
          (S.family.test q).CoverAt (S.evaluation q).domain (S.evaluation q).backgroundRawDomain z := by
  let H := P.windowHistoryStates first paid joins service regime within below
  let A := P.reading a X.family
  let fit := refines_replyReference (P.working a) (P.reserve_nonnegative a)
  obtain ⟨E, bounds, held, lifts, far, names, cover⟩ := AimedTests.exists_evaluation_of_reserved P a X
  have forward : A.UniformClockFreeThresholds := by
    intro G clock names back before
    have shorter : (P.working a).backstep ≤ (P.admission a).backstep :=
      le_add_of_nonneg_right (P.reserve_nonnegative a)
    exact X.forward.clockFree G clock names back (before.trans (add_le_add shorter le_rfl))
  have rate (q : ℕ) (j : Fin m) (u : ℝ) (past : (A.test q).geometry.commonStart < u) :
      (A.test q).path.referenceLog j u ≤ 2 * (A.test q).path.rate j u :=
    X.speed q j u (((X.family.test q).commonStart_le_weakenCut fit).trans_lt past)
  obtain ⟨controls⟩ := familyControls_of_angular held.window.angular
  let S : SelectedHistoryFamily H.availability 2 (P.working a) :=
    { family := A
      evaluation := E
      bounds := bounds
      history q := (PreparedTrackedState.ofMember a bounds held.members q : PreparedTrackedState near P)
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := forward
      clock_split := fun e he => Or.inl (X.clock_free e he)
      controls := controls
      anchors_far := X.recede.congr fun q => (X.working q).symm
      rate := rate }
  refine ⟨S, rfl, fun q => ⟨bounds.reindex (fun (_ : Unit) => q), rfl⟩, held.window, ?_, lifts, fun _ => rfl, far, names, cover⟩
  intro R refines L ext
  exact ⟨held.labels L (ext.refines.trans refines),
    fun q => (held.reindex fun _ : Unit => q).labels L (ext.refines.trans refines)⟩

theorem PreparedScalarAnswers.windowReading_aims
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) :
    P.windowReading.Aims V near growth (P.windowHistoryStates first paid joins service regime within below).availability := by
  intro a x p lead X
  obtain ⟨S, family, exactS, held, grows, lifts, _, coverage⟩ :=
    AimedTests.exists_preparedSelectedHistory P first paid joins service regime within below a X
  exact ⟨S, family, exactS, held, grows, lifts, coverage⟩

set_option maxHeartbeats 4500000 in
/-- The selected slow profile is read on the literal test, with room
comparisons restricted to its later start and the same centre.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:42–77,704–790`. -/
theorem AimedTests.slowProfile_onWindowReading
    (P : WindowReading C) (a : P.Answer)
    {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}
    (X : AimedTests V near (P.admission a) x p lead) (nonneg : ∀ q, 0 ≤ lead q) :
    TestsSlowValueOffsetProfile (P.reading a X.family) x X.time := by
  let R := P.working a
  let A := P.reading a X.family
  let fit := refines_replyReference R (P.reserve_nonnegative a)
  have cut : R.backstep ≤ (P.admission a).backstep :=
    le_add_of_nonneg_right (P.reserve_nonnegative a)
  have subset (q : ℕ) (sign : Bool) (j : Fin m) :
      ((A.test q).geometry.room sign j).domain ⊆ ((X.family.test q).geometry.room sign j).domain := by
    intro z here
    exact (X.family.test q).weaken_domain_subset fit here
  have inside (q : ℕ) (sign : Bool) (j : Fin m) :
      ((A.test q).geometry.room sign j).domain ⊆ (X.profile R.jetOrder q).domain :=
    (subset q sign j).trans (X.inside _ q sign j)
  refine ⟨X.profile R.jetOrder, inside,
    fun q => (X.profile_start _ q).trans (sub_le_sub_left cut _), X.profile_time _,
    fun q sign j z here => X.gaussian.bounded _ q (X.thin (subset q sign j here)), ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun back _ => ?_⟩
  · intro q z i
    change (X.family.test q).ordinary.value z i = _
    rw [X.value]
    exact X.gaussian.values _ q z i
  · intro M
    obtain ⟨H⟩ := X.gaussian.controls R.jetOrder M
    exact ⟨taylorData_of_scalars H _ _ _ inside⟩
  · exact (X.gaussian.controls _).toForward _
  · refine ⟨⟨fun q z _ thin => ?_, fun q sign j z here => ?_⟩, _,
      fun q sign j z here _ => X.profile_bound _ q (X.thin (subset q sign j here))⟩
    · rw [X.gaussian.width] at thin
      rw [X.gaussian.domain]
      exact thin
    · rw [X.gaussian.width]
      exact X.thin (subset q sign j here)
  · exact fun M => X.gaussian.taylor _ _ (fun q sign j z here => X.thin (subset q sign j here)) M
  · refine ⟨1, fun q => (2 * Real.exp (X.scale ^ 2) * (1 + X.scale)) * gaussRate X.scale (X.time q), one_pos,
      X.rate_vanishes nonneg _, fun q z _ thin => ⟨?_, X.gaussian.slope _ q thin⟩⟩
    rw [X.gaussian.domain]
    exact thin

set_option maxHeartbeats 5000000 in
/-- The aimed histories of a prepared working plan meet its prescribed
targets, with the original profile and the growth of that request.
Source: `03-separation.tex:91–112,1131–1166,1288–1299`; `04-calculus.tex:42–77,704–794`. -/
theorem WindowReading.windowHistories_aimed
    (P : WindowReading C)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (H : PacketAvailability C (fun R => (P.cuts (first R)).plan (paid R)))
    (record : P.Aims V near growth H)
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) :
    CertifiedAimedGrowthClause H 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) := by
  intro d M R T inside
  let a := first R
  let earlierTargets : PacketTargets C (P.admission a) := { T with }
  obtain ⟨σ, lead, strict, nonneg, recede, ⟨X⟩⟩ :=
    exists_testsBeforeTargets (R := P.admission a) service regime (within R) (below a) earlierTargets
  obtain ⟨S, family, _, tracked, grows, lifts, _, _, _⟩ :=
    record a X
  have times : (fun q => (S.family.test q).workingAnchor + lead q) = X.time := funext fun q => by
    rw [family]
    change (X.family.test q).workingAnchor + lead q = _
    rw [X.working q]
    rfl
  refine ⟨σ, lead, S, strict, nonneg, recede, fun q => ?_, fun q => ?_, fun q => ?_, ?_, fun q z => ?_,
    ⟨a, rfl, tracked⟩, grows R (paid R).refines, ?_⟩
  · rw [family]
    exact (X.working q).symm
  · have h := X.input (fun q l => T.flag.positive _ _) q
    rw [earlierTargets.point_eq] at h
    rw [congrFun times q, family]
    exact h
  · exact (congrFun (congrFun (lifts q) true) C.firstBand).trans (X.target_lift q true _ C.firstBand_zero)
  · intro back _
    obtain ⟨slope, small, bound⟩ := X.slowStrips nonneg
    exact ⟨1, slope, one_pos, small, fun q z _ thin => by rw [family]; exact bound q z thin⟩
  · rw [family]
    change OrdinaryConstraint b M ((X.family.test q).ordinary.value z)
    rw [X.value]
    exact X.plane d M q (inside _) z
  · rw [times]
    exact slowValueOffsetProfile_of_tests (fun q => congrArg (fun A => A.test q) family)
      (AimedTests.slowProfile_onWindowReading P a X nonneg)

#print axioms WindowReading.windowHistories_aimed

theorem PreparedScalarAnswers.windowHistories_aimed
    (P : PreparedScalarAnswers V.carrier C growth)
    (first : PacketRequest m n k b → P.Answer) (paid : ∀ R, PaysFiniteRequest R (P.working (first R)))
    (joins : ∀ R, (P.working (first R)).retainedJoins = R.retainedJoins)
    (service : RoomService V near) (regime : PacketRegimeWitness C₀)
    (within : ∀ R, (P.working (first R)).ordinary.larger ⊆ near)
    (below : ∀ a, service.Below (P.admission a)) :
    let H := P.windowHistoryStates first paid joins service regime within below
    CertifiedAimedGrowthClause H.availability 2 growth
      (fun R S => ∃ a : P.Answer, P.working a = R ∧ WindowTrackedFamily V near growth S.family S.evaluation) :=
  WindowReading.windowHistories_aimed P.windowReading first paid _
    (P.windowReading_aims first paid joins service regime within below)
    joins service regime within below

#print axioms AimedTests.exists_preparedSelectedHistory
#print axioms AimedTests.slowProfile_onWindowReading
#print axioms PreparedScalarAnswers.windowHistories_aimed

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
