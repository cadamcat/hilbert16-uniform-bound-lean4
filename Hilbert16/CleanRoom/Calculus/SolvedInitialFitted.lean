import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CappedOldAnswerClass
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledInitialCapped
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # Initial selection at a fitted ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} (A₀ : ListAnswers (V.restrict frameCut) old g)
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C')

private def solvedInitialOldItems (kept : KeptItems m v)
    (items : Fin v → PacketRequest m n k b) (joins : Finset (Fin m)) :
    PacketRequest m (n + q) k (Fin.append b u) := by
  classical
  exact
    { labels := Finset.univ.biUnion fun x => kept.askedLabels items univ x
      retainedJoins := joins
      domainUses := (List.finRange v).flatMap fun x => kept.askedUses items univ x
      minimumSideWeight := 1
      minimumSideWeight_positive := one_pos
      maximumJoinEpsilon := fun _ => 1
      maximumJoinEpsilon_positive := fun _ => one_pos
      derivatives := ∅
      derivatives_sublist := SublistClosed.empty
      transitions := (List.finRange v).flatMap fun x => kept.askedTransitions items univ x
      normalizations := ∅
      jetOrder := 0
      taylorOrder := 0
      backstep := 1
      backstep_positive := one_pos
      angularBufferPowers := []
      safeIntervalLength := 1
      safeIntervalLength_positive := one_pos
      collarWindowConstant := 1
      collarWindowConstant_positive := one_pos
      ordinary := concentricRoom (Fin.append b u) one_pos
      ordinaryDomainRequirements := ((List.finRange v).flatMap fun x => kept.askedRadii items univ x).map
        (Metric.ball (germPoint b u)) }

/-- The old word class of the initial solve includes the joint demands
and the words reserved for the finite continuation. -/
def solvedInitialOldTemplate (kept : KeptItems m v) (items : Fin v → PacketRequest m n k b)
    (joins : Finset (Fin m)) (W : PacketRequest m n k b)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (extra : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (extraClosed : SublistClosed extra) :
    PacketRequest m (n + q) k (Fin.append b u) := by
  classical
  let words : Finset (List (ComplexDerivativeSlot ((n + q) + k))) := Finset.univ.biUnion fun x => (need x).derivatives
  have words_sublist : SublistClosed words := fun w hw w' sub => by
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, (need x).derivatives_sublist w hx w' sub⟩
  exact
    { solvedInitialOldItems kept items joins with
      derivatives := words ∪ extra
      derivatives_sublist := words_sublist.union extraClosed
      minimumSideWeight := max 1 level
      minimumSideWeight_positive := lt_max_of_lt_left one_pos
      maximumJoinEpsilon := fun j => 4 * W.maximumJoinEpsilon j
      maximumJoinEpsilon_positive := fun j => by have := W.maximumJoinEpsilon_positive j; positivity
      jetOrder := level
      taylorOrder := level
      backstep := W.backstep + 1
      backstep_positive := by have := W.backstep_positive; linarith
      angularBufferPowers := powers
      safeIntervalLength := min 1 (W.safeIntervalLength / 3)
      safeIntervalLength_positive := lt_min one_pos (by have := W.safeIntervalLength_positive; positivity)
      collarWindowConstant := W.collarWindowConstant
      collarWindowConstant_positive := W.collarWindowConstant_positive }

/-- The initial trial builder at the announced order and working model of the old class. -/
def FittedInitialWordPaymentAtModel {OldAnswer Answer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (useCentral : Bool) (kept : KeptItems m v)
    (lists : Fin v → ItemDomainLists m n b)
    (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (items : Fin v → PacketRequest m n k b) (floor : Fin m → ℝ)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)) : Prop :=
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ), IsOpen near ∧
      Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ (∀ j, floor j ≤ cap j) ∧ 0 ≤ reserve ∧
    ∀ a₀ : OldAnswer, oldOn a₀ univ → Contains (oldWorking a₀) need univ level powers →
      (oldWorking a₀).controls.jetOrder ≤ B → (oldWorking a₀).controls.taylorOrder ≤ B →
      model.SameBeforeCeiling ((oldWorking a₀).controls.withItems model) →
      (oldWorking a₀).controls.safeIntervalLength ≤ 1 →
      (∀ j, (oldWorking a₀).controls.maximumJoinEpsilon j ≤ cap j) →
      ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (oldWorking a₀).controls side jets c →
        c.backstep + reserve < (oldWorking a₀).controls.backstep →
      ∀ (_ : ∀ e ∈ (univ : Set (Fin v)), ClosedItems ((X.withOperandRoot useCentral).atom lists e).core (items e))
        (_ : ∀ e ∈ (univ : Set (Fin v)), ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
          t ∈ ((X.withOperandRoot useCentral).atom lists e).core.ordinaryDomain)
        (_ : ∀ e ∈ (univ : Set (Fin v)), OrdinaryRoomFits ((X.withOperandRoot useCentral).atom lists e).core (PacketRequest.empty c.ordinary)
          { c.withItems (items e) with ordinaryDomainRequirements := [] })
        (_ : ∀ e ∈ (univ : Set (Fin v)), RoomInRequirements (c.withItems (items e))) (_ : oldOn a₀ univ)
        (_ : (oldWorking a₀).controls.retainedJoins = c.retainedJoins)
        (_ : ∀ x I, kept.Asked items univ x I → I.In ((oldWorking a₀).items x)),
      ∃ a : Answer, oldOf a = a₀ ∧ workingOf a = ⟨c, items⟩ ∧ partOf a = univ ∧ marginOf a = reserve

/-- The initial trial builder at a fixed finite demand. -/
def FittedInitialWordPayment {OldAnswer Answer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (useCentral : Bool) (kept : KeptItems m v)
    (lists : Fin v → ItemDomainLists m n b)
    (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (items : Fin v → PacketRequest m n k b) (floor : Fin m → ℝ)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ) : Prop :=
  ∀ (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
    FittedInitialWordPaymentAtModel X oldWorking oldOn useCentral kept lists oldOf workingOf partOf marginOf
      items floor need level powers B model

/-- The trial builder for one fixed family of solved member requests.
The required old words and orders precede any old working answer. -/
def FittedInitialWordPlan {OldAnswer Answer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (useCentral : Bool) (kept : KeptItems m v)
    (lists : Fin v → ItemDomainLists m n b)
    (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (items : Fin v → PacketRequest m n k b) (floor : Fin m → ℝ) : Prop :=
  ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
    (∀ x, kept.Holds items univ x (need x)) ∧
    FittedInitialWordPayment X oldWorking oldOn useCentral kept lists oldOf workingOf partOf marginOf
      items floor need level powers

/-- The old class selector at its announced ordinary room, order, model and angle ceiling. -/
def FittedOldWordSelection [NeZero v] {OldAnswer : Type}
    (working : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (on : OldAnswer → Set (Fin v) → Prop)
    (R : PacketRequest m (n + q) k (Fin.append b u)) (ceiling : Fin m → ℝ)
    (room : Set (ComplexSpace (n + q))) (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)) : Prop :=
  IsOpen room ∧ Blueprint.complexify (Fin.append b u) ∈ room ∧
  ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
  ∀ (padding : ℝ), 0 ≤ padding →
  ∀ Q, R.SameBeforeCeiling Q →
  (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (ceiling j) (cap j)) →
  ∃ (a : OldAnswer) (W : PacketRequest m (n + q) k (Fin.append b u)), on a univ ∧
    (∀ e, (working a).member e = W) ∧ LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧
    model.SameBeforeCeiling ((working a).member 0) ∧
    (∀ j, (working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
    Q.backstep + padding < (working a).controls.backstep ∧
    (working a).controls.jetOrder ≤ bound ∧ (working a).controls.taylorOrder ≤ bound ∧
    room ⊆ (working a).controls.ordinary.larger

/-- The old word class at its announced angle ceiling. -/
def FittedOldWordClass [NeZero v] {OldAnswer : Type}
    (working : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (on : OldAnswer → Set (Fin v) → Prop)
    (R : PacketRequest m (n + q) k (Fin.append b u)) (ceiling : Fin m → ℝ) : Prop :=
  ∃ (room : Set (ComplexSpace (n + q))) (bound : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
    FittedOldWordSelection working on R ceiling room bound model

/-- One old word class serves the initial solve at the exact template
computed from the fixed joint demand.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`. -/
theorem solved_initialFitted_atClassModel [NeZero v] {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (useCentral : Bool) {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (R Rw : PacketRequest m n k b) (sameW : R.SameItems Rw) (floor : Fin m → ℝ)
    (extra : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (extraClosed : SublistClosed extra)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds (fun _ => closeDemands
      (fun i => ((X.withOperandRoot useCentral).atom lists i).core) Rw) univ x (need x))
    (ceiling₀ : Fin m → ℝ)
    (room₀ : Set (ComplexSpace (n + q))) (bound₀ : ℕ) (W₀' : PacketRequest m (n + q) k (Fin.append b u))
    (oldInitial : FittedOldWordSelection oldWorking oldOn
      (solvedInitialOldTemplate kept (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R)
        R.retainedJoins Rw need level powers extra extraClosed) ceiling₀ room₀ bound₀ W₀')
    (pay : FittedInitialWordPaymentAtModel X oldWorking oldOn useCentral kept lists oldOf workingOf partOf marginOf
      (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) Rw) floor need level powers bound₀ W₀') :
      ∃ wordCeiling : Fin m → ℝ, (∀ j, 0 < wordCeiling j ∧ floor j / 4 ≤ wordCeiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling₀ j / 4) (wordCeiling j)) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
          (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧
          (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + marginOf a < (oldWorking (oldOf a)).controls.backstep ∧
          (oldWorking (oldOf a)).controls.safeIntervalLength ≤ 1 ∧
          (oldWorking (oldOf a)).controls.retainedJoins = R'.retainedJoins ∧
          (∀ j ∈ R'.retainedJoins,
            (oldWorking (oldOf a)).controls.maximumJoinEpsilon j = 4 * R'.maximumJoinEpsilon j) ∧
          ∀ x, extra ⊆ ((oldWorking (oldOf a)).member x).derivatives := by
  classical
  let L : Fin v → PacketCore G.Lift F n b := fun e => ((X.withOperandRoot useCentral).atom lists e).core
  let items (R' : PacketRequest m n k b) : Fin v → PacketRequest m n k b := fun _ => closeDemands L R'
  have wide (r : OrdinaryRoom n b) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  have sameItems (e : Fin v) : (items R e).SameItems (items Rw e) := closeDemands_items L sameW
  let R₀w := solvedInitialOldTemplate kept (items R) R.retainedJoins Rw need level powers extra extraClosed
  obtain ⟨opened₀, inside₀, serve⟩ := oldInitial
  obtain ⟨near, jets, cap, reserve, opened, contains, cap0, above, reserve0, payB⟩ := pay
  obtain ⟨r, r0, ball₀⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b u) (8 * r) ⊆ room₀ := by
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp opened₀ _ inside₀
    exact ⟨ε / 16, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hε⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp X.room.ordinary_open b X.room.ordinary_contains
  let U : Set (ComplexSpace n) := near ∩ (G.ordinary.complexDomain ∩ G.ordinary.complexInput ⁻¹' Metric.ball (germPoint b u) r) ∩
    Metric.ball (fun j => (b j : ℂ)) ε
  have openU : IsOpen U := (opened.inter (G.ordinary.complex_analytic.continuousOn.isOpen_inter_preimage G.ordinary.complex_open
    Metric.isOpen_ball)).inter Metric.isOpen_ball
  have germU : (fun j => (b j : ℂ)) ∈ U := by
    refine ⟨⟨contains, G.ordinary.complex_contains, ?_⟩, Metric.mem_ball_self ε0⟩
    show G.ordinary.complexInput (fun j => (b j : ℂ)) ∈ Metric.ball (germPoint b u) r
    rw [G.ordinary.reality b G.ordinary.real_contains, G.ordinary.real_base]
    exact Metric.mem_ball_self r0
  obtain ⟨small, smallS, smallL, smallIn⟩ := exists_roomInRequirements R R.ordinary
  obtain ⟨Ω, smaller, larger, closeU, fits⟩ := exists_room_within ((List.finRange v).map L) (closeDemands L R) small openU germU
  let c₀ : PacketRequest m n k b :=
    { Rw with
      ordinary := Ω
      jetOrder := max Rw.jetOrder jets
      taylorOrder := max Rw.taylorOrder jets
      collarWindowConstant := W₀'.collarWindowConstant
      collarWindowConstant_positive := W₀'.collarWindowConstant_positive }
  refine ⟨fun j => cap j / 4, (fun j => ⟨div_pos (cap0 j) four_pos, div_le_div_of_nonneg_right (above j) four_pos.le⟩), Ω.larger, Ω.larger_open, wide Ω Ω.contains_germ,
    max (max Rw.jetOrder Rw.taylorOrder) jets, c₀.withItems (closeDemands L Rw), fun R' before below => ?_⟩
  have same : R.SameItems R' := sameW.trans before.sameItems
  let R₀' : PacketRequest m (n + q) k (Fin.append b u) :=
    { R₀w with
      maximumJoinEpsilon := fun j => 4 * R'.maximumJoinEpsilon j
      maximumJoinEpsilon_positive := fun j => by have := R'.maximumJoinEpsilon_positive j; positivity
      backstep := R'.backstep
      backstep_positive := R'.backstep_positive }
  have angles₀ : ∀ j ∈ R₀'.retainedJoins, R₀'.maximumJoinEpsilon j ≤ min (ceiling₀ j) (cap j) := by
    intro j hj
    have h := below j (show j ∈ R'.retainedJoins from same.retainedJoins.symm ▸ hj)
    change 4 * R'.maximumJoinEpsilon j ≤ min (ceiling₀ j) (cap j)
    have first : R'.maximumJoinEpsilon j ≤ ceiling₀ j / 4 := h.trans (min_le_left _ _)
    have second : R'.maximumJoinEpsilon j ≤ cap j / 4 := h.trans (min_le_right _ _)
    exact le_min (by linarith) (by linarith)
  obtain ⟨a₀, W₀, on₀, members, later₀, joins₀, before₀, capO, longer, orderJ₀, orderT₀, room₀'⟩ :=
    serve cap cap0 reserve reserve0 R₀' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ angles₀
  let O := (oldWorking a₀).controls
  have later₀' := later_iff.mp later₀
  have refines₀ := refines_iff.mp later₀.1
  have controls₀ : ControlsIn R₀' O := by
    have h := refines₀.1
    rw [← members 0] at h
    exact ⟨h.joins, h.side, h.angle, h.jet, h.taylor, h.backstep, h.smaller, h.larger⟩
  have demands₀ (x : Fin v) : DemandsIn R₀' ((oldWorking a₀).items x) := by
    have h := refines₀.2
    rw [← members x] at h
    exact demands_of_member h
  have buffers₀ : ∀ p ∈ powers, p ∈ O.angularBufferPowers := by
    intro p hp
    have h := later₀'.1.buffers p hp
    rw [← members 0] at h
    exact h
  have interval : O.safeIntervalLength ≤ min 1 (R'.safeIntervalLength / 3) := by
    have h := later₀'.1.safe
    rw [← members 0] at h
    rw [before.safeIntervalLength]
    exact h
  have collar₀ : R'.collarWindowConstant ≤ O.collarWindowConstant := by
    have h := later₀'.1.collar
    rw [← members 0] at h
    rw [before.collarWindowConstant]
    exact h
  have collarW : O.collarWindowConstant = W₀'.collarWindowConstant := by
    have h := before₀.collarWindowConstant
    exact h
  have ceilings₀ : ∀ j ∈ R'.retainedJoins, 4 * R'.maximumJoinEpsilon j ≤ O.maximumJoinEpsilon j := by
    intro j hj
    have h := later₀'.1.ceilings j (show j ∈ R.retainedJoins from same.retainedJoins ▸ hj)
    rw [← members 0] at h
    exact h
  have contains₀ : Contains (oldWorking a₀) need univ level powers := by
    refine ⟨fun x _ => ?_, (le_max_right _ _).trans controls₀.side, controls₀.jet, controls₀.taylor, buffers₀⟩
    have h := holds x
    have d := demands₀ x
    have asked := kept.asked_same sameItems univ x
    refine ⟨fun y hy => d.labels ?_, fun w hw => d.words (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hw⟩)), fun y hy => d.uses y ?_,
      fun t ht => d.transitions t ?_, ?_, fun A hA => ?_⟩
    · obtain ⟨I, hI, hy'⟩ := h.labels y hy
      have h' := hI.sub.1 hy'
      rw [asked.1] at h'
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h'⟩
    · obtain ⟨I, hI, hy'⟩ := h.uses y hy
      have h' := hI.sub.2.1 y hy'
      rw [asked.2.1] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · obtain ⟨I, hI, ht'⟩ := h.transitions t ht
      have h' := hI.sub.2.2 t ht'
      rw [asked.2.2] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · rw [h.normalizations]
      exact Finset.empty_subset _
    · obtain ⟨I, hI, ρ, hρ, rfl⟩ := h.requirements A hA
      have h' := hI.sub_radii ρ hρ
      rw [kept.askedRadii_same sameItems] at h'
      exact d.named _ (List.mem_map.mpr ⟨ρ, List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩, rfl⟩)
  obtain ⟨side, answer⟩ := payB a₀ on₀ contains₀ orderJ₀ orderT₀ before₀.controlsWithClassItems
    (interval.trans (min_le_left _ _)) capO
  -- the new controls
  let c : PacketRequest m n k b :=
    { R' with
      ordinary := Ω
      minimumSideWeight := max R'.minimumSideWeight side
      minimumSideWeight_positive := lt_max_of_lt_left R'.minimumSideWeight_positive
      maximumJoinEpsilon := fun j => if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)
      maximumJoinEpsilon_positive := fun j => by
        split_ifs
        · exact R'.maximumJoinEpsilon_positive j
        · exact lt_min (R'.maximumJoinEpsilon_positive j) (by have := O.maximumJoinEpsilon_positive j; positivity)
      jetOrder := max R'.jetOrder jets
      taylorOrder := max R'.taylorOrder jets
      collarWindowConstant := O.collarWindowConstant
      collarWindowConstant_positive := O.collarWindowConstant_positive }
  have follows : FollowsControls G near O side jets c :=
    { side_le := le_max_right _ _
      ceilings := fun j => by
        show 4 * (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
          else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)) ≤ O.maximumJoinEpsilon j
        split_ifs with hj
        · exact ceilings₀ j hj
        · have := min_le_right (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)
          linarith
      jets_le := le_max_right _ _
      taylor_le := le_max_right _ _
      backstep_lt := by
        show R'.backstep < O.backstep
        linarith
      close := closeU.trans fun z hz => hz.1.1
      room := ⟨r, r0, ball₀.trans room₀', fun t ht => ⟨(closeU ht).1.2.1, (closeU ht).1.2.2⟩⟩
      safe := by
        show 3 * O.safeIntervalLength ≤ R'.safeIntervalLength
        linarith [interval.trans (min_le_right _ _)]
      collar := rfl }
  have closed : ∀ e ∈ univ, ClosedItems ((X.withOperandRoot useCentral).atom lists e).core (items Rw e) := fun e _ => by
    have h := (closeDemands_closed L Rw Rw.ordinary e).children
    exact ⟨h.main, h.background⟩
  have ordinary : ∀ e ∈ univ, ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger → t ∈ ((X.withOperandRoot useCentral).atom lists e).core.ordinaryDomain :=
    fun e _ t ht => hε (real_mem_ball ε0 (closeU (subset_closure ht)).2)
  have fitsAll : ∀ e ∈ univ, OrdinaryRoomFits ((X.withOperandRoot useCentral).atom lists e).core (PacketRequest.empty c.ordinary)
      { c.withItems (items Rw e) with ordinaryDomainRequirements := [] } := fun e _ => by
    have h := fits (L e) (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
    have h' : FitsAll (L e) Ω (closeDemands L Rw) :=
      h.demands subset_rfl (sameItems e).labels.subset (fun y hy => (sameItems e).domainUses ▸ hy)
        fun t ht => (sameItems e).transitions ▸ ht
    exact h'.demands (R := c.withItems (items Rw e)) subset_rfl subset_rfl (fun _ hy => hy) fun _ ht => ht
  have roomIn : ∀ e ∈ univ, RoomInRequirements (c.withItems (items Rw e)) := fun e _ A hA hN => by
    have hA' : A ∈ Rw.ordinaryDomainRequirements := hA
    rw [sameW.ordinaryDomainRequirements] at hA'
    exact (closure_mono larger).trans (smallIn A hA' hN)
  have joinsO : O.retainedJoins = c.retainedJoins := by
    have h := joins₀
    rw [← members 0] at h
    exact h.trans same.retainedJoins.symm
  have askedO : ∀ x I, kept.Asked (items Rw) univ x I → I.In ((oldWorking a₀).items x) := fun x I hI => by
    obtain ⟨hl, hu, ht⟩ := hI.sub
    have asked := kept.asked_same sameItems univ x
    have d := demands₀ x
    refine ⟨fun y hy => d.labels ?_, fun y hy => d.uses y ?_, fun t ht' => d.transitions t ?_, fun ρ hρ => d.named _ ?_⟩
    · have h' := hl hy
      rw [asked.1] at h'
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, h'⟩
    · have h' := hu y hy
      rw [asked.2.1] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · have h' := ht t ht'
      rw [asked.2.2] at h'
      exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩
    · have h' := hI.sub_radii ρ hρ
      rw [kept.askedRadii_same sameItems] at h'
      exact List.mem_map.mpr ⟨ρ, List.mem_flatMap.mpr ⟨x, List.mem_finRange x, h'⟩, rfl⟩
  obtain ⟨a, oldAnswer, working, part, reserveEq⟩ := answer c follows longer closed ordinary fitsAll roomIn on₀ joinsO askedO
  refine ⟨a, c.withItems (closeDemands L R'), part ▸ subset_rfl,
    fun e => by rw [working]; exact withItems_eq_of_before (closeDemands_before L before) c, ?_, rfl, subset_rfl, ?_, ?_, ?_,
    congrArg (fun Q => Q.controls.backstep) working, by rw [oldAnswer, reserveEq]; exact longer,
    by rw [oldAnswer]; exact interval.trans (min_le_left _ _), ?_, ?_, ?_⟩
  · refine later_iff.mpr ⟨⟨⟨⟨subset_rfl, le_max_left _ _, fun j => ?_, le_max_left _ _, le_max_left _ _, le_rfl,
      (smaller.trans smallS).trans (same.ordinary ▸ subset_rfl), (larger.trans smallL).trans (same.ordinary ▸ subset_rfl)⟩, fun _ h => h, le_rfl,
      collar₀⟩,
      fun j hj => ?_⟩, ⟨⟨(demands_closeDemands L R').labels, (demands_closeDemands L R').words, (demands_closeDemands L R').uses,
        (demands_closeDemands L R').transitions, (demands_closeDemands L R').normalizations, (demands_closeDemands L R').named⟩,
        fun r present fresh => (fresh present).elim, fun t present _ => present⟩⟩
    · show (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4)) ≤ R'.maximumJoinEpsilon j
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · show R'.maximumJoinEpsilon j ≤ (if j ∈ R'.retainedJoins then R'.maximumJoinEpsilon j
        else min (R'.maximumJoinEpsilon j) (O.maximumJoinEpsilon j / 4))
      rw [if_pos hj]
  · show max R'.jetOrder jets ≤ max (max Rw.jetOrder Rw.taylorOrder) jets
    rw [before.jetOrder]
    exact max_le_max (le_max_left _ _) le_rfl
  · show max R'.taylorOrder jets ≤ max (max Rw.jetOrder Rw.taylorOrder) jets
    rw [before.taylorOrder]
    exact max_le_max (le_max_right _ _) le_rfl
  · rw [← withItems_eq_of_before (closeDemands_before L before) c]
    refine ⟨rfl, before.retainedJoins, rfl, rfl, rfl, rfl, ?_, ?_, before.angularBufferPowers, before.safeIntervalLength,
      collarW, rfl, rfl⟩
    · show max R'.jetOrder jets = max Rw.jetOrder jets
      rw [before.jetOrder]
    · show max R'.taylorOrder jets = max Rw.taylorOrder jets
      rw [before.taylorOrder]
  · rw [oldAnswer]
    exact joinsO
  · intro j hj
    rw [oldAnswer]
    exact le_antisymm (controls₀.angle j) (ceilings₀ j hj)
  · intro x w hw
    rw [oldAnswer, members x]
    exact refines₀.2.words (Finset.mem_union_right _ hw)

/-- The old template selects a model at which to apply the initial trial builder. -/
theorem solved_initialFitted_atTemplate [NeZero v] {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (useCentral : Bool) {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (R Rw : PacketRequest m n k b) (sameW : R.SameItems Rw) (floor : Fin m → ℝ)
    (extra : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (extraClosed : SublistClosed extra)
    (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ)
    (holds : ∀ x, kept.Holds (fun _ => closeDemands
      (fun i => ((X.withOperandRoot useCentral).atom lists i).core) Rw) univ x (need x))
    (ceiling₀ : Fin m → ℝ)
    (oldInitial : FittedOldWordClass oldWorking oldOn
      (solvedInitialOldTemplate kept (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R)
        R.retainedJoins Rw need level powers extra extraClosed) ceiling₀)
    (pay : FittedInitialWordPayment X oldWorking oldOn useCentral kept lists oldOf workingOf partOf marginOf
      (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) Rw) floor need level powers) :
      ∃ wordCeiling : Fin m → ℝ, (∀ j, 0 < wordCeiling j ∧ floor j / 4 ≤ wordCeiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling₀ j / 4) (wordCeiling j)) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
          (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧
          (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + marginOf a < (oldWorking (oldOf a)).controls.backstep ∧
          (oldWorking (oldOf a)).controls.safeIntervalLength ≤ 1 ∧
          (oldWorking (oldOf a)).controls.retainedJoins = R'.retainedJoins ∧
          (∀ j ∈ R'.retainedJoins,
            (oldWorking (oldOf a)).controls.maximumJoinEpsilon j = 4 * R'.maximumJoinEpsilon j) ∧
          ∀ x, extra ⊆ ((oldWorking (oldOf a)).member x).derivatives := by
  obtain ⟨room₀, bound₀, model₀, select⟩ := oldInitial
  exact solved_initialFitted_atClassModel X oldWorking oldOn useCentral lists oldOf workingOf partOf marginOf
    R Rw sameW floor extra extraClosed need level powers holds ceiling₀ room₀ bound₀ model₀ select (pay bound₀ model₀)

/-- Choose the working room after the fixed finite word request. The
old ceiling is fixed from the items, and the fitted calculation also
specifies the cap of its word class. The old working request pays
the specified backstep margin.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77`.
-/
theorem solved_initialFitted_of_cappedSelection_above [NeZero v] {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (oldGood : OldAnswer → GoodSweeps (V.restrict frameCut).chart)
    (oldInitial : ∀ R, CappedInitialClass oldWorking oldOn oldGood R) (useCentral : Bool)
    {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (R : PacketRequest m n k b) (floor : Fin m → ℝ)
    (build : ∀ items : Fin v → PacketRequest m n k b,
      (∀ e, (closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R).SameItems (items e)) →
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
        (∀ x, kept.Holds items univ x (need x)) ∧
        ∀ (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
          ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ), IsOpen near ∧
            Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ (∀ j, floor j ≤ cap j) ∧ 0 ≤ reserve ∧
          ∀ a₀ : OldAnswer, oldOn a₀ univ → Contains (oldWorking a₀) need univ level powers →
            (oldWorking a₀).controls.jetOrder ≤ B → (oldWorking a₀).controls.taylorOrder ≤ B →
            model.SameBeforeCeiling ((oldWorking a₀).controls.withItems model) →
            (oldWorking a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (oldWorking a₀).controls.maximumJoinEpsilon j ≤ cap j) →
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (oldWorking a₀).controls side jets c →
              c.backstep + reserve < (oldWorking a₀).controls.backstep →
            ∀ (closed : ∀ e ∈ (univ : Set (Fin v)), ClosedItems ((X.withOperandRoot useCentral).atom lists e).core (items e))
              (_ : ∀ e ∈ (univ : Set (Fin v)), ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
                t ∈ ((X.withOperandRoot useCentral).atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ (univ : Set (Fin v)), OrdinaryRoomFits ((X.withOperandRoot useCentral).atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ (univ : Set (Fin v)), RoomInRequirements (c.withItems (items e))) (_ : oldOn a₀ univ)
              (_ : (oldWorking a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items univ x I → I.In ((oldWorking a₀).items x)),
            ∃ a : Answer, oldOf a = a₀ ∧ workingOf a = ⟨c, items⟩ ∧ partOf a = univ ∧ marginOf a = reserve)
    : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ wordCeiling : Fin m → ℝ, (∀ j, 0 < wordCeiling j ∧ floor j / 4 ≤ wordCeiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (wordCeiling j)) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
        (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + marginOf a < (oldWorking (oldOf a)).controls.backstep ∧
          (oldWorking (oldOf a)).controls.safeIntervalLength ≤ 1 := by
  let base := solvedInitialOldItems (u := u) kept
    (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R) R.retainedJoins
  obtain ⟨ceiling₀, positive, atWords⟩ := oldInitial base
  refine ⟨fun j => ceiling₀ j / 4, fun j => div_pos (positive j) four_pos, fun Rw same => ?_⟩
  obtain ⟨need, level, powers, holds, pay⟩ := build _ fun _ => closeDemands_items _ same
  let template := solvedInitialOldTemplate kept
    (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R)
    R.retainedJoins Rw need level powers ∅ SublistClosed.empty
  have oldClass : FittedOldWordClass oldWorking oldOn template ceiling₀ := by
    have items : base.SameItems template := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨room, bound, model, opened, centre, select⟩ := atWords template items
    refine ⟨room, bound, model, opened, centre, ?_⟩
    intro cap cap0 padding padding0 ask cls below
    obtain ⟨a, W, on, same, advance, joins, before, angles, clock, jet, taylor, _, cover, _⟩ :=
      select cap cap0 padding padding0 ask cls below
    exact ⟨a, W, on, same, advance, joins, before, angles, clock, jet, taylor, cover⟩
  obtain ⟨wordCap, wordCap0, room, opened, centre, bound, model, ready⟩ :=
    solved_initialFitted_atTemplate X oldWorking oldOn useCentral lists oldOf workingOf partOf marginOf
      R Rw same floor ∅ SublistClosed.empty need level powers holds ceiling₀ oldClass pay
  refine ⟨wordCap, wordCap0, room, opened, centre, bound, model, fun Q before below => ?_⟩
  obtain ⟨a, W, on, common, advance, joins, cover, jet, taylor, cls, clock, padding, length, _, _, _⟩ :=
    ready Q before below
  exact ⟨a, W, on, common, advance, joins, cover, jet, taylor, cls, clock, padding, length⟩

/-- Fix the old derivative inventory of a solved reply before the old
angle is chosen. The old answer also pays the announced words for the
finite continuation.
Source: `03-separation.tex:133–147,191–205`;
`04-calculus.tex:34–77,827–869,1011–1050,1086–1093`. -/
theorem solved_initialFitted_of_scheduledSelection [NeZero v]
    (oldData : ReserveDraft.PreparedListAnswerData (V.restrict frameCut) old g)
    (oldInitial : ∀ Q, Nonempty (ReserveDraft.ScheduledInitialClass oldData Q))
    (useCentral : Bool) {kept : KeptItems m v} (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → oldData.Answer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ) (R : PacketRequest m n k b)
    (extra : Finset (List (ComplexDerivativeSlot ((n + q) + k)))) (extraClosed : SublistClosed extra)
    (build : FittedInitialWordPlan X oldData.working oldData.On useCentral kept lists oldOf workingOf partOf marginOf
      (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R) (fun _ => 0)) :
    ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ model : PacketRequest m n k b,
      ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
          (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension Q W ∧
          W.retainedJoins = Q.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧
          (workingOf a).controls.backstep = Q.backstep ∧
          Q.backstep + marginOf a < (oldData.working (oldOf a)).controls.backstep ∧
          (oldData.working (oldOf a)).controls.safeIntervalLength ≤ 1 ∧
          (oldData.working (oldOf a)).controls.retainedJoins = Q.retainedJoins ∧
          (∀ j ∈ Q.retainedJoins,
            (oldData.working (oldOf a)).controls.maximumJoinEpsilon j = 4 * Q.maximumJoinEpsilon j) ∧
          ∀ x, extra ⊆ ((oldData.working (oldOf a)).member x).derivatives := by
  obtain ⟨need, level, powers, holds, pay⟩ := build
  let template := solvedInitialOldTemplate kept
    (fun _ => closeDemands (fun i => ((X.withOperandRoot useCentral).atom lists i).core) R)
    R.retainedJoins R need level powers extra extraClosed
  obtain ⟨cls⟩ := oldInitial template
  have oldClass : FittedOldWordClass oldData.working oldData.On template cls.ceiling := by
    refine ⟨cls.room, cls.orderBound, cls.model,
      cls.room_open, cls.room_contains, ?_⟩
    intro cap cap0 padding padding0 Q same below
    obtain ⟨a, W, on, common, advance, joins, caps, clock, _, cover, jets, taylor, model, _⟩ :=
      cls.selectCapped same cap cap0 padding padding0 below
    refine ⟨a, W, on, common, advance, joins, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [common 0]
      exact model
    · rw [← common 0] at caps
      exact caps
    · rw [← common 0] at clock
      exact clock
    · rw [← common 0] at jets
      exact jets
    · rw [← common 0] at taylor
      exact taylor
    · rw [← common 0] at cover
      exact cover
  obtain ⟨wordCeiling, wordPositive, room, opened, centre, bound, model, select⟩ :=
    solved_initialFitted_atTemplate X oldData.working oldData.On useCentral lists oldOf workingOf partOf marginOf
      R R (PacketRequest.SameItems.refl R) (fun _ => 0) extra extraClosed
      need level powers holds cls.ceiling oldClass pay
  exact ⟨fun j => min (cls.ceiling j / 4) (wordCeiling j),
    fun j => lt_min (div_pos (cls.ceiling_positive j) four_pos) (wordPositive j).1,
    room, opened, centre, bound, model, select⟩

/-- The selected old answer may give a separate preparation ceiling for
each finite derivative request. -/
theorem solved_initialFitted_of_cappedSelection [NeZero v] {OldAnswer : Type}
    (oldWorking : OldAnswer → ListRequest m (n + q) k v (Fin.append b u))
    (oldOn : OldAnswer → Set (Fin v) → Prop) (oldGood : OldAnswer → GoodSweeps (V.restrict frameCut).chart)
    (oldInitial : ∀ R, CappedInitialClass oldWorking oldOn oldGood R) (useCentral : Bool)
    {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → OldAnswer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (marginOf : Answer → ℝ)
    (build : ∀ items : Fin v → PacketRequest m n k b,
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
        (∀ x, kept.Holds items univ x (need x)) ∧
        ∀ (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
          ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ), IsOpen near ∧
            Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 0 ≤ reserve ∧
          ∀ a₀ : OldAnswer, oldOn a₀ univ → Contains (oldWorking a₀) need univ level powers →
            (oldWorking a₀).controls.jetOrder ≤ B → (oldWorking a₀).controls.taylorOrder ≤ B →
            model.SameBeforeCeiling ((oldWorking a₀).controls.withItems model) →
            (oldWorking a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (oldWorking a₀).controls.maximumJoinEpsilon j ≤ cap j) →
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (oldWorking a₀).controls side jets c →
              c.backstep + reserve < (oldWorking a₀).controls.backstep →
            ∀ (closed : ∀ e ∈ (univ : Set (Fin v)), ClosedItems ((X.withOperandRoot useCentral).atom lists e).core (items e))
              (_ : ∀ e ∈ (univ : Set (Fin v)), ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
                t ∈ ((X.withOperandRoot useCentral).atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ (univ : Set (Fin v)), OrdinaryRoomFits ((X.withOperandRoot useCentral).atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ (univ : Set (Fin v)), RoomInRequirements (c.withItems (items e))) (_ : oldOn a₀ univ)
              (_ : (oldWorking a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items univ x I → I.In ((oldWorking a₀).items x)),
            ∃ a : Answer, oldOf a = a₀ ∧ workingOf a = ⟨c, items⟩ ∧ partOf a = univ ∧ marginOf a = reserve)
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ wordCeiling : Fin m → ℝ, (∀ j, 0 < wordCeiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (wordCeiling j)) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
        (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + marginOf a < (oldWorking (oldOf a)).controls.backstep ∧
          (oldWorking (oldOf a)).controls.safeIntervalLength ≤ 1 := by
  obtain ⟨ceiling, positive, atWords⟩ :=
    solved_initialFitted_of_cappedSelection_above X oldWorking oldOn oldGood oldInitial useCentral lists
      oldOf workingOf partOf marginOf R (fun _ => 0) (fun items _ => by
        obtain ⟨need, level, powers, holds, prepare⟩ := build items
        refine ⟨need, level, powers, holds, fun B model => ?_⟩
        obtain ⟨near, jets, cap, reserve, opened, germ, cap0, reserve0, ready⟩ := prepare B model
        exact ⟨near, jets, cap, reserve, opened, germ, cap0, fun j => (cap0 j).le, reserve0, ready⟩)
  refine ⟨ceiling, positive, fun Rw same => ?_⟩
  obtain ⟨wordCap, cap, ready⟩ := atWords Rw same
  exact ⟨wordCap, fun j => (cap j).1, ready⟩

/-- The immediate old list supplies the capped selection. -/
theorem solved_initialFitted_of_build [NeZero v] (short : A₀.ShortWindows) (useCentral : Bool)
    {kept : KeptItems m v}
    (lists : Fin v → ItemDomainLists m n b)
    {Answer : Type} (oldOf : Answer → A₀.Answer) (workingOf : Answer → ListRequest m n k v b)
    (partOf : Answer → Set (Fin v)) (reserveOf : Answer → ℝ)
    (build : ∀ items : Fin v → PacketRequest m n k b,
      ∃ (need : Fin v → PacketRequest m (n + q) k (Fin.append b u)) (level : ℕ) (powers : List ℕ),
        (∀ x, kept.Holds items univ x (need x)) ∧
        ∀ (B : ℕ) (model : PacketRequest m (n + q) k (Fin.append b u)),
          ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (cap : Fin m → ℝ) (reserve : ℝ), IsOpen near ∧
            Blueprint.complexify b ∈ near ∧ (∀ j, 0 < cap j) ∧ 0 ≤ reserve ∧
          ∀ a₀ : A₀.Answer, A₀.On a₀ univ → Contains (A₀.working a₀) need univ level powers →
            (A₀.working a₀).controls.jetOrder ≤ B → (A₀.working a₀).controls.taylorOrder ≤ B →
            model.SameBeforeCeiling ((A₀.working a₀).controls.withItems model) →
            (A₀.working a₀).controls.safeIntervalLength ≤ 1 →
            (∀ j, (A₀.working a₀).controls.maximumJoinEpsilon j ≤ cap j) →
            ∃ side : ℝ, ∀ c : PacketRequest m n k b, FollowsControls G near (A₀.working a₀).controls side jets c →
              c.backstep + reserve < (A₀.working a₀).controls.backstep →
            ∀ (closed : ∀ e ∈ (univ : Set (Fin v)), ClosedItems ((X.withOperandRoot useCentral).atom lists e).core (items e))
              (_ : ∀ e ∈ (univ : Set (Fin v)), ∀ t : Space n, (fun j => (t j : ℂ)) ∈ c.ordinary.larger →
                t ∈ ((X.withOperandRoot useCentral).atom lists e).core.ordinaryDomain)
              (_ : ∀ e ∈ (univ : Set (Fin v)), OrdinaryRoomFits ((X.withOperandRoot useCentral).atom lists e).core (PacketRequest.empty c.ordinary)
                { c.withItems (items e) with ordinaryDomainRequirements := [] })
              (_ : ∀ e ∈ (univ : Set (Fin v)), RoomInRequirements (c.withItems (items e))) (_ : A₀.On a₀ univ)
              (_ : (A₀.working a₀).controls.retainedJoins = c.retainedJoins)
              (_ : ∀ x I, kept.Asked items univ x I → I.In ((A₀.working a₀).items x)),
            ∃ a : Answer, oldOf a = a₀ ∧ workingOf a = ⟨c, items⟩ ∧ partOf a = univ ∧ reserveOf a = reserve)
    (R : PacketRequest m n k b) : ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw → ∃ wordCeiling : Fin m → ℝ, (∀ j, 0 < wordCeiling j) ∧
      ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ min (ceiling j) (wordCeiling j)) →
        ∃ (a : Answer) (W : PacketRequest m n k b), univ ⊆ partOf a ∧
        (∀ e, (workingOf a).member e = W) ∧ LaterRequestExtension R' W ∧ W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
        W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ W₀.SameBeforeCeiling W ∧ (workingOf a).controls.backstep = R'.backstep ∧
          R'.backstep + reserveOf a < (A₀.working (oldOf a)).controls.backstep ∧
          (A₀.working (oldOf a)).controls.safeIntervalLength ≤ 1 :=
  solved_initialFitted_of_cappedSelection X A₀.working A₀.On A₀.good
    (A₀.initialCappedClass short) useCentral lists oldOf workingOf partOf reserveOf build R

#print axioms solved_initialFitted_atClassModel
#print axioms solved_initialFitted_atTemplate
#print axioms solved_initialFitted_of_scheduledSelection
#print axioms solved_initialFitted_of_cappedSelection_above
#print axioms solved_initialFitted_of_cappedSelection
#print axioms solved_initialFitted_of_build

end Hilbert16.CleanRoom.Series
