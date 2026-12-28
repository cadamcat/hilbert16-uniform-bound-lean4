import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.SourceResponses
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularPreparedChargeReply
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawRateBounds
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.RequestRooms.AngularRooms
/-! # Physical source charges of a selected prepared list and its scalar read -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.RateFamilyPreparation
open private originalIndex from Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

def ListReplyWithCharges (W : ListRequest m n k v b) (A : ControlledPacketTests F b W.controls ι) (L : Fin v → FrameAtom C)
    (cuts : ∀ e, WorkingCuts (L e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (G : Fin v → PacketRequest m n k b → ℝ) (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    (source join : Fin v → ℝ) (charge : ∀ e, PacketAtom (L e).core → ℝ) : Prop :=
  ∃ J : OwnEstimates W A L,
    (∀ e, source e ≤ (J.bounds e).sourcePrecision ∧ join e ≤ (J.bounds e).joinPrecision) ∧
    (∀ e, HasAtomSourceCharge (J.bounds e).toUniformPacketBounds (charge e)) ∧
    (∀ e i, (J.evaluation e i).lift = (seed e i).lift) ∧
    (∀ e i c word z, z ∈ (J.evaluation e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((J.evaluation e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z) ∧
    (∀ e t ht, ((J.bounds e).transition t ht).truncation = (cuts e).truncation t ht) ∧
    (∀ e l sign j t ht matchAt, ((J.bounds e).background_transition l sign j t ht matchAt).truncation =
      (cuts e).backgroundTruncation l sign j t ht matchAt) ∧
    (∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (J.evaluation e) Q (G e Q)) ∧
    ∃ far : RateThreshold m, CommonFar A far ∧
      (∀ i z, ForwardTarget A far i z → J.threshold.Ready (A.test i).path z.re) ∧
      ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
        GoodWindows (A.test i) W.controls.collarWindowConstant
          (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
          (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u →
        SafeColumn (J.evaluation e i) (J.bounds e).threshold (J.bounds e).constant u
section RateTransport

variable {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
  {G : RateThreshold m} {rates : CommonFar A G} {growth : OrdinaryRoomGrowth A.test G}

/-- A list reply on the rate and gap inequalities of a family is a list reply on the family.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem ListReplyWithCharges.of_rates {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {growths : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {source join : Fin v → ℝ} {charge : ∀ e, PacketAtom (L e).core → ℝ}
    (reply : ListReplyWithCharges W (rateGapInput A G rates growth) L cuts seed growths Good source join charge) :
    ListReplyWithCharges W A L cuts seed growths Good source join charge := by
  obtain ⟨J, precision, charges, lift, cutoff, chosen, background, grows, far, numerical, ready, columns⟩ := reply
  have target {i : ι} {z : ℂ} (h : ForwardTarget A
      ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩ i z) :
      ForwardTarget (rateGapInput A G rates growth) far i z := by
    obtain ⟨base, late⟩ := (RateThreshold.ready_append (rateGapInput A G rates growth).threshold far).mp h.2.2
    exact ⟨h.1, RateThreshold.Ready.rateReady base, late⟩
  exact ⟨namedEstimates J, precision, (fun e q => charges e (ratedIndex q)), lift, cutoff, chosen, background,
    fun e Q small => namedGrowth (A := A.withItems (W.items e)) (G := G) (rates := rates) (growth := growth)
      (grows e Q small), ⟨(rateGapInput A G rates growth).threshold.comparisons ++ far.comparisons⟩,
    rates_append numerical, fun i z h => ready i z (target h), fun e i u after h good => columns e i u after (target h) good⟩

end RateTransport

theorem ListReplyWithCharges.member {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} {sourceLow joinLow : Fin v → ℝ} {charge : ∀ e, PacketAtom (L e).core → ℝ}
    (reply : ListReplyWithCharges W A L cuts seed G Good sourceLow joinLow charge) (e : Fin v) :
    ScalarReplyWithCharges (W := W.member e) (A.withItems (W.items e)) (cuts e) (seed e) (G e)
      (sourceLow e) (joinLow e) (charge e) := by
  obtain ⟨J, precision, charges, lift, cutoff, chosen, background, grows, far, common, ready, _⟩ := reply
  let source := sourceResponseOfBounds (J.bounds e)
  let O : FlagPacketResponse (A.withItems (W.items e)) (seed e) :=
    { source with
      cutoff_overlap := cutoff e
      lifts := fun i sign j => congrFun (congrFun (lift e i) sign) j }
  refine ⟨O, precision e, charges e, rfl, ⟨chosen e, background e⟩, grows e, far, common, fun i z target => ⟨fun after sign j => ?_, ?_⟩,
    J.own_losses e⟩
  · exact lt_of_eq_of_lt ((((A.withItems (W.items e)).test i).geometry.common_start sign j).trans
      ((A.withItems (W.items e)).test i).geometry_backstep) after
  · exact J.bounds_ready e i z.re (ready i z target)


variable {W : PacketRequest m n k b} {O : OrdinaryRoom n b}
  {growth : PacketRequest m n k b → ℝ}

theorem ScalarReplyWithCharges.onOrdinaryRoom {A : ControlledPacketTests F b W ι} {cuts : WorkingCuts Out W}
    {seed : ∀ i, PacketFlagEvaluation Out (A.test i)} (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (range : PacketFamilyOrdinaryRange A O) {source join : ℝ} {charge : PacketAtom Out → ℝ}
    (reply : ScalarReplyWithCharges A cuts seed growth source join charge) :
    ScalarReplyWithCharges (W := W.withRoom O) (packetFamilyOnOrdinaryRoom A O range) (cuts.onRoom O)
      (fun i => flagOnOrdinaryRoom A O range i (seed i)) growth source join charge := by
  obtain ⟨answer, precision, charges, family, planned, grows, far, common, targets, losses⟩ := reply
  have receipts := responseOnOrdinaryRoom_forward range answer targets losses
  have onCharges : HasAtomSourceCharge (responseOnOrdinaryRoom range answer).bounds.toUniformPacketBounds charge := by
    intro q
    exact charges (originalIndex (range.on_response answer) W.retainedJoins W
      (fun i => (answer.family.test i).join_epsilon_guard) q)
  refine ⟨responseOnOrdinaryRoom range answer, precision, onCharges, ?_, planned, fun Q held => ?_, far, common, receipts.1, receipts.2⟩
  · have moved (B : ControlledPacketTests F b W ι) (eq : B = A) (r : PacketFamilyOrdinaryRange B O) :
        packetFamilyOnOrdinaryRoom B O r = packetFamilyOnOrdinaryRoom A O range := by
      subst eq
      rfl
    exact moved _ family _
  · have supported : (Q.withRoom W.ordinary).Refines W := held.onOrdinaryRoom W.ordinary
    have same : (Q.withRoom W.ordinary).SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
    exact labelGrowthOnOrdinaryRoom (range.on_response answer)
      (PacketLabelGrowth.of_sameShape same.symm ((shape _ Q same) ▸ grows _ supported))

/-- The rates are read at a selected answer and a prescribed set of
common angles before supplying its admitted family. -/
def PreparedListAnswers.PreciseAtWithCharges (S : PreparedListAnswers V L G) (a : S.Answer)
    (ε : Fin m → ℝ) (source join : Fin v → ℝ) (charge : ∀ e, PacketAtom (L e).core → ℝ) : Prop :=
  ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (B : ControlledPacketTests F b (S.admission a) ι),
    B.InAngularRooms → V.carrier.Carries B → (∀ i, (B.test i).geometry.epsilon = ε) →
  let A := B.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
  ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
    (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
    ListReplyWithCharges ((S.working a).select index) A (fun e => L (index e))
      (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
      (fun e => G (index e)) (fun _ => (S.good a).sets δ) (fun e => source (index e)) (fun e => join (index e)) (fun e => charge (index e))

/-- The selected list rates are retained at the fitted scalar's exact
admission and literal cut. -/
theorem PreparedListAnswers.scalar_preciseAtWithCharges (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e : Fin v)
    (a : (S.scalar shape (X := V.carrier) rfl e).Answer)
    {ε : Fin m → ℝ} {source join : Fin v → ℝ} {charge : ∀ e, PacketAtom (L e).core → ℝ}
    (precision : S.PreciseAtWithCharges a.val.1 ε source join charge) :
    PreparedScalarAnswers.PreciseAtWithCharges (S.scalar shape (X := V.carrier) rfl e) a ε (source e) (join e) (charge e) := by
  rcases a with ⟨⟨a, O⟩, on, _, large⟩
  intro ι B angular carried angles
  intro seed
  let controls := (S.working a).controls
  let W := (S.working a).member e
  let A := B.weaken (refines_replyReference (W.withRoom O) (S.reserve_nonnegative a)) rfl
  let within := PacketFamilyOrdinaryRange.of_box_subset B controls.ordinary large
  let full := packetFamilyOnOrdinaryRoom B controls.ordinary within
  let wide : ControlledPacketTests F b (S.admission a) ι := full.withItems controls
  have held : V.carrier.Carries wide :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have single : S.On a (range fun _ : Fin 1 => e) :=
    S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
  let readWide := (wide.weaken (refines_replyReference controls (S.reserve_nonnegative a)) rfl).withItems W
  let flags (i : ι) : PacketFlagEvaluation (L e).core (readWide.test i) := { seed i with }
  have fixed (i : ι) : (wide.test i).geometry.epsilon = ε := angles i
  have reply := (precision (fun _ : Fin 1 => e) single ι wide angular held fixed
    (fun _ => flags) (fun _ _ _ => rfl) 1 one_pos).member 0
  have back : PacketFamilyOrdinaryRange readWide O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact reply.onOrdinaryRoom (shape e) back

#print axioms PreparedListAnswers.scalar_preciseAtWithCharges

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
