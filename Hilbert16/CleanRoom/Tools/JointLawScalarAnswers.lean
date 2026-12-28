import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.PacketCalculus.CertifiedBackground
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The answered requests of one scalar

The part of the answered requests of a list which concerns one of its members: the estimates of this scalar on
every controlled family in the angular rooms of an answered request which the chart of the frame carries, for all
determinations. An answer holds also in the smaller ordinary rooms.
Source: `03-separation.tex:91–112,132–172,187–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ι : Type}

/-- One scalar's estimates on one family of a working request, on the family itself: the chosen truncations, the
growth of every smaller demand, readiness at the common far targets, and the source losses.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
def ScalarReply {W : PacketRequest m n k b} (A : ControlledPacketTests F b W ι)
    (cuts : WorkingCuts Out W) (seed : ∀ i, PacketFlagEvaluation Out (A.test i))
    (growth : PacketRequest m n k b → ℝ) : Prop :=
  ∃ O : FlagPacketResponse A seed, O.family = A ∧
    PlannedCuts (cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩) O ∧
    (∀ Q, Q.Refines W → PacketLabelGrowth O.family O.evaluation Q (growth Q)) ∧
    ∃ far, CommonFar A far ∧ ResponseAtTargets O far ∧ ResponseSourceLosses O

/-- The answered requests of one scalar with fixed growth constants, over a chart of its frame. Every later extension
of an answered request is paid by an answered later extension of it with the joins of the later request; an ordinary
room which fits the new labels is kept and fits the new answer.
Source: `03-separation.tex:91–112,132–172,187–205,1107–1115,1146–1162,1211–1254`;
`04-calculus.tex:34–77,95–134,223–241,280–313`. -/
structure ScalarAnswers (chart : FamilyCarrier C) (Out : PacketCore Tag F n b)
    (growth : PacketRequest m n k b → ℝ) where
  Answer : Type
  working : Answer → PacketRequest m n k b
  cuts : ∀ a, WorkingCuts Out (working a)
  ordinary : ∀ a (t : Space n), (fun j => (t j : ℂ)) ∈ (working a).ordinary.larger → t ∈ Out.ordinaryDomain
  /-- The room of an answer fits the background coefficients of all its items.
  Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,141–158`. -/
  background : ∀ a, BackgroundRoomFits Out (PacketRequest.empty (working a).ordinary) (working a)
  later : ∀ a R, LaterRequestExtension (working a) R → ∃ a', PaysFiniteRequest R (working a') ∧
    LaterRequestExtension (working a) (working a') ∧ (working a').retainedJoins = R.retainedJoins ∧
    (OrdinaryRoomFits Out ((working a).withRoom R.ordinary) R →
      R.ordinary.larger ⊆ (working a').ordinary.larger ∧
      OrdinaryRoomFits Out ((working a).withRoom R.ordinary) (working a'))
  reply : ∀ a (ι : Type) (A : ControlledPacketTests F b (working a) ι), A.InAngularRooms → chart.Carries A →
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i), ScalarReply A (cuts a) seed growth

/-- The background room of an answer pays every request which the answer contains on a smaller room.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–57,141–158`. -/
theorem backgroundRoomFits_of_answer {K : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}
    (fit : BackgroundRoomFits K (PacketRequest.empty W.ordinary) W) (contains : Q.Refines W)
    (room : Q.ordinary.larger ⊆ W.ordinary.larger) : BackgroundRoomFits K (R.withRoom Q.ordinary) Q := by
  obtain ⟨_, _, _, uses, _, _, transitions, _⟩ := contains
  intro l sign α last new
  refine (closure_mono room).trans (fit l sign α last ?_)
  rcases new with ⟨t, ht, _, rest⟩ | ⟨u, hu, _, rest⟩ | ⟨t, ht, _, rest⟩ | ⟨t, ht, active, rest⟩
  · exact Or.inl ⟨t, transitions t ht, List.not_mem_nil, rest⟩
  · exact Or.inr (Or.inl ⟨u, uses u hu, List.not_mem_nil, rest⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, rest⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, active.1, rest⟩))

/-- The later answers pay the background coefficients of every later request whose room fits its labels.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–57,141–158`. -/
theorem ScalarAnswers.later_background {chart : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
    (P : ScalarAnswers chart Out growth) (a : P.Answer) {Q : PacketRequest m n k b}
    (later : LaterRequestExtension (P.working a) Q)
    (fit : OrdinaryRoomFits Out ((P.working a).withRoom Q.ordinary) Q) :
    BackgroundRoomFits Out ((P.working a).withRoom Q.ordinary) Q := by
  obtain ⟨a', paid, _, _, fitted⟩ := P.later a Q later
  exact backgroundRoomFits_of_answer (P.background a') paid.refines (fitted fit).1

/-! ### Smaller ordinary rooms -/

section Rooms

variable {W : PacketRequest m n k b} {O : OrdinaryRoom n b}

/-- The truncations read no ordinary room. -/
def WorkingCuts.onRoom {K : PacketCore Tag F n b} (cuts : WorkingCuts K W) (O : OrdinaryRoom n b) :
    WorkingCuts K (W.withRoom O) where
  truncation := cuts.truncation
  truncation_terms := cuts.truncation_terms
  child_use := cuts.child_use
  backgroundTruncation := cuts.backgroundTruncation
  backgroundTruncation_terms := cuts.backgroundTruncation_terms
  background_child_use := cuts.background_child_use

/-- A request later than one in a smaller room is later than the original one, and conversely.
Source: `03-separation.tex:106–112,191–205`; `04-calculus.tex:34–42`. -/
theorem laterRequest_of_smallerRoom {R : PacketRequest m n k b}
    (small : O.smaller ⊆ W.ordinary.smaller) (large : O.larger ⊆ W.ordinary.larger)
    (later : LaterRequestExtension (W.withRoom O) R) : LaterRequestExtension W R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, rest⟩ := later
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.trans small, h13.trans large, h14⟩, rest⟩

theorem laterRequest_to_smallerRoom {R : PacketRequest m n k b}
    (later : LaterRequestExtension W R) (small : R.ordinary.smaller ⊆ O.smaller)
    (large : R.ordinary.larger ⊆ O.larger) : LaterRequestExtension (W.withRoom O) R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, h14⟩, rest⟩ := later
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, small, large, h14⟩, rest⟩

theorem PaysFiniteRequest.onSmallerRoom {R : PacketRequest m n k b} (paid : PaysFiniteRequest R W)
    (small : O.smaller ⊆ W.ordinary.smaller) (large : O.larger ⊆ W.ordinary.larger) :
    PaysFiniteRequest R (W.withRoom O) :=
  ⟨paid.refines.trans (Hilbert16.OrdinaryPacketPackages.refines_requestWithRoom W.refines_refl W.ordinary O small large),
    paid.buffers, paid.safe, paid.collar⟩

variable {growth : PacketRequest m n k b → ℝ}

/-- A reply on a family holds in every ordinary room which contains its values.
Source: `03-separation.tex:91–112,142–172,187–205`; `04-calculus.tex:34–77,95–127,223–241`. -/
theorem ScalarReply.onOrdinaryRoom {A : ControlledPacketTests F b W ι} {cuts : WorkingCuts Out W}
    {seed : ∀ i, PacketFlagEvaluation Out (A.test i)} (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q)
    (range : PacketFamilyOrdinaryRange A O) (reply : ScalarReply A cuts seed growth) :
    ScalarReply (W := W.withRoom O) (packetFamilyOnOrdinaryRoom A O range) (cuts.onRoom O)
      (fun i => flagOnOrdinaryRoom A O range i (seed i)) growth := by
  obtain ⟨answer, family, planned, grows, far, common, targets, losses⟩ := reply
  have receipts := responseOnOrdinaryRoom_forward range answer targets losses
  refine ⟨responseOnOrdinaryRoom range answer, ?_, planned, fun Q held => ?_, far, common, receipts.1, receipts.2⟩
  · have moved (B : ControlledPacketTests F b W ι) (eq : B = A) (r : PacketFamilyOrdinaryRange B O) :
        packetFamilyOnOrdinaryRoom B O r = packetFamilyOnOrdinaryRoom A O range := by
      subst eq
      rfl
    exact moved _ family _
  · have supported : (Q.withRoom W.ordinary).Refines W := held.onOrdinaryRoom W.ordinary
    have same : (Q.withRoom W.ordinary).SameGrowthShape Q := ⟨rfl, rfl, rfl, rfl⟩
    exact labelGrowthOnOrdinaryRoom (range.on_response answer)
      (PacketLabelGrowth.of_sameShape same.symm ((shape _ Q same) ▸ grows _ supported))

/-- The families of an answered request in a smaller ordinary room have the reply of the answer.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77,223–241`. -/
theorem scalarReply_inSmallerRoom {chart : FamilyCarrier C} (cuts : WorkingCuts Out W)
    (shape : ∀ P Q, P.SameGrowthShape Q → growth P = growth Q) (large : O.larger ⊆ W.ordinary.larger)
    (reply : ∀ (ι : Type) (A : ControlledPacketTests F b W ι), A.InAngularRooms → chart.Carries A →
      ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i), ScalarReply A cuts seed growth)
    (ι : Type) (A : ControlledPacketTests F b (W.withRoom O) ι) (angular : A.InAngularRooms) (carried : chart.Carries A)
    (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) : ScalarReply A (cuts.onRoom O) seed growth := by
  let range : PacketFamilyOrdinaryRange A W.ordinary := PacketFamilyOrdinaryRange.of_box_subset A W.ordinary large
  let B : ControlledPacketTests F b W ι := packetFamilyOnOrdinaryRoom A W.ordinary range
  let flags : ∀ i, PacketFlagEvaluation Out (B.test i) := fun i => flagOnOrdinaryRoom A W.ordinary range i (seed i)
  have held : chart.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have back : PacketFamilyOrdinaryRange B O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact (reply ι B angular held flags).onOrdinaryRoom shape back

end Rooms

/-! ### One member of a list -/

variable {v : ℕ} {X : FamilyCarrier C} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- One member of a list reply. Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
theorem ListReply.member {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} (reply : ListReply W A L cuts seed G Good) (e : Fin v) :
    ScalarReply (W := W.member e) (A.withItems (W.items e)) (cuts e) (seed e) (G e) := by
  obtain ⟨J, lift, cutoff, chosen, background, grows, far, common, ready, _⟩ := reply
  let source := sourceResponseOfBounds (J.bounds e)
  let O : FlagPacketResponse (A.withItems (W.items e)) (seed e) :=
    { source with
      cutoff_overlap := cutoff e
      lifts := fun i sign j => congrFun (congrFun (lift e i) sign) j }
  refine ⟨O, rfl, ⟨chosen e, background e⟩, grows e, far, common, fun i z target => ⟨fun after sign j => ?_, ?_⟩,
    J.own_losses e⟩
  · exact lt_of_eq_of_lt ((((A.withItems (W.items e)).test i).geometry.common_start sign j).trans
      ((A.withItems (W.items e)).test i).geometry_backstep) after
  · exact J.bounds_ready e i z.re (ready i z target)

/-- The answered requests of one member of a list, in all smaller ordinary rooms.
Source: `03-separation.tex:91–112,132–172,187–205,1211–1254`; `04-calculus.tex:34–77,95–134,223–241,407–429`. -/
def ListAnswers.scalar (S : ListAnswers V L G) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (carrier : X = V.carrier) (e : Fin v) : ScalarAnswers X (L e).core (G e) where
  Answer := { p : S.Answer × OrdinaryRoom n b // S.On p.1 {e} ∧ p.2.smaller ⊆ (S.working p.1).controls.ordinary.smaller ∧
    p.2.larger ⊆ (S.working p.1).controls.ordinary.larger }
  working p := ((S.working p.1.1).member e).withRoom p.1.2
  cuts p := (S.cuts p.1.1 e p.2.1).onRoom p.1.2
  ordinary p t here := S.ordinary p.1.1 e p.2.1 t (p.2.2.2 here)
  background p := backgroundRoomFits_empty_of_reads (S.fits p.1.1 e p.2.1).2.1 p.2.2.2 (fun _ h => h) (fun _ h => h)
  later := by
    rintro ⟨⟨a, O⟩, on, small, large⟩ R later
    have original : LaterRequestExtension ((S.working a).member e) R := laterRequest_of_smallerRoom small large later
    have asked (e' : Fin v) (here : e' ∈ ({e} : Set (Fin v))) :
        (ListRequest.common v R).member e' = R ∧ e' = e := ⟨rfl, here⟩
    obtain ⟨a', on', each, joins, fits⟩ := S.later a {e} (ListRequest.common v R) ⟨e, rfl⟩ on
      (fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact original)
    obtain ⟨paid, extension⟩ := each e rfl
    have before := later.1
    have after := paid.refines
    refine ⟨⟨⟨a', (S.working a').controls.ordinary⟩, on', Subset.rfl, Subset.rfl⟩, paid,
      laterRequest_to_smallerRoom extension (after.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.1)
        (after.2.2.2.2.2.2.2.2.2.2.2.2.1.trans before.2.2.2.2.2.2.2.2.2.2.2.2.1), joins, fun fit => ?_⟩
    obtain ⟨room, member⟩ := fits fun e' here => by obtain ⟨_, rfl⟩ := asked e' here; exact fit
    exact ⟨room, member e rfl⟩
  reply := by
    rintro ⟨⟨a, O⟩, on, small, large⟩ ι A angular carried seed
    refine scalarReply_inSmallerRoom (W := (S.working a).member e) (S.cuts a e on) (shape e) large
      (fun ι A angular carried seed => ?_) ι A angular carried seed
    let B : ControlledPacketTests F b (S.working a).controls ι := A.withItems (S.working a).controls
    have held : X.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    rw [carrier] at held
    have single : S.On a (range fun _ : Fin 1 => e) :=
      S.on_subset a _ _ (range_subset_iff.mpr fun _ => mem_singleton e) on
    exact (S.reply a (fun _ : Fin 1 => e) single ι B angular held (fun _ => seed) (fun _ _ _ => rfl) 1 one_pos).member 0

#print axioms ScalarReply.onOrdinaryRoom
#print axioms scalarReply_inSmallerRoom
#print axioms ListReply.member
#print axioms ListAnswers.scalar

end Hilbert16.CleanRoom.JointGrowth
