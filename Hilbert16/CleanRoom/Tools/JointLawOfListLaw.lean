import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatumLaw
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # The joint law of a list with answered requests

At common demands of all members the estimates of an answered request are a joint response. The packet data of the
members have at a finite request the common working request of one answer, so a list with answered requests has the
joint law. Source: `03-separation.tex:78–205,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–429,695–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {ι : Type}

section Common

variable {controls X : PacketRequest m n k b} {B : ControlledPacketTests F b controls ι}

/-- Joint estimates at the same demands of all members are frame estimates.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def OwnEstimates.frame (J : OwnEstimates ⟨controls, fun _ => X⟩ B L)
    (grows : ∀ e Q, Q.Refines (controls.withItems X) → PacketLabelGrowth (B.withItems X) (J.evaluation e) Q (G e Q)) :
    FrameEstimates (B.withItems X) v L J.evaluation (fun _ _ _ _ => True) where
  evaluation := J.evaluation
  same_lifts _ _ _ _ := rfl
  good_evaluation _ _ := trivial
  growthBound := G
  growth := grows
  bounds := J.bounds
  commonThreshold := J.threshold
  common_threshold_expressions := J.threshold_expressions
  common_comparisons_diverge i e he := by
    obtain ⟨t, ht, same⟩ := J.threshold_expressions e he
    rw [same]
    exact B.comparisons_diverge i t ht
  bounds_ready := J.bounds_ready
  crossJoinWeight _ _ := J.joinWeight
  crossJoinWeight_nonnegative _ _ := J.joinWeight_nonnegative
  cross_loss e e' ε positive := by
    obtain ⟨c, H, nonnegative, numerical, losses⟩ := J.cross_losses ε positive
    refine ⟨c, H, numerical.expressions, fun c' H' le inside => ⟨nonnegative.trans le, fun own source src => ?_⟩⟩
    refine Hilbert16.FrameMaps.numericalCrossLossAt_mono (losses e e' src) le fun u ready d hd => ready d ?_
    rcases List.mem_append.mp hd with hd | hd
    · exact (List.mem_append.mp hd).elim (own d) (source d)
    · exact inside d hd
  cross_join_room _ e' := J.join_room e'
  common_join_room := ⟨J.joinWeight, J.joinWeight_nonnegative, fun _ _ => le_rfl, J.join_room⟩
  common_safe_columns := J.safe_columns

/-- The reply of an answered request at common demands is a joint response.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429`. -/
theorem ListReply.joint {cuts : ∀ e, WorkingCuts (L e).core (controls.withItems X)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((B.withItems X).test i)}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply ⟨controls, fun _ => X⟩ B L cuts seed G Good) {R : PacketRequest m n k b}
    (asks : R.Refines (controls.withItems X)) :
    ∃ far : RateThreshold m, CommonFar (B.withItems X) far ∧ JointResponse (B.withItems X) L seed far R G := by
  obtain ⟨J, lift, cutoff, _, _, grows, far, common, ready, _⟩ := reply
  let O (e : Fin v) : FlagPacketResponse (B.withItems X) (seed e) :=
    { sourceResponseOfBounds (J.bounds e) with
      cutoff_overlap := cutoff e
      lifts := fun i sign j => congrFun (congrFun (lift e i) sign) j }
  refine ⟨far, common, B.withItems X, J.evaluation, J.frame grows, O,
    fun e => ⟨rfl, HEq.rfl, HEq.rfl, fun i z target => ⟨fun after sign j => ?_, ?_⟩, J.own_losses e⟩, ?_, ?_, ?_⟩
  · exact lt_of_eq_of_lt ((((B.withItems X).test i).geometry.common_start sign j).trans
      ((B.withItems X).test i).geometry_backstep) after
  · exact J.bounds_ready e i z.re (ready i z target)
  · exact fun i u after rates far => ready i (u : ℂ) ⟨after, rates, far⟩
  · intro ε positive
    obtain ⟨c, H, nonnegative, numerical, losses⟩ := J.cross_losses ε positive
    exact ⟨c, H, nonnegative, numerical, losses⟩
  · exact fun e Q held => grows e Q (held.trans (PacketRequest.frameOverlay_refines_right asks))

/-- The replies on one family for all determinations with common lifts. -/
def RepliesAt (controls : PacketRequest m n k b) (items : Fin v → PacketRequest m n k b)
    (B : ControlledPacketTests F b controls ι) (L : Fin v → FrameAtom C) (G : Fin v → PacketRequest m n k b → ℝ)
    (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))) : Prop :=
  ∃ cuts : ∀ e, WorkingCuts (L e).core (controls.withItems (items e)),
    ∀ seed : ∀ e i, PacketFlagEvaluation (L e).core ((B.withItems (items e)).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ListReply ⟨controls, items⟩ B L cuts seed G Good

/-- The demands of a request may contain its controls. -/
theorem RepliesAt.with_controls {items : Fin v → PacketRequest m n k b}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} (h : RepliesAt controls items B L G Good) :
    RepliesAt controls (fun e => controls.withItems (items e)) B L G Good := by
  obtain ⟨cuts, reply⟩ := h
  refine ⟨cuts, fun seed lifts => ?_⟩
  obtain ⟨J, rest⟩ := reply seed lifts
  exact ⟨{
    evaluation := J.evaluation
    bounds := J.bounds
    threshold := J.threshold
    threshold_expressions := J.threshold_expressions
    bounds_ready := J.bounds_ready
    bounds_rates := J.bounds_rates
    joinWeight := J.joinWeight
    joinWeight_nonnegative := J.joinWeight_nonnegative
    join_room := J.join_room
    own_losses := J.own_losses
    cross_losses := J.cross_losses
    safe_columns := J.safe_columns
    cutoff_sources := J.cutoff_sources
    cutoff_control := J.cutoff_control }, rest⟩

end Common

variable {V : ServedChart C}

/-- An answered request whose members have the same demands has a joint response on its families in every smaller
ordinary room. Source: `03-separation.tex:78–205`; `04-calculus.tex:34–77,95–134,223–241,407–429`. -/
theorem ListAnswers.joint (S : ListAnswers V L G) (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (e₀ : Fin v) {a : S.Answer} (on : S.On a univ) {W : PacketRequest m n k b}
    (same : ∀ e, (S.working a).member e = W) {O : OrdinaryRoom n b} (large : O.larger ⊆ W.ordinary.larger)
    {R : PacketRequest m n k b} (asks : R.Refines W) {A : ControlledPacketTests F b (W.withRoom O) ι}
    (angular : A.InAngularRooms) (carried : V.carrier.Carries A)
    (seed : ∀ e i, PacketFlagEvaluation (L e).core (A.test i))
    (lifts : ∀ e e' i sign j, (seed e i).lift sign j = (seed e' i).lift sign j) :
    ∃ far : RateThreshold m, CommonFar A far ∧ JointResponse A L seed far R G := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by have := e₀.isLt; omega⟩
  obtain rfl := same e₀
  let controls := (S.working a).controls
  let X := (S.working a).member e₀
  let range : PacketFamilyOrdinaryRange A controls.ordinary := PacketFamilyOrdinaryRange.of_box_subset A controls.ordinary large
  let full : ControlledPacketTests F b X ι := packetFamilyOnOrdinaryRoom A controls.ordinary range
  let B : ControlledPacketTests F b controls ι := full.withItems controls
  have held : V.carrier.Carries B := ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  have replies : RepliesAt controls (S.working a).items B L G fun _ => (S.good a).sets 1 :=
    ⟨_, fun seed lifts => S.reply a (id : Fin (u + 1) → Fin (u + 1)) (S.on_subset a _ _ (subset_univ _) on) ι B angular
      held seed lifts 1 one_pos⟩
  have common := replies.with_controls
  rw [show (fun e => controls.withItems ((S.working a).items e)) = fun _ => X from funext same] at common
  obtain ⟨cuts, reply⟩ := common
  obtain ⟨far, numerical, response⟩ := (reply (fun e i => flagOnOrdinaryRoom A controls.ordinary range i (seed e i))
    fun e e' i => funext fun sign => funext fun j => lifts e e' i sign j).joint asks
  have back : PacketFamilyOrdinaryRange full O := PacketFamilyOrdinaryRange.of_box_subset A O Subset.rfl
  exact ⟨far, numerical, response.onOrdinaryRoom shapes back e₀⟩

/-- A nonempty list with answered requests has the joint law, when the frame has packet data over the served chart.
Source: `03-separation.tex:78–205,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,407–429,695–817`. -/
theorem FiniteListLaw.jointLaw {near : Set (ComplexSpace n)} {order : ℕ} (law : FiniteListLaw V near order L)
    {context : PacketData C} (datum : FrameDatum V context)
    (admissions : context.WorkingAdmissions) (level : context.coherenceOrder = order) (e₀ : Fin v) :
    JointLaw C L := by
  obtain ⟨_, backgrounds, marks, reads, coherent, ⟨G, shapes, ⟨S⟩⟩, _⟩ := law
  subst level
  obtain ⟨D, own, growth, rooms, plans⟩ := S.datums_exist datum admissions shapes backgrounds marks reads.2 coherent
  refine ⟨D, own, fun R => ?_⟩
  obtain ⟨a, W, O, on, same, small, large, paid, _, working⟩ := plans (normalizeRequest R)
  refine ⟨W.withRoom O, fun _ => normalizeRequest R, fun e => working e ▸ PacketRequest.refines_refl _,
    fun e => by rw [working e], ((normalizeRequest_pays R).trans paid).onSmallerRoom small large,
    fun _ => normalizeRequest_refines R, fun _ => normalizeRequest_normal R, ?_⟩
  intro ι A _ admitted seed lifts _ _ _
  have held : A.InAngularRooms ∧ V.carrier.Carries A := by
    have general (U : PacketRequest m n k b) (eq : U = W.withRoom O) (fit : U.Refines (W.withRoom O))
        (order : U.taylorOrder = (W.withRoom O).taylorOrder) :
        (A.weaken fit order).InAngularRooms ∧ V.carrier.Carries (A.weaken fit order) →
          A.InAngularRooms ∧ V.carrier.Carries A := by
      subst eq
      rw [family_self A]
      exact id
    exact general _ (working e₀) _ _ (rooms e₀ _ ι _ (admitted e₀))
  obtain ⟨far, common, response⟩ := S.joint shapes e₀ on same large
    ((normalizeRequest_pays R).trans paid).refines held.1 held.2 seed lifts
  refine ⟨far, common, ?_⟩
  rw [show (fun e => (D e).uniform_forward_anchors.growthBound) = G from funext growth]
  exact response

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {ι : Type}

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
