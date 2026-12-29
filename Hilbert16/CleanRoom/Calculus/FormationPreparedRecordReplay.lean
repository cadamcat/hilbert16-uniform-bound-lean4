import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
/-! # The later word premise of a reserved list -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft (PreparedJointLaw jointLaw_zero replyReferenceRequest refines_replyReference)
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

structure PreparedListAnswers (V : ServedChart C) (L : Fin v → FrameAtom C)
    (G : Fin v → PacketRequest m n k b → ℝ)
    (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop) where
  Answer : Type
  working : Answer → ListRequest m n k v b
  On : Answer → Set (Fin v) → Prop
  on_subset : ∀ a P P', P' ⊆ P → On a P → On a P'
  cuts : ∀ a e, On a {e} → WorkingCuts (L e).core ((working a).member e)
  /-- The truncations of every answer keep the children of the canonical ones. -/
  cuts_canonical : ∀ a e (on : On a {e}) t ht, ((cuts a e on).truncation t ht).terms =
    (sourcePrefixTruncation (L e).core.tree t.sign t.band t.prefixValues t.budget).terms
  ordinary : ∀ a e, On a {e} → ∀ t : Space n, (fun j => (t j : ℂ)) ∈ (working a).controls.ordinary.larger →
    t ∈ (L e).core.ordinaryDomain
  fits : ∀ a e, On a {e} → OrdinaryRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary)
    { (working a).member e with ordinaryDomainRequirements := [] } ∧
    BackgroundRoomFits (L e).core (PacketRequest.empty (working a).controls.ordinary) ((working a).member e) ∧
    RoomInRequirements ((working a).member e)
  initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
    ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
    Hilbert16.Blueprint.complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
      ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a W, On a univ ∧ (∀ e, (working a).member e = W) ∧ LaterRequestExtension R' W ∧
          W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
          W₀.SameBeforeCeiling W
  later : ∀ a P (R : ListRequest m n k v b), P.Nonempty → On a P →
    (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) →
    (∀ e ∈ P, LaterWords ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e))
  /-- The later answers of an answer without retained joins: for the items of a later request and a bound of its
  orders, one bound of the orders of the answers of the later requests with these items (the items of their members)
  and these selected joins, and with orders at most the bound; their rooms are free. Constants may depend on the finite
  request; before a join the orders of the later requests are not kept, so the answers bound them through those of
  the requests and their items.
  Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,494–537`. -/
  later_bounded : ∀ a P, P.Nonempty → On a P → (working a).controls.retainedJoins = ∅ →
    ∀ (R₀ : ListRequest m n k v b) (T : ℕ), ∃ bound : ℕ,
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension ((working a).member e) (R.member e)) → ∃ a', On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((working a').member e) ∧
        LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          ((working a').member e)) ∧
      (working a').controls.jetOrder ≤ bound ∧ (working a').controls.taylorOrder ≤ bound
  /-- The good real inputs of every answer, carried by finitely many sweeps of the chart. -/
  good : Answer → GoodSweeps V.chart
  reserve : Answer → ℝ
  reserve_nonnegative : ∀ a, 0 ≤ reserve a
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : On a (range index)) (ι : Type)
    (reference : ControlledPacketTests F b (replyReferenceRequest (working a).controls (reserve a)
      (reserve_nonnegative a)) ι),
    reference.InAngularRooms → V.carrier.Carries reference →
    let A := reference.weaken (refines_replyReference (working a).controls (reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReply ((working a).select index) A (fun e => L (index e))
        (fun e => cuts a (index e) (on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (good a).sets δ)

variable (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- Existing answers admit reserve zero and still read evaluation seeds
at their working controls. -/
def ListAnswers.withPreparedReply (S : ListAnswers V L G) : PreparedListAnswers V L G LaterWords where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later a part ask active on advance _ := S.later a part ask active on advance
  later_bounded := S.later_bounded
  good := S.good
  reserve _ := 0
  reserve_nonnegative _ := le_rfl
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact S.reply a index on ι A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) seed lifts δ positive

variable {LaterWords}

abbrev PreparedListAnswers.admission {V : ServedChart C} {Y : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V Y G LaterWords) (a : S.Answer) :=
  replyReferenceRequest (S.working a).controls (S.reserve a) (S.reserve_nonnegative a)

/-- An answer's sweeps fit its own ordinary room and orders. Their short
windows certify columns of the literal reading of the admitted family.
Source: `02-flags.tex:852–876`; `03-separation.tex:149–172`;
`04-calculus.tex:42–64,101–127`. -/
structure PreparedListAnswers.ShortWindows (S : PreparedListAnswers V L G LaterWords) : Prop where
  fits : ∀ a, closure (S.working a).controls.ordinary.larger ⊆ (S.good a).sweeps.near
  orders : ∀ a, (S.good a).sweeps.order ≤ (S.working a).controls.jetOrder ∧
    (S.good a).sweeps.order ≤ (S.working a).controls.taylorOrder
  reply : ∀ a {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (reference : ControlledPacketTests F b (S.admission a) ι),
    reference.InAngularRooms → V.carrier.Carries reference →
    let A := reference.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
    ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
      ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
        (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
        (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3)

/-- The reserve-zero adapter keeps the short reply of the same selected
old answer. -/
theorem ListAnswers.ShortWindows.withPreparedReply {S : ListAnswers V L G} (short : S.ShortWindows) :
    (ListAnswers.withPreparedReply LaterWords S).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact short.reply a index on ι A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) seed lifts δ positive

section Records

variable {s : ℕ} {Y : Fin s → FrameAtom C}

variable {t : ℕ} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

/-- A finite order bound fixes its ordinary room and angle cap before a
working request is read on the chart's selected side power. -/
def PreparedRoomServices (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) : Prop :=
  ∀ bound : ℕ, ∃ (cap : Fin m → ℝ) (depth : RayDepth V.chart),
    (∀ j, 0 < cap j) ∧ RealNeighbourhood V.chart (near bound) ∧
      SlowBackgroundsIn V.chart (near bound) V.order ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
        ∃ jets : ℕ, ServesRoomsWith V.chart V.mark V.order V.power (near bound) depth jets Q

/-- An old fixed room can be used at each finite bound. -/
theorem PreparedRoomServices.of_fixed {ordinary : Set (ComplexSpace n)} (service : RoomService V ordinary) :
    PreparedRoomServices V (fun _ => ordinary) := by
  intro bound
  exact ⟨service.oneCeiling, service.depth, service.ceiling_positive bound,
    service.neighbourhood, service.slow V.order, fun Q jet taylor capped =>
    ⟨service.jets bound, service.servesRoomsWith bound Q jet taylor capped⟩⟩

variable (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)

/-- The listed members use one chart and identifying order. Each selected
answer retains its reserved reply and its short sweep windows. -/
structure PreparedFiniteListLaw (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (Y : Fin s → FrameAtom C) : Prop where
  service : PreparedRoomServices V near
  background_marks : ∀ l, TerminalMarksFree (C.backgroundAtlas l)
  marks : ∀ e, TerminalMarksFree (Y e).core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark C ∧ ∀ e, ReadsAtMarks V.carrier V.mark (Y e).core
  coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (Y e).core R,
    PacketCoherence (Y e).core order plan
  answered : ∃ growth : Fin s → PacketRequest m n k b → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → growth e P = growth e Q) ∧
      ∃ answers : PreparedListAnswers V Y growth LaterWords, answers.ShortWindows
  inside : ∀ e, (Y e).core.realDomain ⊆ C.realDomain
  zero_pruned : ∀ e, ZeroPrefixPruned (Y e).core

def PreparedListedLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    PreparedFiniteListLaw LaterWords V near order Y ∧ Nonempty (PacketRegimeWitness C) ∧ ∃ c₀ : Fin s, (Y c₀).core = C

def PreparedRecutsListed (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∀ (U : Set (Space n)) (W : Set (Space k)) (context : Inside C U W) (inside : ∀ e, Inside (Y e).core U W),
    W.Nonempty → Nonempty (PacketRegimeWitness (recut C U W context)) →
      PreparedListedLaw LaterWords (recut C U W context) fun e => recutAtom (Y e) context (inside e)

/-- The visible cores select occurrences of one reserved listed law,
with its literal recuts and its reserved joint law. -/
def PreparedRecorded (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧
      PreparedListedLaw LaterWords C Y ∧ PreparedRecutsListed LaterWords C Y ∧ PreparedJointLaw C Y

def PreparedListed (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ PreparedJointLaw C Y

variable {LaterWords}

theorem PreparedRecorded.listed {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) :
    PreparedListed C X := by
  obtain ⟨u, Y, index, same, room, _, _, joint⟩ := h
  exact ⟨u, Y, index, same, room, joint⟩

theorem PreparedListed.uniform {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    UniformDatumLaw (X e) := by
  obtain ⟨_, Y, index, same, _, D, receipts, _⟩ := h
  exact same e ▸ (show UniformDatumLaw (Y (index e)).core from ⟨D (index e), receipts (index e)⟩)

theorem PreparedListed.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.uniform e
  exact ⟨datum, path, start, rebase, growth⟩

theorem PreparedRecorded.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) :=
  h.listed.complex e

open Hilbert16.InversePackets.DatumEstimates
open private frame_recut_regime from Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
open private fullForward_freeData from Hilbert16.CleanRoom.Tools.JointLawFreeRecut

/-- Given a request whose refinements are fixed by the room cuts, the selected plan
keeps its member requests and the same earlier admission. -/
theorem PreparedJointLaw.on_product (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    (points : ∀ e, PacketRegimeWitness (room e).core)
    (cofinal : ∀ R : PacketRequest m n k b, ∃ L, PaysFiniteRequest R L ∧
      ∀ Q : PacketRequest m n k b, L.Refines Q → ∀ e, (room e).cut Q = Q)
    (old : PreparedJointLaw C Y) :
    PreparedJointLaw D.core (fun e => productAtom (Y e) D (room e) (free e)) := by
  obtain ⟨P, receipts, oldPlan⟩ := old
  let P' := fun e => (room e).restrictedData (P e) (points e)
  have receipt' (e : Fin s) : DatumReceipts (P' e) := by
    obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts e
    obtain ⟨stored, domains⟩ := (room e).restrictedData_sourceRetention (P e) (points e) cuts rebase
    refine ⟨restriction_complexSupply (room e) (P e) (points e) path, stored, domains, ?_,
      fullForwardData_restrictedData (room e) (P e) (points e) full⟩
    intro history label refined
    exact (room e).toLabelGrowth (growth history label refined)
  refine ⟨P', receipt', fun R => ?_⟩
  obtain ⟨L, hRL, stable⟩ := cofinal R
  obtain ⟨W, Q, reserve, nonnegative, fit, order, hW, hQ, complete, respond⟩ := oldPlan L
  have fixed (e : Fin s) : (room e).cut (Q e) = Q e := stable (Q e) (hQ e) e
  have fit' (e : Fin s) : ((P' e).plan (Q e)).working.Refines W := by
    change ((P e).plan ((room e).cut (Q e))).working.Refines W
    rw [fixed e]
    exact fit e
  have order' (e : Fin s) : ((P' e).plan (Q e)).working.taylorOrder = W.taylorOrder := by
    change ((P e).plan ((room e).cut (Q e))).working.taylorOrder = W.taylorOrder
    rw [fixed e]
    exact order e
  refine ⟨W, Q, reserve, nonnegative, fit', order', hRL.trans hW, fun e => hRL.refines.trans (hQ e), complete, ?_⟩
  intro ι reference angular carried A covers rooms seed aligned cutoffs cap taylor
  have admit (e : Fin s) (Q' : PacketRequest m n k b)
      (fe : ((P e).plan Q').working.Refines W)
      (te : ((P e).plan Q').working.taylorOrder = W.taylorOrder)
      (ce : (A.weaken fe te).Covers ((P e).plan Q').comparisons)
      (re : (P e).familyRooms Q' ι (A.weaken fe te))
      (eq : Q' = Q e) :
      (A.weaken (fit e) (order e)).Covers ((P e).plan (Q e)).comparisons ∧
        (P e).familyRooms (Q e) ι (A.weaken (fit e) (order e)) := by
    subst Q'
    exact ⟨ce, re⟩
  have admitted (e : Fin s) := admit e ((room e).cut (Q e)) (fit' e) (order' e)
    (covers e) (rooms e) (fixed e)
  obtain ⟨far, hfar, joint⟩ := respond ι reference angular carried (fun e => (admitted e).1) (fun e => (admitted e).2)
    (fun e i => (room e).ofFlagEval (seed e i)) aligned cutoffs cap taylor
  exact ⟨far, hfar, product_jointResponse D room free hRL.refines joint⟩

/-- Keeping the ordinary room of every request lets the original joint plan
serve the entire list after restriction of its free rooms, using the same
earlier admission. -/
theorem PreparedJointLaw.on_free_product (D : ProductRoom C)
    (room : ∀ e, ProductRoom (Y e).core) (free : ∀ e, (room e).free = D.free)
    (points : ∀ e, PacketRegimeWitness (room e).core)
    (ordinary : ∀ e t, t ∈ (room e).ordinary) (old : PreparedJointLaw C Y) :
    PreparedJointLaw D.core (fun e => productAtom (Y e) D (room e) (free e)) := by
  obtain ⟨P, receipts, oldPlan⟩ := old
  let P' := fun e => (room e).freeData (P e) (points e) (ordinary e)
  have receipt' (e : Fin s) : DatumReceipts (P' e) := by
    obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts e
    refine ⟨free_complexSupply (room e) (P e) (points e) (ordinary e) path,
      (room e).freeForward_startRestrictions (P e).plan _ (points e) cuts,
      (room e).freeForward_rebaseDomains (P e).plan _ (points e) rebase,
      ?_, fullForward_freeData (room e) (P e) (points e) (ordinary e) full⟩
    intro history label refined
    exact (room e).toLabelGrowth (growth history label refined)
  refine ⟨P', receipt', fun R => ?_⟩
  obtain ⟨W, Q, reserve, nonnegative, fits, order, hW, hQ, complete, respond⟩ := oldPlan R
  refine ⟨W, Q, reserve, nonnegative, fits, order, hW, hQ, complete, ?_⟩
  intro ι reference angular carried A covers rooms seed aligned cutoffs cap taylor
  obtain ⟨far, hfar, joint⟩ :=
    respond ι reference angular carried covers rooms (fun e i => (room e).ofFlagEval (seed e i)) aligned cutoffs cap taylor
  exact ⟨far, hfar, product_jointResponse D room free (R.refines_refl) joint⟩

/-- The recut law uses the retained regime on the context's room in every dimension. -/
theorem PreparedJointLaw.recut_all {U : Set (Space n)} {V : Set (Space k)}
    (context : Inside C U V) (inside : ∀ e, Inside (Y e).core U V)
    (B : PacketRegimeWitness (recut C U V context)) (old : PreparedJointLaw C Y) :
    PreparedJointLaw (recut C U V context) (fun e => recutAtom (Y e) context (inside e)) := by
  cases n with
  | zero =>
    have nonempty : V.Nonempty := ⟨_, (B.admissible 0).2⟩
    let D := productOfInside context nonempty
    let room := fun e => productOfInside (inside e) nonempty
    have ordinary (e : Fin s) (t : Space 0) : t ∈ (room e).ordinary := by
      rw [Subsingleton.elim t b]
      exact (room e).ordinary_contains
    exact PreparedJointLaw.on_free_product D room (fun _ => rfl)
      (fun e => frame_recut_regime (Y e) context (inside e) B) ordinary old
  | succ n =>
    have nonempty : V.Nonempty := ⟨_, (B.admissible 0).2⟩
    let D := productOfInside context nonempty
    let room := fun e => productOfInside (inside e) nonempty
    exact PreparedJointLaw.on_product D room (fun _ => rfl)
      (fun e => frame_recut_regime (Y e) context (inside e) B)
      (cofinal_product_cuts 0 room) old

/-- The recorded members recut to smaller rooms with a nonempty free room and a regime of the recut frame are recorded.
Source: `04-calculus.tex:223–241,623–652`. -/
theorem PreparedRecorded.recut_all {t : ℕ} {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) {U : Set (Space n)}
    {W : Set (Space k)} (context : Inside C U W) (inside : ∀ i, Inside (X i) U W) (nonempty : W.Nonempty)
    (regime : PacketRegimeWitness (recut C U W context)) :
    PreparedRecorded LaterWords (recut C U W context) (fun i => recut (X i) U W (inside i)) := by
  obtain ⟨t, Y, index, same, room, -, recuts, joint⟩ := h
  have atMember (i) : Inside (Y i).core U W :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room i)⟩
  refine ⟨t, _, index, fun i => recut_congr (same i) (atMember (index i)), fun _ => Subset.rfl,
    recuts U W context atMember nonempty ⟨regime⟩, ?_, PreparedJointLaw.recut_all context atMember regime joint⟩
  intro U' W' context' inside' nonempty' regime'
  have context₀ : Inside C U' W' := ⟨context'.1, context'.2.1, context'.2.2.1, context'.2.2.2.trans context.2.2.2⟩
  have inside₀ (e : Fin t) : Inside (Y e).core U' W' :=
    ⟨context'.1, context'.2.1, context'.2.2.1, (inside' e).2.2.2.trans (atMember e).2.2.2⟩
  exact recuts U' W' context₀ inside₀ nonempty' regime'

end Records

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
