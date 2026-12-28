import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFreeRecut
import Hilbert16.CleanRoom.Tools.JointLawFreeRecutData
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutResponse
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawRecutAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedSourceRetention
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The later word premise of a reserved list -/

set_option autoImplicit false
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

set_option maxHeartbeats 1000000 in
/-- Smaller chart rooms retain the chosen answer's reserve and read the
same working tests. Source: `04-calculus.tex:42–77,223–241,623–652`. -/
def PreparedListAnswers.recut (S : PreparedListAnswers V L G LaterWords) {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedListAnswers (V.recut context) (fun e => recutAtom (L e) context (inside e)) G LaterWords where
  Answer := { a : S.Answer // ∀ e, S.On a {e} → ∀ t : Space n,
    (fun j => (t j : ℂ)) ∈ (S.working a).controls.ordinary.larger → t ∈ U }
  working a := S.working a.1
  On a := S.On a.1
  on_subset a := S.on_subset a.1
  cuts a e on := (S.cuts a.1 e on).product (productOfInside (inside e) nonempty)
  cuts_canonical a e on := S.cuts_canonical a.1 e on
  ordinary a := a.2
  fits a := S.fits a.1
  initial R := by
    obtain ⟨O, small, large, real⟩ := exists_roomInside context.1 context.2.1 R.ordinary
    obtain ⟨ceiling, positive, serveAll⟩ := S.initial (R.withRoom O)
    refine ⟨ceiling, positive, fun Rw alikeW => ?_⟩
    obtain ⟨room, opened, center, bound, W₀, serve⟩ := serveAll (Rw.withRoom O) (alikeW.withRoom O)
    refine ⟨room, opened, center, bound, W₀, fun R' words below => ?_⟩
    obtain ⟨a, W, on, same, later, joins, wide⟩ := serve (R'.withRoom O) (words.withRoom O) below
    have alike : R.SameItems R' := alikeW.trans words.sameItems
    have first : LaterRequestExtension R' (R'.withRoom O) :=
      later_withRoom R' (alike.ordinary.symm ▸ small) (alike.ordinary.symm ▸ large)
    refine ⟨⟨a, fun e _ t here => real t ((refines_iff.mp later.1).1.larger ?_)⟩, W, on, same,
      laterRequestExtension_trans first later, joins, wide⟩
    rw [← same e]
    exact here
  later a P R some on extension words := by
    obtain ⟨a', on', paid, joins, room⟩ := S.later a.1 P R some on extension words
    obtain ⟨e, he⟩ := some
    have small := (refines_iff.mp (paid e he).1.refines).1.larger
    have old := (refines_iff.mp (extension e he).1).1.larger
    exact ⟨⟨a', fun _ _ t here => a.2 e (S.on_subset a.1 _ _ (singleton_subset_iff.mpr he) on) t (old (small here))⟩,
      on', paid, joins, room⟩
  later_bounded a P some on joinless R₀ T := by
    obtain ⟨bound, serve⟩ := S.later_bounded a.1 P some on joinless R₀ T
    refine ⟨bound, fun R joinsR same jetR taylorR extension => ?_⟩
    obtain ⟨a', on', paid, joins, room, jet, taylor⟩ := serve R joinsR same jetR taylorR extension
    obtain ⟨e, he⟩ := some
    have small := (refines_iff.mp (paid e he).1.refines).1.larger
    have old := (refines_iff.mp (extension e he).1).1.larger
    exact ⟨⟨a', fun _ _ t here => a.2 e (S.on_subset a.1 _ _ (singleton_subset_iff.mpr he) on) t (old (small here))⟩,
      on', paid, joins, room, jet, taylor⟩
  good a := S.good a.1
  reserve a := S.reserve a.1
  reserve_nonnegative a := S.reserve_nonnegative a.1
  reply a u index on ι reference angular carried seed marks δ hδ := by
    let room (e : Fin v) : ProductRoom (L e).core := productOfInside (inside e) nonempty
    have result := S.reply a.1 index on ι reference angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) marks δ hδ
    exact result.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

/-- At a retained answer on a smaller chart the literal reading of an
admitted family is the literal reading of the original answer. -/
theorem PreparedListAnswers.recut_reading_eq (S : PreparedListAnswers V L G LaterWords)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty)
    (a : (S.recut context inside nonempty).Answer)
    (reference : ControlledPacketTests F b
      (replyReferenceRequest (S.working a.1).controls (S.reserve a.1) (S.reserve_nonnegative a.1)) ι) :
    reference.weaken
      (refines_replyReference ((S.recut context inside nonempty).working a).controls
        ((S.recut context inside nonempty).reserve_nonnegative a)) rfl =
    reference.weaken (refines_replyReference (S.working a.1).controls (S.reserve_nonnegative a.1)) rfl :=
  rfl

/-- The same short sweep windows certify the literal reading on a real
product recut. -/
theorem PreparedListAnswers.ShortWindows.recut {S : PreparedListAnswers V L G LaterWords} (short : S.ShortWindows)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    (S.recut context inside nonempty).ShortWindows where
  fits a := short.fits a.1
  orders a := short.orders a.1
  reply a _ index on ι reference angular carried seed marks δ positive := by
    let room (e : Fin v) : ProductRoom (L e).core := productOfInside (inside e) nonempty
    have old := short.reply a.1 index on ι reference angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) marks δ positive
    exact old.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

/-- Changing the context core within one frame keeps each selected admission
and the literal reading of its reply. Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/
def preparedListAnswers_sameFrame {D : PacketCore Tag F n b} (h : Series.SameFrame C D) {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V L G LaterWords) :
    PreparedListAnswers (h.chart V) (fun e => h.atom (L e)) G LaterWords where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply := fun a {_} index on ι reference rooms carried seed lifts δ hδ =>
    h.listReply (S.reply a index on ι reference rooms
      ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried))) seed lifts
      δ hδ)

/-- The original admitted family and the short sweep windows survive a
change of context within one frame. -/
theorem preparedListAnswers_sameFrame_shortWindows {D : PacketCore Tag F n b} (h : Series.SameFrame C D)
    {S : PreparedListAnswers V L G LaterWords} (short : S.ShortWindows) :
    (preparedListAnswers_sameFrame h S).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference rooms carried seed lifts δ hδ :=
    (short.reply a index on ι reference rooms
      ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried)))
      seed lifts δ hδ).onFrame h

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

theorem PreparedListedLaw.of_unreserved (old : SweptListedLaw C Y) : PreparedListedLaw LaterWords C Y := by
  obtain ⟨V, near, order, law, _, regime, head, growth, shape, answer, short⟩ := old
  exact ⟨V, (fun _ => near), order,
    ⟨PreparedRoomServices.of_fixed law.service, law.background_marks, law.marks, law.reads, law.coherent,
      ⟨growth, shape, ListAnswers.withPreparedReply LaterWords answer,
        ListAnswers.ShortWindows.withPreparedReply (LaterWords := LaterWords) short⟩,
      law.inside, law.zero_pruned⟩,
    regime, head⟩

theorem PreparedRecorded.law {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) :
    ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
      (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ PreparedListedLaw LaterWords C Y := by
  obtain ⟨u, Y, index, same, room, listed, _, _⟩ := h
  exact ⟨u, Y, index, same, room, listed⟩

theorem PreparedRecorded.listed {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) :
    PreparedListed C X := by
  obtain ⟨u, Y, index, same, room, _, _, joint⟩ := h
  exact ⟨u, Y, index, same, room, joint⟩

theorem PreparedRecorded.select {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X)
    (index : Fin s → Fin t) : PreparedRecorded LaterWords C (X ∘ index) := by
  obtain ⟨u, Y, before, same, room, listed, recuts, joint⟩ := h
  exact ⟨u, Y, before ∘ index, fun e => same (index e), room, listed, recuts, joint⟩


theorem PreparedListed.domain {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    C.realDomain ⊆ (X e).realDomain := by
  obtain ⟨_, Y, index, same, room, _⟩ := h
  rw [← same e]
  exact room (index e)

theorem PreparedListed.uniform {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    UniformDatumLaw (X e) := by
  obtain ⟨_, Y, index, same, _, D, receipts, _⟩ := h
  exact same e ▸ (show UniformDatumLaw (Y (index e)).core from ⟨D (index e), receipts (index e)⟩)

theorem PreparedListed.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedListed C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.uniform e
  exact ⟨datum, path, start, rebase, growth⟩

theorem PreparedRecorded.domain {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) (e : Fin t) :
    C.realDomain ⊆ (X e).realDomain :=
  h.listed.domain e

theorem PreparedRecorded.uniform {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) (e : Fin t) :
    UniformDatumLaw (X e) :=
  h.listed.uniform e

theorem PreparedRecorded.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded LaterWords C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) :=
  h.listed.complex e

theorem PreparedFiniteListLaw.recut {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (law : PreparedFiniteListLaw LaterWords V near order L)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedFiniteListLaw LaterWords (V.recut context) near order fun e => recutAtom (L e) context (inside e) := by
  obtain ⟨growth, shape, answers, short⟩ := law.answered
  exact ⟨law.service, law.background_marks, law.marks,
    ⟨ReadsAtMarks.recut law.reads.1 context context nonempty,
      fun e => ReadsAtMarks.recut (law.reads.2 e) context (inside e) nonempty⟩,
    fun e => recutCoherence_of_allPlans (inside e) order (law.coherent e),
    ⟨growth, shape, answers.recut context inside nonempty, short.recut context inside nonempty⟩,
    fun _ => subset_rfl, fun e => law.zero_pruned e⟩

theorem PreparedListedLaw.recuts (law : PreparedListedLaw LaterWords C Y) : PreparedRecutsListed LaterWords C Y := by
  intro U X context inside nonempty regime
  obtain ⟨V, near, order, finite, _, e, head⟩ := law
  have same : ∀ (K : PacketCore Tag F n b) (hK : Inside K U X), K = C →
      recut K U X hK = recut C U X context := by
    intro K hK h
    subst h
    rfl
  exact ⟨V.recut context, near, order, finite.recut context inside nonempty, regime, e, same _ (inside e) head⟩

/-- The unreserved recorded witnesses with their selected swept answers
give the reserved record at reserve zero. -/
theorem PreparedRecorded.of_unreserved {t : ℕ} {X : Fin t → PacketCore Tag F n b}
    (old : ∃ (u : ℕ) (Z : Fin u → FrameAtom C) (index : Fin t → Fin u),
      (∀ e, (Z (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Z e).core.realDomain) ∧
      SweptListedLaw C Z ∧ JointLaw C Z) : PreparedRecorded LaterWords C X := by
  obtain ⟨u, Z, index, same, room, swept, joint⟩ := old
  have listed := PreparedListedLaw.of_unreserved (LaterWords := LaterWords) swept
  exact ⟨u, Z, index, same, room, listed, listed.recuts, jointLaw_zero joint⟩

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

/-- The selected list, its reserved joint law and its room inclusions
record all of its members. -/
theorem PreparedRecorded.of_law (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (law : PreparedListedLaw LaterWords C Y) (joint : PreparedJointLaw C Y) :
    PreparedRecorded LaterWords C (fun e => (Y e).core) :=
  ⟨s, Y, id, fun _ => rfl, room, law, law.recuts, joint⟩

end Records

#print axioms ListAnswers.ShortWindows.withPreparedReply
#print axioms PreparedListAnswers.recut_reading_eq
#print axioms PreparedListAnswers.ShortWindows.recut
#print axioms preparedListAnswers_sameFrame
#print axioms preparedListAnswers_sameFrame_shortWindows

#print axioms PreparedRecorded.of_unreserved
#print axioms PreparedRecorded.select
#print axioms PreparedRecorded.recut_all
#print axioms PreparedRecorded.of_law

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
