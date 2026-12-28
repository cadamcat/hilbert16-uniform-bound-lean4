import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CentralRootSolvedSlot
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RestrictedFittedRoom
import Hilbert16.CleanRoom.Calculus.RestrictedSlotAtMarks
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomServing
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabelGerms
import Hilbert16.CleanRoom.Calculus.SeriesLeafCopies
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswerOn
import Hilbert16.CleanRoom.Calculus.SolvedAnswerPlansOn
import Hilbert16.CleanRoom.Calculus.SolvedAnswerSweepsOn
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBoundedRoomCompatibility
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedListOfMembers
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
import Hilbert16.CleanRoom.Calculus.SolvedMemberLaws
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedMemberReads
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRegime
import Hilbert16.CleanRoom.Calculus.SolvedReservedList
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SymbolRawsAtMarks
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawFreeRecut
import Hilbert16.CleanRoom.Tools.JointLawFreeRecutData
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutResponse
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOfListLaw
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawRecutAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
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
import Hilbert16.RequestRooms.AngularRooms
/-! # Recorded lists with reserved replies

A recorded list keeps the selected members and their prepared replies.
The admission request retains the reserve of the selected answer; the
list bounds are read on its literal working restriction.
Source: `04-calculus.tex:42–77,223–241,407–429`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Y : Fin s → FrameAtom C}

section Records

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
      ∃ answers : PreparedListAnswers V Y growth, answers.ShortWindows
  inside : ∀ e, (Y e).core.realDomain ⊆ C.realDomain
  zero_pruned : ∀ e, ZeroPrefixPruned (Y e).core

def PreparedListedLaw (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    PreparedFiniteListLaw V near order Y ∧ Nonempty (PacketRegimeWitness C) ∧ ∃ c₀ : Fin s, (Y c₀).core = C

def PreparedRecutsListed (C : PacketCore Tag F n b) (Y : Fin s → FrameAtom C) : Prop :=
  ∀ (U : Set (Space n)) (W : Set (Space k)) (context : Inside C U W) (inside : ∀ e, Inside (Y e).core U W),
    W.Nonempty → Nonempty (PacketRegimeWitness (recut C U W context)) →
      PreparedListedLaw (recut C U W context) fun e => recutAtom (Y e) context (inside e)

/-- The visible cores select occurrences of one reserved listed law,
with its literal recuts and its reserved joint law. -/
def PreparedRecorded (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧
      PreparedListedLaw C Y ∧ PreparedRecutsListed C Y ∧ PreparedJointLaw C Y

def PreparedListed (C : PacketCore Tag F n b) (X : Fin t → PacketCore Tag F n b) : Prop :=
  ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ PreparedJointLaw C Y

theorem PreparedListedLaw.of_unreserved (old : SweptListedLaw C Y) : PreparedListedLaw C Y := by
  obtain ⟨V, near, order, law, _, regime, head, growth, shape, answer, short⟩ := old
  exact ⟨V, (fun _ => near), order,
    ⟨PreparedRoomServices.of_fixed law.service, law.background_marks, law.marks, law.reads, law.coherent,
      ⟨growth, shape, ListAnswers.withPreparedReply answer, ListAnswers.ShortWindows.withPreparedReply short⟩,
      law.inside, law.zero_pruned⟩,
    regime, head⟩

theorem PreparedRecorded.law {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) :
    ∃ (u : ℕ) (Y : Fin u → FrameAtom C) (index : Fin t → Fin u),
      (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ PreparedListedLaw C Y := by
  obtain ⟨u, Y, index, same, room, listed, _, _⟩ := h
  exact ⟨u, Y, index, same, room, listed⟩

theorem PreparedRecorded.listed {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) :
    PreparedListed C X := by
  obtain ⟨u, Y, index, same, room, _, _, joint⟩ := h
  exact ⟨u, Y, index, same, room, joint⟩

theorem PreparedRecorded.select {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X)
    (index : Fin s → Fin t) : PreparedRecorded C (X ∘ index) := by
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

theorem PreparedRecorded.domain {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) (e : Fin t) :
    C.realDomain ⊆ (X e).realDomain :=
  h.listed.domain e

theorem PreparedRecorded.uniform {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) (e : Fin t) :
    UniformDatumLaw (X e) :=
  h.listed.uniform e

theorem PreparedRecorded.complex {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) (e : Fin t) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) :=
  h.listed.complex e

end Records

#print axioms ListAnswers.withPreparedReply
#print axioms jointLaw_zero
#print axioms PreparedRecorded.law
#print axioms PreparedRecorded.listed
#print axioms PreparedRecorded.select

#print axioms PreparedRecorded.complex

section Recuts

/-- The same short sweep windows certify the literal reading on a real
product recut. -/
theorem PreparedListAnswers.ShortWindows.recut {S : PreparedListAnswers V L G} (short : S.ShortWindows)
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

theorem PreparedFiniteListLaw.recut {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (law : PreparedFiniteListLaw V near order L)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedFiniteListLaw (V.recut context) near order fun e => recutAtom (L e) context (inside e) := by
  obtain ⟨growth, shape, answers, short⟩ := law.answered
  exact ⟨law.service, law.background_marks, law.marks,
    ⟨ReadsAtMarks.recut law.reads.1 context context nonempty,
      fun e => ReadsAtMarks.recut (law.reads.2 e) context (inside e) nonempty⟩,
    fun e => recutCoherence_of_allPlans (inside e) order (law.coherent e),
    ⟨growth, shape, answers.recut context inside nonempty, short.recut context inside nonempty⟩,
    fun _ => subset_rfl, fun e => law.zero_pruned e⟩

theorem PreparedListedLaw.recuts (law : PreparedListedLaw C Y) : PreparedRecutsListed C Y := by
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
      SweptListedLaw C Z ∧ JointLaw C Z) : PreparedRecorded C X := by
  obtain ⟨u, Z, index, same, room, swept, joint⟩ := old
  have listed := PreparedListedLaw.of_unreserved swept
  exact ⟨u, Z, index, same, room, listed, listed.recuts, jointLaw_zero joint⟩

end Recuts

#print axioms PreparedListAnswers.recut_reading_eq
#print axioms PreparedListAnswers.ShortWindows.recut
#print axioms PreparedListedLaw.recuts
#print axioms PreparedRecorded.of_unreserved


section JointRecut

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
theorem PreparedRecorded.recut_all {t : ℕ} {X : Fin t → PacketCore Tag F n b} (h : PreparedRecorded C X) {U : Set (Space n)}
    {W : Set (Space k)} (context : Inside C U W) (inside : ∀ i, Inside (X i) U W) (nonempty : W.Nonempty)
    (regime : PacketRegimeWitness (recut C U W context)) :
    PreparedRecorded (recut C U W context) (fun i => recut (X i) U W (inside i)) := by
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
    (law : PreparedListedLaw C Y) (joint : PreparedJointLaw C Y) :
    PreparedRecorded C (fun e => (Y e).core) :=
  ⟨s, Y, id, fun _ => rfl, room, law, law.recuts, joint⟩

end JointRecut

#print axioms PreparedJointLaw.recut_all
#print axioms PreparedRecorded.recut_all
#print axioms PreparedRecorded.of_law

section Fitted

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

/-- Changing the context core within one frame keeps each selected admission
and the literal reading of its reply. Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,95–134,223–241`. -/
def preparedListAnswers_sameFrame {D : PacketCore Tag F n b} (h : Series.SameFrame C D) {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} (S : PreparedListAnswers V L G) :
    PreparedListAnswers (h.chart V) (fun e => h.atom (L e)) G where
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
    {S : PreparedListAnswers V L G} (short : S.ShortWindows) :
    (preparedListAnswers_sameFrame h S).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference rooms carried seed lifts δ hδ :=
    (short.reply a index on ι reference rooms
      ((ServedChart.carrier_carries V).mpr (h.carries ((ServedChart.carrier_carries (h.chart V)).mp carried)))
      seed lifts δ hδ).onFrame h

/-- Rebase a selected list on one of its members, preserving its
ordered room service and the answers at their selected reserves.
Source: `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListedLaw.of_memberFrame {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (first : Fin v) (frame : Series.SameFrame C (L first).core)
    (service : PreparedRoomServices V near)
    (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (answers : PreparedListAnswers V L G) (short : answers.ShortWindows)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (marks : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas)
    (reads : ∀ e, ReadsAtMarks V.carrier V.mark (L e).core)
    (coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
      PacketCoherence (L e).core order plan)
    (regime : Nonempty (PacketRegimeWitness (L first).core))
    (rooms : ∀ e, (L e).core.realDomain ⊆ (L first).core.realDomain)
    (pruned : ∀ e, ZeroPrefixPruned (L e).core) :
    PreparedListedLaw (L first).core (fun e => frame.atom (L e)) := by
  have backgroundMarks (l : Fin m) : TerminalMarksFree ((L first).core.backgroundAtlas l) :=
    congrFun frame.backgroundAtlas l ▸ backgrounds l
  exact ⟨frame.chart V, near, order,
    ⟨service, backgroundMarks, marks, ⟨frame.readsAtMarks (reads first), fun e => frame.readsAtMarks (reads e)⟩,
      coherent, ⟨G, shape, preparedListAnswers_sameFrame frame answers,
        preparedListAnswers_sameFrame_shortWindows frame short⟩, rooms, pruned⟩, regime, first, rfl⟩

end Fitted

#print axioms preparedListAnswers_sameFrame
#print axioms preparedListAnswers_sameFrame_shortWindows
#print axioms PreparedListedLaw.of_memberFrame

section SolvedMembersLaw

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R₀.problem}
  {graph : LiftedImplicitGraph S R₀ branch}
  {K : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom K}
  {C₀ : PacketCore graph.Lift F n b} (members : SolvedMembers graph old C₀)
  (lists : Fin v → ItemDomainLists m n b) [NeZero v]
  (domain : (members.atom lists 0).core.realDomain ⊆ C₀.realDomain)

/-- A solved list over a served chart uses its first member as the
context, with the same reserved replies and ordinary service.
Source: `04-calculus.tex:34–77,223–241`. -/
theorem preparedListedLaw_of_solvedMembers
    (slot : ServedChart C₀) {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (service : PreparedRoomServices slot near)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers : PreparedListAnswers slot (members.atom lists) growth) (short : answers.ShortWindows)
    (backgrounds : ∀ l, TerminalMarksFree (C₀.backgroundAtlas l))
    (marks : ∀ e, TerminalMarksFree (members.atom lists e).core.toPacketAtlas)
    (reads : ∀ e, ReadsAtMarks slot.carrier slot.mark (members.atom lists e).core)
    (coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (members.atom lists e).core R,
      PacketCoherence (members.atom lists e).core order plan)
    (regime : Nonempty (PacketRegimeWitness (members.atom lists 0).core)) :
    PreparedListedLaw (members.atom lists 0).core
      (fun e => (members.sameFrame lists domain).atom (members.atom lists e)) :=
  PreparedListedLaw.of_memberFrame 0 (members.sameFrame lists domain) service shape answers short
    backgrounds marks reads coherent regime (fun _ => subset_rfl) (members.pruned lists)

/-- The selected solved cores are recorded by their listed and joint laws
over the frame of the first member. -/
theorem preparedRecorded_of_solvedMembers
    (law : PreparedListedLaw (members.atom lists 0).core
      (fun e => (members.sameFrame lists domain).atom (members.atom lists e)))
    (joint : PreparedJointLaw (members.atom lists 0).core
      (fun e => (members.sameFrame lists domain).atom (members.atom lists e))) :
    PreparedRecorded (members.atom lists 0).core (fun e => (members.atom lists e).core) := by
  let atoms := fun e => (members.sameFrame lists domain).atom (members.atom lists e)
  exact PreparedRecorded.of_law (Y := atoms) (fun _ => subset_rfl) law joint

end SolvedMembersLaw

#print axioms preparedListedLaw_of_solvedMembers

section NativeFitted

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (kept : KeptItems m v)

/-- The selected item-domain lists of the cut have the frame of their first member. -/
private theorem fittedCutFrame :
    Series.SameFrame (frameCutSlot H cut listed clean positive 0)
      (((frameCutMembers H cut listed clean positive tag direction).atom
        (solvedLists (frameCutMembers H cut listed clean positive tag direction) kept) 0).core) :=
  (frameCutMembers H cut listed clean positive tag direction).sameFrame
    (solvedLists (frameCutMembers H cut listed clean positive tag direction) kept) subset_rfl

/-- The selected solved atoms, stated over the actual first solved atom. -/
def fittedCutAtoms :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    Fin v → FrameAtom (members.atom lists 0).core :=
  fun e => (fittedCutFrame H cut listed clean positive tag direction kept).atom
    ((frameCutMembers H cut listed clean positive tag direction).atom
      (solvedLists (frameCutMembers H cut listed clean positive tag direction) kept) e)

/-- The solved list keeps its selected items and reserved replies on the
order-indexed rooms at the first slot. Source: `04-calculus.tex:34–77,223–241`. -/
theorem fittedCut_preparedListedLaw
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (service : PreparedRoomServices slot near)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers :
      let members := frameCutMembers H cut listed clean positive tag direction
      PreparedListAnswers slot (members.atom (solvedLists members kept)) growth)
    (short : answers.ShortWindows)
    (solved : SolvedReadsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw) :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    PreparedListedLaw (members.atom lists 0).core
      (fittedCutAtoms H cut listed clean positive tag direction kept) := by
  let members := frameCutMembers H cut listed clean positive tag direction
  let lists := solvedLists members kept
  have oldReads (e : Fin v) : ReadsAtMarks oldChart.carrier oldChart.mark (raw e).core :=
    readsAtMarks_unrestrict cut ((lawOfListedOn listed).reads.2 e)
  have readContext : ReadsAtMarks oldChart.carrier oldChart.mark S.context :=
    contextRead_of_carries (V := oldChart) context oldReads
  have read (e : Fin v) : ReadsAtMarks slot.carrier slot.mark (members.atom lists e).core :=
    members.readsAtMarks slot solved readContext
      (equationsRead_of_carries (V := oldChart) equations oldReads)
      (functionsReadAtMarks_symbolRaws oldChart readContext) oldReads
      (fun e => scalarLabels_readAt H.graph (raw e).core (clean e) (positive e)) lists e
  have backgroundMarks (l : Fin m) : TerminalMarksFree ((frameCutSlot H cut listed clean positive 0).backgroundAtlas l) :=
    labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      ((raw 0).core.backgroundAtlas l) sign H.graph true (fun _ => (raw 0).core.background_positive l) ν
  have marks : ∀ e, TerminalMarksFree (members.atom lists e).core.toPacketAtlas :=
    members.marksFree H.terminal_copies
      (fun e sign ν => scalarLabels_leaf_copies (raw e).core.toPacketAtlas sign H.graph (clean e) (positive e) ν) lists
  have coherent (e : Fin v) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (members.atom lists e).core R) :
      PacketCoherence (members.atom lists e).core order plan :=
    members.coherent_ofSheet H (fun _ _ same => same) lists e order plan
  obtain ⟨_, _, witness, _⟩ :=
    regimeAt_erased S.contextData.regime (members.atom lists 0).core
      ((frameCutRoom_spec H cut).2.2.2.2.2 S.contextData.regime)
  exact preparedListedLaw_of_solvedMembers members lists subset_rfl slot service
    shape answers short backgroundMarks marks read coherent ⟨witness⟩

/-- The record at the actual fitted output once the selected members
have their reserved joint law. Source: `04-calculus.tex:223–241,407–432`. -/
theorem fittedCut_preparedRecorded
    (law :
      let members := frameCutMembers H cut listed clean positive tag direction
      let lists := solvedLists members kept
      PreparedListedLaw (members.atom lists 0).core
        (fittedCutAtoms H cut listed clean positive tag direction kept))
    (joint :
      let members := frameCutMembers H cut listed clean positive tag direction
      let lists := solvedLists members kept
      PreparedJointLaw (members.atom lists 0).core
        (fittedCutAtoms H cut listed clean positive tag direction kept)) :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    PreparedRecorded (members.atom lists 0).core (fun e => (members.atom lists e).core) := by
  let members := frameCutMembers H cut listed clean positive tag direction
  let lists := solvedLists members kept
  exact preparedRecorded_of_solvedMembers members lists subset_rfl law joint

end NativeFitted

#print axioms fittedCutAtoms
#print axioms fittedCut_preparedListedLaw
#print axioms fittedCut_preparedRecorded


/-- Append a member to the entire list with the law of a list, recut all members to the rooms of the new member, and
expose the old selection followed by the new member. Source: `04-calculus.tex:223–241,623–652`. -/
theorem preparedRecorded_of_append_selected {t : ℕ} {X : Fin (s + 1) → PacketCore Tag F n b}
    {Z₀ : Fin t → FrameAtom (X 0)}
    (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t) (same : ∀ i, (Z₀ (index i)).core = X i)
    (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness
      (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (law : PreparedListedLaw (X 0) (Fin.snoc Z₀ out))
    (joint : PreparedJointLaw (X 0) (Fin.snoc Z₀ out)) :
    PreparedRecorded (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) := by
  let Z : Fin (t + 1) → FrameAtom (X 0) := Fin.snoc Z₀ out
  let U := out.core.ordinaryDomain
  let V := out.core.freeDomain
  have above (e : Fin t) : (Z e.castSucc).core = (Z₀ e).core :=
    congrArg FrameAtom.core (Fin.snoc_castSucc (α := fun _ => FrameAtom (X 0)) out Z₀ e)
  have last : (Z (Fin.last t)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last (α := fun _ => FrameAtom (X 0)) out Z₀)
  have own : Inside out.core U V :=
    ⟨out.core.ordinaryDomain_open, out.core.ordinary_contains, out.core.freeDomain_open,
      fun x hx => (out.core.real_domain_product x).mpr hx⟩
  have cut (i : Fin (t + 1)) : Inside (Z i).core U V := by
    induction i using Fin.lastCases with
    | last => exact last.symm ▸ own
    | cast e =>
      exact (above e).symm ▸ ⟨own.1, own.2.1, own.2.2.1, (inside 0).2.2.2.trans (rooms e)⟩
  have recutLaw := law.recuts U V (inside 0) cut ⟨_, (regime.admissible 0).2⟩ ⟨regime⟩
  have recutJoint := PreparedJointLaw.recut_all (inside 0) cut regime joint
  let visible : Fin (s + 1 + 1) → Fin (t + 1) :=
    Fin.snoc (fun e => (index e).castSucc) (Fin.last t)
  refine ⟨t + 1, _, visible, ?_, fun _ => Subset.rfl, recutLaw, recutLaw.recuts, recutJoint⟩
  intro i
  show recut (Z (visible i)).core U V (cut (visible i)) = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last (α := fun _ => PacketCore Tag F n b)]
    have hv : visible (Fin.last (s + 1)) = Fin.last t := Fin.snoc_last _ _
    generalize visible (Fin.last (s + 1)) = a at hv ⊢
    subst hv
    exact (recut_congr last (cut _)).trans (recut_self _ _)
  | cast e =>
    rw [Fin.snoc_castSucc (α := fun _ => PacketCore Tag F n b)]
    have hv : visible e.castSucc = (index e).castSucc := Fin.snoc_castSucc _ _ _
    generalize visible e.castSucc = a at hv ⊢
    subst hv
    exact recut_congr ((above (index e)).trans (same e)) (cut _)

#print axioms preparedRecorded_of_append_selected

section NativeService

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The actual first slot uses the wide chart's recorded marks and the
room selected for each finite bound at the chart's side power.
Source: `04-calculus.tex:90–109,223–241,663–694,905–1004`. -/
theorem fittedCut_preparedChartService [NeZero v]
    (H : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (cut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict cut) near₀ order₀ fun e => (raw e).core)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    (wide : ServedChart H.wideChartCore) (chart : wide.chart = H.wideChartCore)
    (marks : wide.mark = fun φ sign j => pathMark H.old S.context.firstBand φ sign j) (order : wide.order = 7)
    (low : 2 < wide.power) (high : wide.power ≤ 2 + (min 4 H.outer - 2) / 3)
    {depth : RayDepth V.chart} (frame : NativeWindowFrameClasses V.toWideChart H.old H.order H.power depth)
    (native : ∀ words, NativeWindowEquationSelections S V.toWideChart H.old H.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn V.chart near J)
    {ambient : Set (ComplexSpace n)} (ambientOpen : IsOpen ambient)
    (germ : Blueprint.complexify b ∈ ambient) :
    let slot := frameCutServedChartOfWide H cut listed clean positive wide
    SolvedReadsAtMarks H.graph V slot ∧ ∃ near, PreparedRoomServices slot near := by
  classical
  have fitted := fun bound => frameCutServedChartOfWide_servesFittedRequests H weight0 cut listed clean positive wide
    chart marks order low high frame native old bound ambientOpen germ
  choose cap near depth capPositive ambientSubset room backgrounds serve using fitted
  exact ⟨frameCutServedChartOfWide_readsAtMarks H cut listed clean positive wide chart marks, near,
    fun bound => ⟨cap bound, depth bound, capPositive bound, room bound, backgrounds bound, serve bound⟩⟩

#print axioms fittedCut_preparedChartService

end NativeService

section NativeWideService

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {V : ServedChart S.context} {X : WideSquare S V.toWideChart}
  {W : WideChart S.context} {X₀ : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The native frame classes give the actual wide solved chart, with its
path marks and identifying order fixed before the request. The ordinary
neighbourhood in the frame service may depend on the order bound.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,199–241,663–694,905–1004`. -/
theorem preparedWideServedChart_of_nativeReplies (H : SheetGraph X₀ L weight)
    (weight0 : 0 ≤ weight) {depth : RayDepth W.chart}
    (frame : NativeWindowFrameClasses W H.old H.order H.power depth)
    (native : ∀ words, NativeWindowEquationSelections S W H.old H.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn W.chart near J) :
    ∃ wide : ServedChart H.wideChartCore, wide.chart = H.wideChartCore ∧
      wide.mark = (fun φ sign j => pathMark H.old S.context.firstBand φ sign j) ∧
        wide.order = 7 ∧ wide.power = 2 + (min 4 H.outer - 2) / 3 := by
  let mark := fun φ sign j => pathMark H.old S.context.firstBand φ sign j
  let upper := 2 + (min 4 H.outer - 2) / 3
  have room : 2 < upper := by
    have outer : 2 < min 4 H.outer := lt_min (by norm_num) H.outer_large
    change 2 < 2 + (min 4 H.outer - 2) / 3
    linarith
  have serves : ServesFramePowers H.wideChartCore mark 7 upper := by
    intro power low high bound
    obtain ⟨cap, near, positive, neighbourhood, _, read⟩ :=
      H.wideChartCore_servesThroughOrders low high weight0 frame native old bound
    refine ⟨cap, positive, fun request hj ht below => ?_⟩
    obtain ⟨jets, service⟩ := read request hj ht below
    exact service.servesFrameAt neighbourhood.opened neighbourhood.contains
  have first : FirstMarks H.wideChartCore mark :=
    H.roomSlot_firstMarks H.wideSheetRoom H.wideChartCore_roomSlot
  let wide : ServedChart H.wideChartCore := {
    chart := H.wideChartCore
    background := rfl
    logarithm := rfl
    lift := fun _ _ => rfl
    level := H.level
    level_nonneg := H.level_nonneg
    region := by rw [H.wideChartCore_freeDomain]
    slow := H.wideChartCore_slow S.contextData.regime
    served := ⟨mark, 7, upper, room, serves, first⟩
    mark := mark
    order := 7
    power := upper
    room := room
    serves_at_power := serves
    first_mark := first }
  exact ⟨wide, rfl, rfl, rfl, rfl⟩

#print axioms preparedWideServedChart_of_nativeReplies

/-- The selected window frame pays the fitted chart and its comparison
on the same graph. The first slot uses the actual chart's marks and
its room at each finite bound.
Source: `04-calculus.tex:90–109,223–241,663–694,905–1004`. -/
theorem fittedCut_nativePreparedChart [NeZero v]
    (H : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
    {near₀ : Set (ComplexSpace (n + q))} {order₀ : ℕ}
    (cut : PacketRestriction S.context (raw 0).core)
    (listed : ListedOn (V.restrict cut) near₀ order₀ fun e => (raw e).core)
    (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
    {depth : RayDepth V.chart} (frame : NativeWindowFrameClasses V.toWideChart H.old H.order H.power depth)
    (native : ∀ words, NativeWindowEquationSelections S V.toWideChart H.old H.power words)
    (old : ∀ J, ∃ near : Set (ComplexSpace (n + q)), IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      WindowBackgroundsIn V.chart near J)
    {ambient : Set (ComplexSpace n)} (ambientOpen : IsOpen ambient)
    (germ : Blueprint.complexify b ∈ ambient) :
    ∃ (wide : ServedChart H.wideChartCore) (near : ℕ → Set (ComplexSpace n)),
      let slot := frameCutServedChartOfWide H cut listed clean positive wide
      WindowComparisonGraph H.graph ∧ SolvedReadsAtMarks H.graph V slot ∧ PreparedRoomServices slot near := by
  obtain ⟨wide, chart, marks, order, power⟩ :=
    preparedWideServedChart_of_nativeReplies H weight0 frame native old
  have high : wide.power ≤ 2 + (min 4 H.outer - 2) / 3 := power.le
  obtain ⟨read, near, service⟩ := fittedCut_preparedChartService H weight0 cut listed clean positive
    wide chart marks order wide.room high frame native old ambientOpen germ
  exact ⟨wide, near, H.windowComparisonGraph_of_nativeFrameClasses weight0 frame native, read, service⟩

#print axioms fittedCut_nativePreparedChart

end NativeWideService

section SolvedAnswerConstructor

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R₀ : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R₀.problem}
  {V₀ : ServedChart S.context} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {oldGrowth : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (oldAnswers : ListAnswers (V₀.restrict cut) old oldGrowth)
  {graph : LiftedImplicitGraph S R₀ B} {C₀ : PacketCore graph.Lift F n b}
  (members : SolvedMembers graph old C₀) (slot : ServedChart C₀) (branch : Space (n + k) → Space q)
  {near : Set (ComplexSpace n)} {growth : Fin v → PacketRequest m n k b → ℝ}
  (kept : KeptItems m v) [NeZero v]
  {reserve : ℝ} (nonnegative : 0 ≤ reserve)

/-- The selected solved answers are read at the literal restrictions of
their earlier carried families.
Source: `03-separation.tex:91–112,1107–1115`; `04-calculus.tex:42–77,280–313`. -/
def solvedAnswers_withReserve (opened : IsOpen near) (germ : Hilbert16.Blueprint.complexify b ∈ near)
    (estimates : SolvedEstimatesOn oldAnswers members slot branch near growth kept
      (fun _ {_ _} A => SheetPreparedAdmission A reserve) False)
    (columns : SolvedColumns oldAnswers slot branch) :
    PreparedListAnswers slot (members.atom (solvedLists members kept)) growth where
  Answer := SolvedAnswerOn oldAnswers members slot branch growth (solvedLists members kept) near kept
    (fun _ {_ _} A => SheetPreparedAdmission A reserve)
  working a := a.working
  On a E := E ⊆ a.part
  on_subset _ _ _ sub on := sub.trans on
  cuts a e on := (a.closed e (on (mem_singleton e))).cuts a.working.controls
  cuts_canonical _ _ _ _ _ := rfl
  ordinary a e on := a.ordinary e (on (mem_singleton e))
  fits a e on :=
    let fits := a.fits e (on (mem_singleton e))
    ⟨fits, solvedLists_background_fits members kept e _ _ fits, a.roomIn e (on (mem_singleton e))⟩
  initial demand := by
    obtain ⟨cap, positive, select⟩ := solved_initialOn oldAnswers members slot branch opened germ
      (fun _ {_ _} A => SheetPreparedAdmission A reserve) estimates (solvedLists members kept)
      (solvedLists_background_fits members kept) (fun _ => reserve) (fun _ => nonnegative) demand
    refine ⟨cap, positive, fun Rw same => ?_⟩
    obtain ⟨near', opened', germ', bound, W₀, _, select'⟩ := select Rw same
    refine ⟨near', opened', germ', bound, W₀, fun R' before angles => ?_⟩
    obtain ⟨a, working, on, same', later, joins, wide, jet, taylor, stable, _⟩ := select' R' before angles
    exact ⟨a, working, on, same', later, joins, wide, jet, taylor, stable⟩
  later a part demand nonempty on paidLater := by
    obtain ⟨a', on', paid, joins, fit, _⟩ := solved_laterOn oldAnswers members slot branch
      (fun _ {_ _} A => SheetPreparedAdmission A reserve) estimates a part demand reserve nonnegative nonempty on paidLater
    exact ⟨a', on', paid, joins, fit⟩
  later_bounded a part nonempty on joinless template bound :=
    solved_laterBoundedOn oldAnswers members slot branch (fun _ {_ _} A => SheetPreparedAdmission A reserve)
      estimates a part nonempty on joinless reserve nonnegative template bound
  good a := a.goodSweeps columns
  reserve _ := reserve
  reserve_nonnegative _ := nonnegative
  reply a _ index on ι reference angular carried seed lifts δ positive :=
    a.replyAtEarlierSweeps nonnegative columns index on ι
      (refines_replyReference a.working.controls nonnegative) reference angular carried seed lifts δ positive

#print axioms solvedAnswers_withReserve

end SolvedAnswerConstructor

section PreparedDatums

open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

/-- Select a common answer by lowering the named join ceilings at the
requested controls. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,494–537`. -/
theorem PreparedListAnswers.exists_answer (S : PreparedListAnswers V L G)
    (R : PacketRequest m n k b) :
    ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧
      PaysFiniteRequest R W ∧ W.retainedJoins = R.retainedJoins := by
  obtain ⟨ceiling, positive, serveAll⟩ := S.initial R
  obtain ⟨_, _, _, _, _, serve⟩ := serveAll R (PacketRequest.SameItems.refl R)
  obtain ⟨a, W, on, same, later, joins, _⟩ := serve (R.lowerAngles ceiling positive)
    (R.sameBeforeCeiling_lowerAngles ceiling positive) fun j _ => R.lowerAngles_below ceiling positive j
  exact ⟨a, W, on, same, (R.pays_lowerAngles ceiling positive).trans (pays_of_later later), joins⟩

/-- Select a common prepared answer containing the frame plan's controls.
Source: `03-separation.tex:91–112,132–172`; `04-calculus.tex:46–77,223–241,695–713`. -/
theorem PreparedListAnswers.initial_overPlan (S : PreparedListAnswers V L G)
    (context : PacketData C) (R : PacketRequest m n k b) :
    ∃ (a : S.Answer) (W : PacketRequest m n k b), S.On a univ ∧
      (∀ e, (S.working a).member e = W) ∧ PaysFiniteRequest R W ∧
      W.retainedJoins = R.retainedJoins ∧
      (context.plan R).working.Refines (W.withItems (context.plan R).working) := by
  obtain ⟨a, W, on, same, paid, joins⟩ := S.exists_answer ((context.plan R).working.withItems R)
  have fit : R.Refines ((context.plan R).working.withItems R) :=
    refines_withItems_self (S := (context.plan R).working) (context.plan R).refines
  have pays : PaysFiniteRequest R ((context.plan R).working.withItems R) :=
    ⟨fit, (context.plan R).buffer_requests, (context.plan R).safe_interval, (context.plan R).collar_window⟩
  refine ⟨a, W, on, same, pays.trans paid, joins.trans (context.availability.initial_joins R), ?_⟩
  obtain ⟨_, joined, _, _, side, epsilon, _, _, jet, taylor, backstep, small, large, _⟩ := paid.refines
  exact ⟨Subset.rfl, joined, Subset.rfl, fun _ h => h, side, epsilon, fun _ h => h, Subset.rfl, jet, taylor, backstep,
    small, large, fun _ h => h⟩

/-- The restriction of a chart to a scalar's ordinary domain carries
each of its earlier references in the original chart.
Source: `02-flags.tex:659–697`; `04-calculus.tex:46–77,223–241`. -/
theorem carries_before_onFrame (same : JointGrowth.SameFrame C Out)
    {Q : PacketRequest m n k b} (B : ControlledPacketTests F b Q ι)
    (carried : (V.carrier.onFrame same).Carries B) : V.carrier.Carries B :=
  ⟨carried.tuned, carried.side_power,
    fun i u ready => ⟨(carried.references i u ready).1.1, (carried.references i u ready).2⟩,
    carried.taylor⟩

/-- The selected datum plans yield a joint response on every admitted
earlier family. Its literal working cut and its reply use the same reserve.
Source: `03-separation.tex:78–112,1211–1254`; `04-calculus.tex:42–77,223–241,407–429`. -/
theorem PreparedListAnswers.jointLaw_of_memberDatumPlans (S : PreparedListAnswers V L G)
    (shapes : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (e₀ : Fin v)
    (datums : PreparedMemberDatumPlans S e₀) : PreparedJointLaw C L := by
  obtain ⟨D, receipts, growth, carrier, plans⟩ := datums
  refine ⟨D, receipts, fun R => ?_⟩
  obtain ⟨P⟩ := plans (normalizeRequest R)
  refine ⟨P.working, fun _ => normalizeRequest R, S.reserve P.answer, S.reserve_nonnegative P.answer,
    P.datum_fit, fun e => congrArg PacketRequest.taylorOrder (P.datum_working e),
    ((normalizeRequest_pays R).trans P.pays).onSmallerRoom P.small P.large,
    fun _ => normalizeRequest_refines R, fun _ => normalizeRequest_normal R, ?_⟩
  intro ι B angular carried
  dsimp only
  intro _covers _rooms seed lifts _cutoffs _cap _taylor
  obtain ⟨far, common, response⟩ := S.joint_in_room shapes e₀ P.on P.same P.large
    ((normalizeRequest_pays R).trans P.pays).refines B angular (carrier B (carried e₀)) seed lifts
  refine ⟨far, common, ?_⟩
  rw [show (fun e => (D e).uniform_forward_anchors.growthBound) = G from funext growth]
  exact response

#print axioms carries_before_onFrame
#print axioms PreparedListAnswers.exists_answer
#print axioms PreparedListAnswers.initial_overPlan
#print axioms PreparedListAnswers.jointLaw_of_memberDatumPlans

end PreparedDatums

section NativeFittedAnswers

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (kept : KeptItems m v)

/-- With estimates and columns at the selected old answers, the fitted
output carries the reserved listed law on its marked first-slot chart.
Source: `04-calculus.tex:42–77,223–241,280–313`. -/
theorem fittedCut_preparedListedLaw_of_estimates
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {rooms : ℕ → Set (ComplexSpace n)} (service : PreparedRoomServices slot rooms) (order : ℕ)
    (read : SolvedReadsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (oldAnswers : ListAnswers (oldChart.restrict cut) (fun e => (frameOfListedOn listed e).atom) g)
    {near : Set (ComplexSpace n)} (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (branch : Space (n + k) → Space q) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (estimates : SolvedEstimatesOn oldAnswers (frameCutMembers H cut listed clean positive tag direction)
      slot branch near growth kept (fun _ {_ _} A => SheetPreparedAdmission A reserve) False)
    (columns : SolvedColumns oldAnswers slot branch)
    (short :
      let members := frameCutMembers H cut listed clean positive tag direction
      (solvedAnswers_withReserve oldAnswers members slot branch kept nonnegative
        opened germ estimates columns).ShortWindows) :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    PreparedListedLaw (members.atom lists 0).core
      (fittedCutAtoms H cut listed clean positive tag direction kept) := by
  let members := frameCutMembers H cut listed clean positive tag direction
  let answers := solvedAnswers_withReserve oldAnswers members slot branch kept nonnegative
    opened germ estimates columns
  exact fittedCut_preparedListedLaw H cut listed clean positive tag direction kept slot service
    (order := order) estimates.shape answers short read equations context

#print axioms fittedCut_preparedListedLaw_of_estimates

/-- The selected fitted output uses one answer law both for its marked
listed data and for its joint datum plans. Each answer reads the reserve
fixed by its own finite request. Source: `04-calculus.tex:42–77,223–241,280–313`. -/
theorem fittedCut_preparedRecorded_of_answers
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {rooms : ℕ → Set (ComplexSpace n)} (service : PreparedRoomServices slot rooms) (order : ℕ)
    (read : SolvedReadsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers :
      let members := frameCutMembers H cut listed clean positive tag direction
      PreparedListAnswers slot (members.atom (solvedLists members kept)) growth)
    (short : answers.ShortWindows)
    (datums : PreparedMemberDatumPlans
      (preparedListAnswers_sameFrame (fittedCutFrame H cut listed clean positive tag direction kept) answers) 0) :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    PreparedRecorded (members.atom lists 0).core (fun e => (members.atom lists e).core) := by
  let framed := preparedListAnswers_sameFrame (fittedCutFrame H cut listed clean positive tag direction kept) answers
  have law := fittedCut_preparedListedLaw H cut listed clean positive tag direction kept slot service
    (order := order) shape answers short read equations context
  have joint := framed.jointLaw_of_memberDatumPlans shape 0 datums
  exact fittedCut_preparedRecorded H cut listed clean positive tag direction kept law joint

#print axioms fittedCut_preparedRecorded_of_answers

/-- The selected fitted atoms are recorded when their datum plans were
built over the same solved answers as their listed law.
Source: `04-calculus.tex:42–77,223–241,280–313`. -/
theorem fittedCut_preparedRecorded_of_memberDatumPlans
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {rooms : ℕ → Set (ComplexSpace n)} (service : PreparedRoomServices slot rooms) (order : ℕ)
    (read : SolvedReadsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (oldAnswers : ListAnswers (oldChart.restrict cut) (fun e => (frameOfListedOn listed e).atom) g)
    {near : Set (ComplexSpace n)} (opened : IsOpen near) (germ : Blueprint.complexify b ∈ near)
    (branch : Space (n + k) → Space q) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (estimates : SolvedEstimatesOn oldAnswers (frameCutMembers H cut listed clean positive tag direction)
      slot branch near growth kept (fun _ {_ _} A => SheetPreparedAdmission A reserve) False)
    (columns : SolvedColumns oldAnswers slot branch)
    (short :
      let members := frameCutMembers H cut listed clean positive tag direction
      (solvedAnswers_withReserve oldAnswers members slot branch kept nonnegative
        opened germ estimates columns).ShortWindows)
    (datums :
      let members := frameCutMembers H cut listed clean positive tag direction
      let answers := solvedAnswers_withReserve oldAnswers members slot branch kept nonnegative
        opened germ estimates columns
      PreparedMemberDatumPlans
        (preparedListAnswers_sameFrame (fittedCutFrame H cut listed clean positive tag direction kept) answers) 0) :
    let members := frameCutMembers H cut listed clean positive tag direction
    let lists := solvedLists members kept
    PreparedRecorded (members.atom lists 0).core (fun e => (members.atom lists e).core) := by
  let members := frameCutMembers H cut listed clean positive tag direction
  let answers := solvedAnswers_withReserve oldAnswers members slot branch kept nonnegative
    opened germ estimates columns
  exact fittedCut_preparedRecorded_of_answers H cut listed clean positive tag direction kept
    slot service order read equations context estimates.shape answers short datums

#print axioms fittedCut_preparedRecorded_of_memberDatumPlans

end NativeFittedAnswers

section CentralRootRecord

open Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Series Hilbert16.CleanRoom.Stage

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {oldChart : ServedChart S.context}
  {square : WideSquare S oldChart.toWideChart} {limit : OrdinaryImplicitLimit P} {weight : ℝ}
  (H : SheetGraph square limit weight) [NeZero v]
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {oldNear : Set (ComplexSpace (n + q))} {oldOrder : ℕ}
  (cut : PacketRestriction S.context (raw 0).core)
  (listed : ListedOn (oldChart.restrict cut) oldNear oldOrder fun e => (raw e).core)
  (clean : Fin v → Bool) (positive : ∀ e, clean e = true → (raw e).core.tree.array.IsPositive)
  (tag : H.graph.Lift) (direction : Fin (n + k)) (lists : Fin v → ItemDomainLists m n b)

/-- The selected item domains of the actual cut, with the common central
representative of the solved first band.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:905–922,998–1004`. -/
def frameCutCentralAtoms : Fin v → FrameAtom (frameCutSlot H cut listed clean positive 0) :=
  ((frameCutMembers H cut listed clean positive tag direction).withOperandRoot true).atom lists

/-- The central first-band atoms have the frame of the served first slot. -/
theorem frameCutCentralFrame :
    Series.SameFrame (frameCutSlot H cut listed clean positive 0)
      ((frameCutCentralAtoms H cut listed clean positive tag direction lists 0).core) :=
  ((frameCutMembers H cut listed clean positive tag direction).withOperandRoot true).sameFrame lists subset_rfl

local notation "atoms" => frameCutCentralAtoms H cut listed clean positive tag direction lists
local notation "frame" => frameCutCentralFrame H cut listed clean positive tag direction lists

/-- The central first-band list uses the selected chart and its finite-order
room service. The exact answers and their member datum plans determine its
record on the first solved atom.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:42–77,223–241,905–922`. -/
theorem frameCutCentral_preparedRecorded
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {near : ℕ → Set (ComplexSpace n)} {order : ℕ} (service : PreparedRoomServices slot near)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (sheets : SheetsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (answers : PreparedListAnswers slot atoms growth)
    (short : answers.ShortWindows)
    (datums : PreparedMemberDatumPlans (preparedListAnswers_sameFrame frame answers) 0) :
    PreparedRecorded (atoms 0).core (fun e => (atoms e).core) := by
  have oldReads (e : Fin v) : ReadsAtMarks oldChart.carrier oldChart.mark (raw e).core :=
    readsAtMarks_unrestrict cut ((lawOfListedOn listed).reads.2 e)
  have readContext : ReadsAtMarks oldChart.carrier oldChart.mark S.context :=
    contextRead_of_carries (V := oldChart) context oldReads
  have reads (e : Fin v) : ReadsAtMarks slot.carrier slot.mark (atoms e).core := by
    have read : ReadsAtMarks slot.carrier slot.mark (frameCutCentralRoot H cut listed clean positive e) :=
      frameCutCentralRoot_reads H cut listed clean positive sheets readContext
        (equationsRead_of_carries (V := oldChart) equations oldReads)
        (functionsReadAtMarks_symbolRaws oldChart readContext) e (oldReads e)
    intro Q ι A angular carried seed
    obtain ⟨far, common, same⟩ := read A angular carried seed
    refine ⟨far, common, fun i sign j z here ready => ?_⟩
    obtain ⟨raw, backgroundRaw, background, logarithm⟩ := same i sign j z here ready
    exact ⟨raw, backgroundRaw, background, logarithm⟩
  have backgroundMarks (l : Fin m) : TerminalMarksFree ((frameCutSlot H cut listed clean positive 0).backgroundAtlas l) :=
    labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      ((raw 0).core.backgroundAtlas l) sign H.graph true (fun _ => (raw 0).core.background_positive l) ν
  have marks (e : Fin v) : TerminalMarksFree (atoms e).core.toPacketAtlas :=
    labelAtlas_marksFree _ H.terminal_copies fun sign ν => scalarLabels_leaf_copies
      (rootCore (raw e).core).toPacketAtlas sign H.graph (clean e) (positive e) ν
  have coherent (e : Fin v) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (atoms e).core R) :
      PacketCoherence (atoms e).core order plan :=
    frameCutCentralRoot_coherent H cut listed clean positive e tag direction (lists e) order plan
  have pruned (e : Fin v) : ZeroPrefixPruned (atoms e).core :=
    ((frameCutMembers H cut listed clean positive tag direction).withOperandRoot true).pruned lists e
  obtain ⟨_, _, witness, _⟩ := regimeAt_erased S.contextData.regime (atoms 0).core
    ((frameCutRoom_spec H cut).2.2.2.2.2 S.contextData.regime)
  have law := PreparedListedLaw.of_memberFrame 0 frame service shape answers short
    backgroundMarks marks reads coherent ⟨witness⟩ (fun _ => subset_rfl) pruned
  have joint := (preparedListAnswers_sameFrame frame answers).jointLaw_of_memberDatumPlans shape 0 datums
  exact PreparedRecorded.of_law (fun _ => subset_rfl) law joint

#print axioms frameCutCentral_preparedRecorded

local notation "centralMembers" => SolvedMembers.withOperandRoot
  (frameCutMembers H cut listed clean positive tag direction) true

/-- The selected fitted answers feed the first solved atom's record using
their actual solved item domains and the same member datum plans.
Source: `03-separation.tex:91–112,142–172,187–205`;
`04-calculus.tex:42–77,223–241,905–922`. -/
theorem frameCutCentral_preparedRecorded_of_selectors
    (slot : ServedChart (frameCutSlot H cut listed clean positive 0))
    {near : ℕ → Set (ComplexSpace n)} {order : ℕ} (service : PreparedRoomServices slot near)
    {oldGrowth : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
    (oldAnswers : ListAnswers (oldChart.restrict cut) (fun e => (frameOfListedOn listed e).atom) oldGrowth)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (sheets : SheetsAtMarks H.graph oldChart slot)
    (equations : CarriesEquations P raw) (context : CarriesContext S raw)
    (kept : KeptItems m v)
    (initial : SolvedReservedList.Initial oldAnswers centralMembers slot (g := growth) kept)
    (later : SolvedReservedList.Later oldAnswers centralMembers slot (g := growth) kept)
    (laterBounded : SolvedReservedList.LaterBounded oldAnswers centralMembers slot (g := growth) kept)
    (datums : PreparedMemberDatumPlans
      (preparedListAnswers_sameFrame
        (frameCutCentralFrame H cut listed clean positive tag direction (solvedLists centralMembers kept))
        (solvedReservedList oldAnswers centralMembers slot (g := growth) kept initial later laterBounded).1) 0) :
    let domains := solvedLists centralMembers kept
    PreparedRecorded (SolvedMembers.atom centralMembers domains 0).core
      (fun e => (SolvedMembers.atom centralMembers domains e).core) := by
  let domains := solvedLists centralMembers kept
  let answers := solvedReservedList oldAnswers centralMembers slot (g := growth) kept initial later laterBounded
  exact frameCutCentral_preparedRecorded H cut listed clean positive tag direction domains
    slot (order := order) service shape sheets equations context answers.1 answers.2 datums

#print axioms frameCutCentral_preparedRecorded_of_selectors

end CentralRootRecord

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
