import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawRecutAllPlanCoherence
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OrdinaryPacketPackages.Restriction.UniformBounds
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The answers of a list over a smaller real room

A cut of the real room keeps the complex functions, the backgrounds and the scales of every scalar of a list. The
served chart of the frame is not changed. The estimates of an answer hold for the cut scalars on the same families. The
answers of the cut list are those whose ordinary boxes have their real points in the smaller ordinary room.
Source: `03-separation.tex:91–112,132–205`; `04-calculus.tex:34–77,95–158,223–241,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

open Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure (laterRequestExtension_trans)
open private restrict_numericalSourceLoss from Hilbert16.CleanRoom.Tools.JointLawAppendRecut
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-! ### Estimates -/

section Estimates

variable {K K' : PacketCore Tag F n b} {Q S S' : PacketRequest m n k b} {A : ControlledPacketTests F b Q ι}
  {E : ∀ i, PacketEvaluation K ((A.withItems S).test i)} {E' : ∀ i, PacketEvaluation K' ((A.withItems S').test i)}

/-- The factors of one scalar at a point do not read the real rooms.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–415`. -/
theorem factors_recut (D : ProductRoom K) (B : DifferentiatedPacketBounds (A.withItems S) E) {ε c cost : ℝ} {i : ι}
    {sign : Bool} {j : Fin m} {z : ℂ}
    (factors : NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData ε c i sign j z cost) :
    NumericalLossFactorsAt (D.toDifferentiatedBounds B).toUniformPacketBounds
      (D.toDifferentiatedBounds B).fixedSourceLossData ε c i sign j z cost := by
  have normJet (r : NormalizationRequest m) (hr : r ∈ S.normalizations) :
      ((D.toDifferentiatedBounds B).normalization i sign r hr).jet = (B.normalization i sign r hr).jet :=
    ProductRoom.castFormulaEvaluation_jet _ _
  obtain ⟨raw, backgroundRaw, background, normal⟩ := factors
  exact ⟨raw, backgroundRaw, background, fun r hr band word hw =>
    (congrArg (fun f => logPlusNorm (f word z)) (normJet r hr)).le.trans (normal r hr band word hw)⟩

/-- The cutoff control of bounds does not read the real rooms. -/
theorem cutoffControl_recut (D : ProductRoom K) (B : DifferentiatedPacketBounds (A.withItems S) E) {H : RateThreshold m}
    (control : CutoffFactorControl (A.withItems S) B H) :
    CutoffFactorControl (A.withItems S) (D.toDifferentiatedBounds B) H := by
  obtain ⟨κ, c, hκ, hc, cutoff⟩ := control
  exact ⟨κ, c, hκ, hc, fun i sign j z V below ready scales entering =>
    factors_recut D B (cutoff i sign j z V below ready scales entering)⟩

/-- The factors of one scalar at the sources of another one do not read the real rooms.
Source: `03-separation.tex:174–204`; `04-calculus.tex:407–429`. -/
theorem crossLoss_recut (D : ProductRoom K) (D' : ProductRoom K') (B : DifferentiatedPacketBounds (A.withItems S) E)
    (B' : DifferentiatedPacketBounds (A.withItems S') E')
    (src : PacketSourceIndex (D'.toDifferentiatedBounds B').toUniformPacketBounds) {H : RateThreshold m} {ε c w : ℝ}
    (loss : CrossLossBetween B B' (D'.ofIndex src) H ε c w) :
    CrossLossBetween (D.toDifferentiatedBounds B) (D'.toDifferentiatedBounds B') src H ε c w := by
  have act (z : ℂ) (hz : z ∈ src.active) : z ∈ (D'.ofIndex src).active := by
    rwa [← D'.ofIndex_active src]
  have join := (D'.ofIndex_joinIndex src).symm
  have normJet (r : NormalizationRequest m) (hr : r ∈ S.normalizations) :
      ((D.toDifferentiatedBounds B).normalization src.member src.sign r hr).jet =
        (B.normalization src.member src.sign r hr).jet := ProductRoom.castFormulaEvaluation_jet _ _
  refine ⟨fun none z hz ready => ?_, fun j some z hz ready => ?_⟩
  · obtain ⟨raw, backgroundRaw, background, normal⟩ := loss.1 (join.trans none) z (act z hz) ready
    exact ⟨raw, backgroundRaw, background, fun r hr band word hw =>
      (congrArg (fun f => logPlusNorm (f word z)) (normJet r hr)).le.trans (normal r hr band word hw)⟩
  · obtain ⟨normal, later, factors⟩ := loss.2 j (join.trans some) z (act z hz) ready
    exact ⟨fun r hr band word hw collar =>
        (congrArg (fun f => logPlusNorm (f word z)) (normJet r hr)).le.trans (normal r hr band word hw collar),
      fun r hr band word hw dom =>
        (congrArg (fun f => logPlusNorm (f word z)) (normJet r hr)).le.trans (later r hr band word hw dom), factors⟩

end Estimates

section List

variable {L : Fin v → FrameAtom C} {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}

/-- Joint estimates of a list are joint estimates of the list over smaller real rooms.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429,623–652`. -/
def OwnEstimates.product (J : OwnEstimates W A L) (D : ProductRoom C) (room : ∀ e, ProductRoom (L e).core)
    (free : ∀ e, (room e).free = D.free) : OwnEstimates W A fun e => productAtom (L e) D (room e) (free e) where
  evaluation e i := (room e).toEval (J.evaluation e i)
  bounds e := (room e).toDifferentiatedBounds (J.bounds e)
  threshold := J.threshold
  threshold_expressions := J.threshold_expressions
  bounds_ready := J.bounds_ready
  bounds_rates e := J.bounds_rates e
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room e src j some := J.join_room e ((room e).ofIndex src) j (((room e).ofIndex_joinIndex src).symm.trans some)
  own_losses e := by
    intro ε positive
    obtain ⟨c, H, hc, common, loss⟩ := J.own_losses e ε positive
    exact ⟨c, H, hc, common, restrict_numericalSourceLoss (room e) (J.bounds e) loss⟩
  cross_losses ε positive := by
    obtain ⟨c, H, hc, common, loss⟩ := J.cross_losses ε positive
    exact ⟨c, H, hc, common, fun e e' src =>
      crossLoss_recut (room e) (room e') (J.bounds e) (J.bounds e') src (loss e e' ((room e').ofIndex src))⟩
  cutoff_sources e src := ((room e).ofIndex_joinIndex src).trans (J.cutoff_sources e _)
  cutoff_control e := cutoffControl_recut (room e) (J.bounds e) (J.cutoff_control e)
  safe_columns i a after ready := by
    obtain ⟨u, hu, safe⟩ := J.safe_columns i a after ready
    exact ⟨u, hu, fun e => ⟨(safe e).growth, (safe e).entering, (safe e).background_growth, (safe e).background_entering⟩⟩

/-- The truncations of a scalar over a smaller real room. -/
def WorkingCuts.product {K : PacketCore Tag F n b} {R : PacketRequest m n k b} (cuts : WorkingCuts K R)
    (D : ProductRoom K) : WorkingCuts D.core R where
  truncation := cuts.truncation
  truncation_terms := cuts.truncation_terms
  child_use := cuts.child_use
  backgroundTruncation := cuts.backgroundTruncation
  backgroundTruncation_terms := cuts.backgroundTruncation_terms
  background_child_use := cuts.background_child_use

/-- A reply of a list is a reply of the list over smaller real rooms.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,623–652,1077–1087`. -/
theorem ListReply.product (D : ProductRoom C) (room : ∀ e, ProductRoom (L e).core)
    (free : ∀ e, (room e).free = D.free) {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (room e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (reply : ListReply W A L cuts (fun e i => (room e).ofFlagEval (seed e i)) G Good) :
    ListReply W A (fun e => productAtom (L e) D (room e) (free e)) (fun e => (cuts e).product (room e)) seed G Good := by
  obtain ⟨J, lift, cutoff, chosen, background, grows, far, common, ready, column⟩ := reply
  refine ⟨J.product D room free, lift, cutoff, chosen, background, fun e Q small => (room e).toLabelGrowth (grows e Q small),
    far, common, ready, fun e i u after target good => ?_⟩
  have h := column e i u after target good
  exact ⟨h.growth, h.entering, h.background_growth, h.background_entering⟩

end List

/-! ### Answers -/

/-- Every ordinary room contains one whose real points lie in a given neighbourhood of the ordinary point.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–57`. -/
theorem exists_roomInside {U : Set (Space n)} (opened : IsOpen U) (contains : b ∈ U) (O : OrdinaryRoom n b) :
    ∃ O' : OrdinaryRoom n b, O'.smaller ⊆ O.smaller ∧ O'.larger ⊆ O.larger ∧
      ∀ t : Space n, (fun j => (t j : ℂ)) ∈ O'.larger → t ∈ U := by
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened b contains
  refine ⟨ballRoom O (r / 2) (half_pos positive), inter_subset_left, inter_subset_left, fun t here => inside ?_⟩
  have near : (fun j => (t j : ℂ)) ∈ Metric.ball (fun j => (b j : ℂ)) (2 * (r / 2)) := here.2
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Metric.mem_ball, dist_pi_lt_iff positive] at near
  rw [Metric.mem_ball, dist_pi_lt_iff positive]
  intro j
  have h := near j
  rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] at h

variable {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}

set_option maxHeartbeats 1000000 in
/-- The answers of a list over a smaller real room: those whose ordinary boxes have their real points in this room.
Source: `03-separation.tex:91–112,132–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,95–158,223–241,407–429,623–652`. -/
def ListAnswers.recut (S : ListAnswers V L G) {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    ListAnswers (V.recut context) (fun e => recutAtom (L e) context (inside e)) G where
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
  later a P R some on extension := by
    obtain ⟨a', on', paid, joins, room⟩ := S.later a.1 P R some on extension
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
  reply a u index on ι A angular carried seed marks δ hδ := by
    let room (e : Fin v) : ProductRoom (L e).core := productOfInside (inside e) nonempty
    have reply := S.reply a.1 index on ι A angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) marks δ hδ
    exact reply.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl

/-- The germs of a scalar at two marks do not read the real rooms.
Source: `04-calculus.tex:90–109,223–241,623–652`. -/
theorem ReadsAtMarks.recut {K : PacketCore Tag F n b} (reads : ReadsAtMarks V.carrier V.mark K) {U : Set (Space n)}
    {X : Set (Space k)} (context : Inside C U X) (inside : Inside K U X) (nonempty : X.Nonempty) :
    ReadsAtMarks (V.recut context).carrier (V.recut context).mark (Hilbert16.CleanRoom.recut K U X inside) := by
  intro W ι A angular carried seed
  obtain ⟨far, common, read⟩ := reads A angular ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
    fun i => (productOfInside context nonempty).ofFlagEval (seed i)
  refine ⟨far, common, fun i sign j z here ready => ?_⟩
  have h := read i sign j z here ready
  exact ⟨h.raw, h.backgroundRaw, h.background, h.logarithm⟩

/-- The law of a finite list passes to a smaller real room, with the same neighbourhood and number of jets.
Source: `03-separation.tex:91–112,1107–1115,1211–1254`; `04-calculus.tex:34–77,223–241,407–429,623–652`. -/
theorem FiniteListLaw.recut {near : Set (ComplexSpace n)} {order : ℕ} (law : FiniteListLaw V near order L)
    {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X) (inside : ∀ e, Inside (L e).core U X)
    (nonempty : X.Nonempty) :
    FiniteListLaw (V.recut context) near order fun e => recutAtom (L e) context (inside e) := by
  obtain ⟨G, shape, ⟨S⟩⟩ := law.answered
  exact ⟨⟨law.service.neighbourhood, law.service.slow, law.service.rooms⟩, law.background_marks, law.marks,
    ⟨ReadsAtMarks.recut law.reads.1 context context nonempty,
      fun e => ReadsAtMarks.recut (law.reads.2 e) context (inside e) nonempty⟩,
    fun e => recutCoherence_of_allPlans (inside e) order (law.coherent e), ⟨G, shape, ⟨S.recut context inside nonempty⟩⟩,
    fun _ => subset_rfl, fun e => law.zero_pruned e⟩

namespace ReserveDraft

set_option maxHeartbeats 1000000 in
/-- Read the selected reserved answer in the smaller real room. -/
def PreparedListAnswers.recut (S : PreparedListAnswers V L G) {U : Set (Space n)} {X : Set (Space k)} (context : Inside C U X)
    (inside : ∀ e, Inside (L e).core U X) (nonempty : X.Nonempty) :
    PreparedListAnswers (V.recut context) (fun e => recutAtom (L e) context (inside e)) G where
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
  later a P R some on extension := by
    obtain ⟨a', on', paid, joins, room⟩ := S.later a.1 P R some on extension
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
  reply a u index on ι A angular carried seed marks δ hδ := by
    let room (e : Fin v) : ProductRoom (L e).core := productOfInside (inside e) nonempty
    have reply := S.reply a.1 index on ι A angular
      ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
      (fun e i => (room (index e)).ofFlagEval (seed e i)) marks δ hδ
    exact reply.product (productOfInside context nonempty) (fun e => room (index e)) fun _ => rfl
/-- At a retained answer on a smaller chart the literal reading of an
admitted family is the literal reading of the original answer. -/
theorem PreparedListAnswers.recut_reading_eq (S : PreparedListAnswers V L G)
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

#print axioms PreparedListAnswers.recut
#print axioms PreparedListAnswers.recut_reading_eq

end ReserveDraft

#print axioms OwnEstimates.product
#print axioms ListReply.product
#print axioms ListAnswers.recut
#print axioms FiniteListLaw.recut

end Hilbert16.CleanRoom.JointGrowth
