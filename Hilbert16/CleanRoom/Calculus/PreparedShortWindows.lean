import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawListRecut
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Short sweep windows of reserved answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

namespace ReserveDraft

/-- An answer's sweeps fit its own ordinary room and orders. Their short
windows certify columns of the literal reading of the admitted family.
Source: `02-flags.tex:852–876`; `03-separation.tex:149–172`;
`04-calculus.tex:42–64,101–127`. -/
structure PreparedListAnswers.ShortWindows (S : PreparedListAnswers V L G) : Prop where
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
    (ListAnswers.withPreparedReply S).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
    let A := reference.weaken fit rfl
    exact short.reply a index on ι A
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) seed lifts δ positive

/-- A reserved reply with empty sweeps certifies a column on any short
window in the working domain. -/
theorem PreparedListAnswers.shortWindows_of_empty (S : PreparedListAnswers V L G)
    (empty : ∀ a, S.good a = GoodSweeps.empty V.chart) : S.ShortWindows where
  fits a := by rw [empty a]; exact subset_univ _
  orders a := by rw [empty a]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  reply a _ index on ι reference angular carried seed lifts δ positive := by
    obtain ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, columns⟩ :=
      S.reply a index on ι reference angular carried seed lifts δ positive
    refine ⟨J, read, cutoff, cuts, back, grows, far, numerical, ready, ?_⟩
    intro e i t after target good
    apply columns e i t after target
    rw [empty a]
    exact ⟨by simp only [GoodSweeps.sets_empty, mem_univ],
      fun j _ _ u _ _ => by simp only [GoodSweeps.sets_empty, mem_univ]⟩

/-- Refining the admission keeps the order of the two literal readings
and the short window of the chosen working request. -/
theorem PreparedListAnswers.ShortWindows.reply_on_admission {S : PreparedListAnswers V L G}
    (short : S.ShortWindows) (a : S.Answer)
    {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    {W : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b W ι)
    (fit : (S.admission a).Refines W) (order : (S.admission a).taylorOrder = W.taylorOrder)
    (angular : B.InAngularRooms) (carried : V.carrier.Carries B) :
    let A := B.weaken ((refines_replyReference (S.working a).controls (S.reserve_nonnegative a)).trans fit) order
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) := by
  have reply := short.reply a index on ι (B.weaken fit order)
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken carried fit (fun _ => rfl))
  dsimp only at reply
  rw [family_weaken_trans B (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) fit rfl order] at reply
  exact reply

/-- Read the same selected short windows on the literal working cut of a
family admitted at a larger reserve.
Source: `04-calculus.tex:42–77,223–241,407–429`. -/
theorem PreparedListAnswers.ShortWindows.reply_at_larger_reserve {S : PreparedListAnswers V L G}
    (short : S.ShortWindows) (a : S.Answer)
    {u : ℕ} (index : Fin (u + 1) → Fin v) (on : S.On a (range index))
    {ι : Type} {larger : ℝ} (nonnegative : 0 ≤ larger) (enough : S.reserve a ≤ larger)
    (reference : ControlledPacketTests F b (replyReferenceRequest (S.working a).controls larger nonnegative) ι)
    (angular : reference.InAngularRooms) (carried : V.carrier.Carries reference) :
    let A := reference.weaken (refines_replyReference (S.working a).controls nonnegative) rfl
    ∀ (seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i)),
      (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
        ListReplyWithin ((S.working a).select index) A (fun e => L (index e))
          (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
          (fun e => G (index e)) (fun _ => (S.good a).sets δ) ((S.working a).controls.safeIntervalLength / 3) := by
  have fits : (S.admission a).Refines (replyReferenceRequest (S.working a).controls larger nonnegative) :=
    ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl,
      fun _ h => h, Subset.rfl, le_rfl, le_rfl, add_le_add_right enough _, Subset.rfl, Subset.rfl, fun _ h => h⟩
  exact short.reply_on_admission a index on reference fits rfl angular carried

#print axioms ListAnswers.ShortWindows.withPreparedReply
#print axioms PreparedListAnswers.shortWindows_of_empty
#print axioms PreparedListAnswers.ShortWindows.reply_on_admission
#print axioms PreparedListAnswers.ShortWindows.reply_at_larger_reserve

end ReserveDraft

section Transport

variable {W : ListRequest m n k v b} {ι : Type} {A : ControlledPacketTests F b W.controls ι}
  {Gd : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
  {cuts : ∀ e, WorkingCuts (L e).core (W.member e)} {width : ℝ}

/-- A product recut retains the working family, selected estimates and
short column width. -/
theorem ListReplyWithin.product (D : ProductRoom C) (room : ∀ e, ProductRoom (L e).core)
    (free : ∀ e, (room e).free = D.free)
    {seed : ∀ e i, PacketFlagEvaluation (room e).core ((A.withItems (W.items e)).test i)}
    (reply : ListReplyWithin W A L cuts (fun e i => (room e).ofFlagEval (seed e i)) G Gd width) :
    ListReplyWithin W A (fun e => productAtom (L e) D (room e) (free e))
      (fun e => (cuts e).product (room e)) seed G Gd width := by
  obtain ⟨J, lifts, cutoff, chosen, background, grows, far, common, ready, column⟩ := reply
  refine ⟨J.product D room free, lifts, cutoff, chosen, background,
    fun e Q small => (room e).toLabelGrowth (grows e Q small),
    far, common, ready, fun e i u after target good => ?_⟩
  have safe := column e i u after target good
  exact ⟨safe.growth, safe.entering, safe.background_growth, safe.background_entering⟩

/-- Moving the context within the same frame keeps the short reply. -/
theorem ListReplyWithin.onFrame {D : PacketCore Tag F n b} (frame : Series.SameFrame C D)
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    (reply : ListReplyWithin W A L cuts seed G Gd width) :
    ListReplyWithin W A (fun e => frame.atom (L e)) cuts seed G Gd width := by
  obtain ⟨J, rest⟩ := reply
  exact ⟨frame.ownEstimates J, rest⟩

end Transport

#print axioms ListReplyWithin.product
#print axioms ListReplyWithin.onFrame

end Hilbert16.CleanRoom.JointGrowth
