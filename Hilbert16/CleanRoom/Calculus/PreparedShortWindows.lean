import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.CleanRoom.Calculus.SolvedFrameAnswers
/-! # Short sweep windows of reserved answers -/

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

end Hilbert16.CleanRoom.JointGrowth
