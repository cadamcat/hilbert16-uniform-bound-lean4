import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OpeningWidth
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionComparison
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonOpening
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The initial comparison for the signed promotion, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–281,319–332,354–372,389–400`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 1500000 in

theorem promotion_comparison_sel (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) {powers : Powers}
    (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (γ : Fin cnt → Space J.m) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates J.m (γ i))
    (budget accuracy pw : ℕ) (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (H : StageHistory source YW BW) (V : Segment X I H.endpoint) (time : ℕ → ℕ)
      (p : CommonInputs J H.endpoint R.mode.fresh) (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧
      V.StoredStart ∧ (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
      R.orderedThrough V 0 ∧ R.generated H.endpoint ∧
      R.pairedThroughSel fr V H.endpoint R.ambientReferenceTransverse pw order accuracy 0 ∧
      R.PromotionEquation V.earlier q.sign ∧
      H.endpoint.StableThrough H.endpoint (fun j => V.oldFree (fr j)) (V.hitScale R.ambientReferenceTransverse) pw ∧
      R.storedReverse V.earlier (2 * budget + 2) γ ∧
      (∀ x, proj.project (V.atStart x) = p.project x) ∧ (∀ c ∈ V.changes, ¬ c.IsNarrow) ∧
      R.comparedSel fr V (Or.inl rfl : J.Earlier J) C.earlier p proj time
        R.ambientReferenceTransverse pw budget γ := by
  obtain ⟨hm, _⟩ := R.augmented.2.2.2.1.current
  let γ' (i : Fin cnt) (j : Fin I.m) := γ i (Fin.cast hm.symm j)
  have nn (i : Fin cnt) : 0 ≤ exponentOfCoordinates I.m (γ' i) :=
    exponent_nonnegative_cast hm (γ i) (nonneg i)
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, H, V, time, extra, p, proj, retain,
    clock, reorder, stored, length, stores, changes, valid, strict, idx, hp, lower, inp,
    ⟨w, hw, rev⟩, equation, aligned, rooms⟩ :=
    R.promotion_placed_sel (fr := fr) calculus mode (2 * budget + 2) γ' nn moderate
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  have scale : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier idx
  have pos : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
      V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    rw [scale]
    exact strict.tendsto_atTop.eventually unit
  have fixed : ∀ᶠ i in atTop, V.atStart (BW.point i) (Fin.castAdd I.k w) =
      R.width.current I (V.atStart (BW.point i)) ^ R.mode.power * lateralSign q.sign := by
    have read : Fin.castAdd I.k w = R.augmented.transverseIndex := Fin.ext hw
    rw [read]
    exact Eventually.of_forall fun i => equation _ (BW.admissible i)
  obtain ⟨room, sectionRoom⟩ := rooms pw large
  have slots := R.slots_of_opening calculus V.earlier p proj lower inp strict.tendsto_atTop
    idx aligned hw (param := fun _ => lateralSign q.sign) (u := lateralSign q.sign)
    tendsto_const_nhds fixed hm.symm nn rev one (fun j => V.oldFree (fr j)) room sectionRoom budget le_rfl
  have rename : (fun i j => γ' i (Fin.cast hm j)) = γ := by
    funext i j
    simp only [γ', Fin.cast_cast, Fin.cast_eq_self]
  rw [rename] at slots
  have noNarrow : ∀ c ∈ V.changes, ¬ c.IsNarrow := by
    rw [changes]
    exact Change.opening_uncut _ reorder stores
  refine ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, H, V, time, p, proj, retain, clock, stored, valid,
    orderedThrough.start (by omega : 0 < 2 * budget + 2) retain clock reorder length
      stores changes,
    generated.opening reorder stores changes,
    pairedThroughSel.start _ _ _ _ _ _ _, equation,
    Endpoint.StableThrough.refl _ (pos.mono fun _ h => h.1), ⟨hm, w, hw, rev⟩, inp, noNarrow,
    retain, clock, strict, idx, hp, lower, Eventually.of_forall aligned, ?_, pos, slots, ?_⟩
  · rw [scale]
    exact lim.comp strict.tendsto_atTop
  · exact InputsNear.opening V.earlier p proj inp _ (pos.mono fun _ h => h.1.le) _ _

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.promotion_comparison_sel
