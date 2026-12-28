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
import Hilbert16.CleanRoom.ComparisonOpening
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.QuietEnd
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.Retest.PrefixSupport
/-! # The initial comparison after the thickness substitution, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–281,319–332,389–400`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem opening_comparison_sel (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {u : Space 1} {a : Space l} {t : ThicknessFloor d l I.m I.k}
    (mode : R.mode = .thickness a u t) {powers : Powers}
    (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (γ : Fin cnt → Space J.m) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates J.m (γ i))
    (budget accuracy pw : ℕ) (large : powers.availableSource ≤ pw) (one : 1 ≤ pw) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (H : StageHistory source YW BW) (V : Segment X I H.endpoint) (time : ℕ → ℕ)
      (p : CommonInputs J H.endpoint R.mode.fresh) (proj : CommonInputs J I 1)
      (fresh : Fin H.endpoint.n),
      V.retention = R.retention ∧ V.clock = R.clock ∧
      V.StoredStart ∧ (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
      R.orderedThrough V 0 ∧ R.generated H.endpoint ∧ V.quietEnd ∧
      R.pairedThroughSel fr V H.endpoint R.ambientReferenceTransverse pw order accuracy 0 ∧
      R.ThicknessEquation V.earlier (u 0) time fresh ∧
      H.endpoint.StableThrough H.endpoint (fun j => V.oldFree (fr j)) (V.hitScale R.ambientReferenceTransverse) pw ∧
      R.storedReverse V.earlier (2 * budget + 2) γ ∧
      (∀ x, proj.project (V.atStart x) = p.project x) ∧ (∀ c ∈ V.changes, ¬ c.IsNarrow) ∧
      R.comparedSel fr V (Or.inl rfl : J.Earlier J) C.earlier p proj time
        R.ambientReferenceTransverse pw budget γ := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, H, V, time, extra, perm, p, proj, retain,
    clock, reorder, stored, length, stores, changes, valid, strict, idx, hp, lower, inp,
    aligned, ⟨fresh, zero, value, equation⟩, reverseSlots, estimates⟩ :=
    R.lift_open_tracking_sel (fr := fr) calculus mode γ nonneg moderate budget (2 * budget + 2) le_rfl
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  let q : CommonInputs J H.endpoint R.mode.fresh :=
    ⟨p.ordinary, by rw [thick]; exact p.count, p.base, p.free⟩
  have keep : q.retains := fun i => (hp i).trans (congrArg (· + i.val) thick.symm)
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  have scale : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier idx
  have pos : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
      V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    rw [scale]
    exact strict.tendsto_atTop.eventually unit
  have quiet : V.quietEnd := by
    have order := reorder
    rw [mode] at order
    obtain ⟨B, _, _, hperm⟩ := order
    let xs := reverseBlock J.n (I.d + 1) I.m I.k (2 * budget + 2) ++ extra ++ [Change.select] ++
      [R.mode.withStored (I.d + 1 + (cnt + I.n))]
    let c : Change I.m I.k := .affine (Fin.append a u) (Fin.cons (u 0) a) B
    have split : V.changes = xs ++ c :: [.select, .adjust] := by
      rw [changes, hperm]
      simp only [xs, c, List.append_assoc, List.cons_append, List.nil_append]
    refine Segment.quietEnd.of_last split rfl ?_
    intro d mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [Change.instructions, Instruction.writesSlot]
  have noNarrow : ∀ c ∈ V.changes, ¬ c.IsNarrow := by
    rw [changes]
    exact Change.opening_uncut _ reorder stores
  refine ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, H, V, time, q, proj, fresh, retain, clock, stored, valid,
    orderedThrough.start (by omega : 0 < 2 * budget + 2) retain clock reorder length
      stores changes,
    generated.opening reorder stores changes, quiet,
    pairedThroughSel.start _ _ _ _ _ _ _, ⟨zero, Eventually.of_forall value, equation⟩,
    Endpoint.StableThrough.refl _ (pos.mono fun _ h => h.1), reverseSlots, inp, noNarrow,
    retain, clock, strict, idx, keep, lower, Eventually.of_forall aligned, ?_, pos,
    (estimates pw large one).1, ?_⟩
  · rw [scale]
    exact lim.comp strict.tendsto_atTop
  · exact InputsNear.opening V.earlier q proj inp _ (pos.mono fun _ h => h.1.le) _ _

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.opening_comparison_sel
