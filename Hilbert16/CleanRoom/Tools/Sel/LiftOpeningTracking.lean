import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpeningTracking
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OpeningWidth
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.Retest.PrefixSupport
/-! # The initial pair for chronological thickness replay, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–281,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem lift_open_tracking_sel (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) {cnt : ℕ} (γ : Fin cnt → Space J.m)
    (nonneg : ∀ gi, 0 ≤ exponentOfCoordinates J.m (γ gi)) {powers : Powers} {order : ℕ}
    (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (budget depth : ℕ) (large : 2 * budget + 2 ≤ depth) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (HW : StageHistory source YW BW) (V : Segment X I HW.endpoint) (time : ℕ → ℕ)
      (extra perm : List (Change I.m I.k))
      (p : CommonInputs J HW.endpoint 1) (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder perm ∧ V.StoredStart ∧
      extra.length = cnt + I.n ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [.select] ++
        R.mode.withStored (I.d + 1 + (cnt + I.n)) :: perm ++ [.select, .adjust] ∧
      (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      StrictMono time ∧ (∀ a, I.indexAt HW.endpoint V.earlier a = R.referenceIndex (time a)) ∧
      p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
      (∀ x, proj.project (I.inputAt HW.endpoint V.earlier x) = p.project x) ∧
      (∀ a, p.project (BW.point a) = R.hit (time a)) ∧
      (∃ fresh : Fin HW.endpoint.n, fresh.val = 0 ∧
        (∀ i, BW.point i (Fin.castAdd HW.endpoint.k fresh) = R.openingParameter (u 0) (time i)) ∧
        ∀ x ∈ HW.endpoint.field.core.realDomain,
          V.atStart x (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n))) =
            R.width.current I (V.atStart x) ^ R.mode.power * x (Fin.castAdd HW.endpoint.k fresh)) ∧
      R.storedReverse V.earlier depth γ ∧
      ∀ pw, powers.availableSource ≤ pw → 1 ≤ pw →
        SlotsTrack J.slots J.anchors YW BW p.ordinary (Fin.cast p.free.symm) (fun j => V.oldFree (fr j))
          (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) (J.indexAt D C.earlier ∘ time)
          pw budget γ ∧
        ∀ o A, R.compareAtSel fr V J HW.endpoint R.ambientReferenceTransverse pw o A := by
  obtain ⟨hm, _⟩ := R.augmented.2.2.2.1.current
  let γ' (i : Fin cnt) (j : Fin I.m) := γ i (Fin.cast hm.symm j)
  have nn (i : Fin cnt) : 0 ≤ exponentOfCoordinates I.m (γ' i) :=
    exponent_nonnegative_cast hm (γ i) (nonneg i)
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, extra, perm, p, proj,
    ret, clock, reorder, storedStart, length, stores, changes, valid, strict, idx, hp, lower, inp,
    aligned, parameter, ⟨w, hw, reads, fixed⟩, rooms⟩ :=
    R.lift_open_placed_sel (fr := fr) calculus mode depth γ' nn moderate
  refine ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, extra, perm, p, proj,
    ret, clock, reorder, storedStart, length, stores, changes, valid, strict, idx, hp, lower, inp,
    aligned, parameter, ⟨hm, w, hw, reads⟩, fun pw hpw one => ?_⟩
  have eq : R.mode.power = t.power := by rw [mode]; rfl
  rw [← eq] at fixed
  obtain ⟨room, sectionRoom⟩ := rooms pw hpw
  have slots := R.slots_of_opening calculus V.earlier p proj lower inp strict.tendsto_atTop
    idx aligned hw ((R.openingParameter_limit mode).comp strict.tendsto_atTop)
    fixed hm.symm nn reads one (fun j => V.oldFree (fr j)) room sectionRoom budget large
  have rename : (fun i j => γ' i (Fin.cast hm j)) = γ := by
    funext i j
    simp only [γ', Fin.cast_cast, Fin.cast_eq_self]
  rw [rename] at slots
  have thick : R.mode.fresh = 1 := by rw [mode]; rfl
  have nn : ∀ᶠ i in atTop, 0 ≤ (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) i := by
    rw [R.selected_scale V.earlier (time := time) idx]
    exact strict.tendsto_atTop.eventually ((R.reference_scale calculus).1.mono fun _ hi => hi.1.le)
  refine ⟨slots, fun o a => ?_⟩
  obtain ⟨old, new, q, lowerProj, keeps, ord, close⟩ :=
    R.inputsAtAnchor_opening_sel V V.earlier p proj thick hp lower inp nn V.sameFree (rooms pw hpw) o a
  have self : HW.endpoint.Earlier HW.endpoint := Or.inl rfl
  refine ⟨old, new, self, q, lowerProj, keeps, ord, ?_⟩
  have hits : V.hitAt HW.endpoint self = HW.endpoint.anchors.point := by
    funext i
    rw [Segment.hitAt, Endpoint.inputAt_refl]
    rfl
  rw [hits]
  exact close

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.lift_open_tracking_sel
