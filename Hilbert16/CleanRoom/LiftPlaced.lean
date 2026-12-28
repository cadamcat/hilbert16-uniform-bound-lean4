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
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenMonomials
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PlaceParameter
import Hilbert16.CleanRoom.PlaceSelected
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.Retest.PrefixSupport
/-! # Opening a thickness lift at the corrected hit

After the reverse Taylor stores, the thickness substitution and the
reorder, select the transported center hit. Its ordinary and free
coordinates are the common inputs of the replay. The actual lower input
map remains the projection, and both domains contain the required balls
about the corrected points.
Source: `05-elimination.tex:233–245,254–262,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem frozenSlice_cast {n k k' k'' : ℕ} (a : ℕ → Space (n + k)) (free : Fin k' → Fin k)
    (h : k'' = k') :
    frozenSlice (fun j => free (Fin.cast h j)) a = frozenSlice free a := by
  subst h
  rfl

theorem Change.cast_select_adjust {m k m' k' : ℕ} (hm : m = m') (hk : k = k') :
    ([.select, .adjust] : List (Change m k)).map (Change.cast hm hk) = [.select, .adjust] := by
  subst hm
  subst hk
  rfl

/-- Placing a center hit leaves the first, fresh ordinary input alone. -/
theorem CommonInputs.replaceCommon_fresh {T : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
    {source : RootCertificate P A} {J W : Endpoint source}
    (p : CommonInputs J W 1) (hp : p.retains) (j : Fin W.n) (hj : j.val = 0)
    (x : Space (W.n + W.k)) (y : Space (J.n + J.k)) :
    p.replaceCommon x y (Fin.castAdd W.k j) = x (Fin.castAdd W.k j) := by
  have ne : ¬ ∃ i, selectIndex p.ordinary (Fin.cast p.free.symm) i = Fin.castAdd W.k j := by
    rintro ⟨i, hi⟩
    have e := congrArg Fin.val hi
    clear hi
    induction i using Fin.addCases with
    | left i =>
      simp only [selectIndex, Fin.addCases_left, Fin.val_castAdd] at e
      have := hp i
      omega
    | right i =>
      simp only [selectIndex, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at e
      omega
  simp only [replaceCommon, fill, dite_eq_right ne]

namespace LiftRequest

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- The first pair of charts at the selected center hits, including
the locations of the extra monomial stores in the list of changes. -/
theorem lift_open_placed (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ gi, 0 ≤ exponentOfCoordinates I.m (γ gi)) {powers : Powers} {order : ℕ}
    (moderate : R.Moderate powers order) :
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
      (∃ w : Fin I.n, w.val = J.n ∧ V.earlier.ReverseList w depth γ ∧
        ∀ᶠ i in atTop, I.inputAt HW.endpoint V.earlier (BW.point i) (Fin.castAdd I.k w) =
          I.history.value R.width.formula (I.inputAt HW.endpoint V.earlier (BW.point i)) ^ t.power *
            R.openingParameter (u 0) (time i)) ∧
      ∀ pw, powers.availableSource ≤ pw →
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice V.oldFree BW.point) (YW 0).core.realDomain ∧
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice V.oldFree BW.point) (p.project ⁻¹' J.field.core.realDomain) := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, perm, p, proj, retain,
    clock, reorder, storedStart, ⟨extra, len, stores, changes⟩, valid, strict, idx, hp, lower, inp,
    ⟨w, fresh, hw, hf, reverseSlots, equation, ueq⟩,
    aligned⟩ := R.lift_open_selected_monomials calculus mode depth γ nonneg
  have kept := V.keeps_opening (J := J) R.mode depth (I.d + 1) (I.d + 1 + (cnt + I.n)) extra perm
    (fun c hc => (stores c hc).isStore) reorder changes
  let frozen (j : Fin Y.k) := V.oldFree (Fin.cast R.center.2.1.symm j)
  have same (j : Fin Y.k) : (frozen j).val = (C.retention.free j).val := by
    simp only [frozen, Segment.oldFree, Fin.val_cast, retain]
    exact R.free_inputs j
  have freshLimit : HW.endpoint.b fresh = u 0 := by
    have conv := tendsto_pi_nhds.mp HW.endpoint.anchors.ordinary_converges fresh
    exact tendsto_nhds_unique conv (tendsto_const_nhds.congr' (ueq.mono fun _ h => h.symm))
  have ratio : Tendsto (R.openingParameter (u 0)) atTop (𝓝 (HW.endpoint.b fresh)) := by
    rw [freshLimit]
    exact R.openingParameter_limit mode
  obtain ⟨s, B', H', S, hs, plain, ch, idxS, inpS, placed, points, rooms⟩ :=
    p.place_parameter hp hf _ ratio L
      moderate.1.1 moderate.2.1 (R.reference_scale calculus).1 R.augmented.2.2.2.1 V.earlier kept
      time strict.tendsto_atTop aligned frozen same
  let p' : CommonInputs J H'.endpoint 1 := ⟨p.ordinary, p.count, p.base, p.free⟩
  have index : I.indexAt H'.endpoint (V.extend S).earlier = R.referenceIndex ∘ time ∘ s := by
    rw [Endpoint.indexAt_trans V.earlier S.earlier, idxS, show
      I.indexAt HW.endpoint V.earlier = R.referenceIndex ∘ time from funext idx]
    rfl
  refine ⟨HW.endpoint.Tag, HW.endpoint.m, HW.endpoint.k, HW.endpoint.n, HW.endpoint.d,
    HW.endpoint.F, HW.endpoint.b, HW.endpoint.slots, B', H', V.extend S, time ∘ s, extra, perm, p', proj,
    retain, clock, reorder, storedStart.extend S, len, stores, ?_, ?_, strict.comp hs, congrFun index,
    hp, lower, ?_, points, ⟨fresh, hf, placed, ?_⟩, ⟨w, hw, reverseSlots.extend S.earlier, ?_⟩, ?_⟩
  · rw [Segment.extend_changes, changes, ch, Change.cast_select_adjust]
  · refine V.extend_valid S valid fun i c hc => ?_
    have mem := List.mem_of_getElem? hc
    rw [ch] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · intro x
    rw [Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact inp x
  · intro x hx
    have ew : Fin.cast R.augmented.1.symm (Fin.last J.n) = w := Fin.ext hw.symm
    have power : R.mode.power = t.power := by rw [mode]; rfl
    rw [ew, power, Segment.atStart, Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact equation x hx
  · refine Eventually.of_forall fun i => ?_
    have eq := equation (B'.point i) (B'.admissible i)
    rw [placed] at eq
    rw [Endpoint.inputAt_trans V.earlier S.earlier, inpS]
    exact eq
  · intro pw hpw
    have result := rooms pw hpw
    have slice : frozenSlice frozen B'.point = frozenSlice V.oldFree B'.point :=
      frozenSlice_cast B'.point V.oldFree R.center.2.1.symm
    rw [slice] at result
    rw [R.selected_scale (V.extend S).earlier (time := time ∘ s) (congrFun index)]
    exact result

#print axioms CommonInputs.replaceCommon_fresh
#print axioms lift_open_placed

end LiftRequest
end Hilbert16.CleanRoom
