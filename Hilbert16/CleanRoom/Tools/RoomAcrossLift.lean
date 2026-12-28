import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenMonomials
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PlaceParameter
import Hilbert16.CleanRoom.PlaceSelected
import Hilbert16.CleanRoom.PlacedHitRoom
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # Power balls about corrected hits on the slice of a chosen family

The room of the lower layout across the free inputs outside a chosen family
gives, at each earlier chart, a power ball about the transported hit on the
slice where only the chosen free inputs are held; projection of the retained
slice of the lift then gives the projected room of the comparisons, as the
bounds do on the slice of the whole family.
Source: `05-elimination.tex:96–98,233–245,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The room across the free inputs outside a family supplies the domain at
each earlier chart on the slice of that family. -/
theorem Layout.prefix_hit_room_across (L : Layout C e r) (hC : C.Hits) {kF : ℕ} {fr : Fin kF → Fin Y.k}
    {ρ : ℕ → ℝ} {π : ℕ} (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hU : U.Earlier D) {a : ℕ → Space (U.n + U.k)}
    (conv : Tendsto (fun i j => a i (Fin.castAdd U.k j)) atTop (𝓝 U.b))
    (free : ∀ i j, a i (Fin.natAdd U.n j) =
      U.inputAt D hU (D.anchors.point i) (Fin.natAdd U.n j))
    {k' : ℕ} (frozen : Fin k' → Fin U.k)
    (retained : ∀ j, ∃ l, (frozen l).val = (C.oldFree (fr j)).val)
    {pw : ℕ} (hpw : π ≤ pw) :
    RoomIn a ρ pw (frozenSlice frozen a) U.field.core.realDomain := by
  obtain ⟨hk, c₂, hc₂, freeRoom⟩ := L.free_of_roomAcross hC room (unit.mono fun _ h => h.1) hU
  obtain ⟨_, flow⟩ := Endpoint.inputAt_free hU
  have coord (i : ℕ) (j : Fin D.k) :
      a i (Fin.natAdd U.n (Fin.cast hk.symm j)) = D.anchors.point i (Fin.natAdd D.n j) :=
    (free _ _).trans (flow _ j)
  obtain ⟨c₁, hc₁, ev₁⟩ := RoomIn.of_lipschitz_open (a := a)
    (pw := pw) (slice := frozenSlice frozen a)
    (fun x : Space (U.n + U.k) => fun j : Fin U.n => x (Fin.castAdd U.k j))
    (fun x y => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y _)
    U.field.core.ordinaryDomain_open U.field.core.ordinary_contains conv
    (ρ := ρ) (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, freeRoom, unit] with i h₁ h₂ hu x hx
  have hρ := pow_nonneg hu.1.le pw
  refine (U.field.core.real_domain_product _).mpr ⟨h₁ (mem_region_of_le hρ (min_le_left _ _) hx), ?_⟩
  have key := h₂ (fun j => x (Fin.natAdd U.n (Fin.cast hk.symm j))) (fun j => ?_) (fun j => ?_)
  · simpa only [Fin.cast_cast, Fin.cast_eq_self] using key
  · obtain ⟨l, hl⟩ := retained j
    have same : Fin.cast hk.symm (C.oldFree (fr j)) = frozen l := Fin.ext hl.symm
    rw [← coord i (C.oldFree (fr j)), same]
    exact hx.2 l
  · rw [← coord i j]
    calc dist (x (Fin.natAdd U.n (Fin.cast hk.symm j))) (a i (Fin.natAdd U.n (Fin.cast hk.symm j)))
        ≤ dist x (a i) := dist_le_pi_dist _ _ _
      _ < min c₁ c₂ * ρ i ^ pw := hx.1
      _ ≤ c₂ * ρ i ^ pw := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ
      _ ≤ c₂ * ρ i ^ π :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 hpw) hc₂.le

/-- Apply the room across the free inputs outside a family to the actual
transported anchors. -/
theorem Layout.transported_room_across (L : Layout C e r) (hC : C.Hits) {kF : ℕ} {fr : Fin kF → Fin Y.k}
    {ρ : ℕ → ℝ} {π : ℕ} (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hU : U.Earlier D) {k' : ℕ} (frozen : Fin k' → Fin U.k)
    (retained : ∀ j, ∃ l, (frozen l).val = (C.oldFree (fr j)).val)
    {pw : ℕ} (hpw : π ≤ pw) :
    RoomIn (U.inputAt D hU ∘ D.anchors.point) ρ pw
      (frozenSlice frozen (U.inputAt D hU ∘ D.anchors.point)) U.field.core.realDomain :=
  L.prefix_hit_room_across hC room unit hU hU.tracks_anchors.2.1 (fun _ _ => rfl) frozen retained hpw

namespace LiftRequest

variable {E : Endpoint source} {R : LiftRequest X I L} {V : Segment X I E} {ρ : ℕ → ℝ}
  {time : ℕ → ℕ} {l : ℕ}


/-- The room of the lower layout of a lift across the free inputs outside a
chosen family of the base, at a width on the lower indices and a power. -/
class LowerRoomAcross (R : LiftRequest X I L) {kF : ℕ} (fr : Fin kF → Fin X.k) (w : ℕ → ℝ) (π : ℕ) :
    Prop where
  room : L.RoomAcross (fun j => Fin.cast R.center.2.1 (fr j)) w π

/-- The projected room of the comparisons on the slice of a chosen family,
from the room of the lower layout across the free inputs outside it. -/
theorem projected_room_across (hits : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {π pw : ℕ}
    (room : L.RoomAcross (fun j => Fin.cast R.center.2.1 (fr j)) (ρ ∘ R.referenceIndex) π)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (large : π ≤ pw)
    (retain : V.retention = R.retention)
    (ht : Tendsto time atTop atTop)
    (clock : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (p : CommonInputs U E l) (after : U.Earlier D)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) =
      U.inputAt D after (D.anchors.point (time i))) :
    RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point)
      (select p.ordinary (Fin.cast p.free.symm) ⁻¹' U.field.core.realDomain) := by
  let free (j : Fin kF) := Fin.cast p.free (V.oldFree (fr j))
  have old (j : Fin kF) : ∃ i, (free i).val = (C.oldFree (Fin.cast R.center.2.1 (fr j))).val := by
    refine ⟨j, ?_⟩
    have e := R.free_inputs (Fin.cast R.center.2.1 (fr j))
    simp only [Fin.cast_cast, Fin.cast_eq_self] at e
    simp only [free, Fin.val_cast, Segment.oldFree, retain]
    exact e
  have room' := L.transported_room_across hits room unit after free old large
  have clockEq : V.hitScale ρ = (ρ ∘ R.referenceIndex) ∘ time :=
    funext fun i => congrArg ρ (clock i)
  rw [clockEq, ← show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm))
    from funext p.project_eq_select]
  refine p.roomIn_project time ht room' aligned ?_ (unit.mono fun _ h => ⟨h.1.le, h.2⟩)
  filter_upwards [aligned] with i hi x hx
  exact p.project_frozenSlice (fun j => V.oldFree (fr j)) free (fun _ => rfl)
    (a' := U.inputAt D after ∘ D.anchors.point) (i' := time i) hi hx

end LiftRequest

namespace CommonInputs

variable {W : Endpoint source} (p : CommonInputs J W 1) {j : Fin W.n}

/-- Placing the thickness parameter keeps the rooms of the slice of a chosen
family, from the room of the lower layout across the others. -/
theorem place_parameter_sel (retained : p.retains) (fresh : j.val = 0)
    (u : ℕ → ℝ) (limit : Tendsto u atTop (𝓝 (W.b j)))
    (L : Layout C e r) (hC : C.Hits) {kF : ℕ} {fr : Fin kF → Fin Y.k}
    {ρ : ℕ → ℝ} {π : ℕ} (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hIJ : I.Earlier J) (hIW : I.Earlier W) (kept : I.KeepsFreeDomain W)
    (time : ℕ → ℕ) (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, p.project (W.anchors.point i) =
      J.anchors.point (J.indexAt D C.earlier (time i)))
    (frozen : Fin kF → Fin W.k) (same : ∀ l, (frozen l).val = (C.retention.free (fr l)).val) :
    ∃ (s : ℕ → ℕ) (B' : PacketRegimeWitness W.field.core) (H' : StageHistory source W.slots B')
      (S : Segment W W H'.endpoint),
      StrictMono s ∧ (S.retention = Retention.identity W ∧ S.clock = id) ∧ S.changes = [.select, .adjust] ∧
      W.indexAt H'.endpoint S.earlier = s ∧ W.inputAt H'.endpoint S.earlier = id ∧
      (∀ a, B'.point a (Fin.castAdd W.k j) = u (time (s a))) ∧
      (∀ a, p.project (B'.point a) = J.inputAt D C.earlier (D.anchors.point (time (s a)))) ∧
      ∀ pw, π ≤ pw →
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point) W.field.core.realDomain ∧
        RoomIn B'.point (ρ ∘ time ∘ s) pw (frozenSlice frozen B'.point)
          (p.project ⁻¹' J.field.core.realDomain) := by
  let z := p.placedHit C.earlier time
  let y (i : ℕ) := withParameter (W := W) (z i) j (u (time i))
  have tr : Tracks W.anchors.point W.b y id :=
    parameter_tracks (p.placedHit_tracks C.earlier time ht aligned) (limit.comp ht)
  have projectY (i : ℕ) : p.project (y i) = J.inputAt D C.earlier (D.anchors.point (time i)) :=
    (p.project_parameter retained fresh _ _).trans (p.project_replaceCommon _ _)
  have fixed : ∀ᶠ i in atTop, ∀ l, y i (Fin.natAdd W.n (W.oldFree l)) =
      W.anchors.point i (Fin.natAdd W.n (W.oldFree l)) := by
    filter_upwards [p.placedHit_fixed C.earlier time hIJ hIW aligned] with i hi l
    exact (withParameter_free (W := W) (j := j) _ _ _).trans (hi l)
  have rooms (pw : ℕ) (hpw : π ≤ pw) :
      RoomIn y (ρ ∘ time) pw (frozenSlice frozen y) W.field.core.realDomain ∧
      RoomIn y (ρ ∘ time) pw (frozenSlice frozen y) (p.project ⁻¹' J.field.core.realDomain) := by
    have base := L.transported_room_across hC room unit C.earlier (fun l => C.retention.free (fr l))
      (fun l => ⟨l, by simp [Segment.oldFree]⟩) hpw
    have nonneg := unit.mono fun _ h => And.intro h.1.le h.2
    have pulled := p.roomIn_project (slice := frozenSlice frozen y) time ht base
      (Eventually.of_forall projectY)
      (Eventually.of_forall fun i _ hy => p.project_frozenSlice _ _ same (projectY i) hy) nonneg
    exact ⟨p.room_of_project hIJ kept tr pulled (ht.eventually nonneg), pulled⟩
  have inside := (rooms π le_rfl).1.centers (frozenSlice_anchor _ _)
    (ht.eventually (unit.mono fun _ h => h.1))
  obtain ⟨s, B', H', S, hs, eq, plain, ch, idx, inp⟩ :=
    W.history.select_adjustment tr inside fixed
  refine ⟨s, B', H', S, hs, plain, ch, idx, inp, ?_, ?_, ?_⟩
  · intro a
    simp only [eq, Function.comp_apply, y, withParameter, Function.update_self]
  · intro a
    rw [eq]
    exact projectY _
  · intro pw hpw
    rw [eq]
    obtain ⟨rW, rJ⟩ := rooms pw hpw
    exact ⟨rW.comp hs.tendsto_atTop, rJ.comp hs.tendsto_atTop⟩

end CommonInputs

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- The first pair of charts at the selected center hits, including
the locations of the extra monomial stores in the list of changes. -/
theorem lift_open_placed_sel (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ gi, 0 ≤ exponentOfCoordinates I.m (γ gi)) {powers : Powers} {order : ℕ}
    (moderate : R.Moderate powers order) {kF : ℕ} {fr : Fin kF → Fin X.k}
    [room : R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] :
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
          (frozenSlice (fun j => V.oldFree (fr j)) BW.point) (YW 0).core.realDomain ∧
        RoomIn BW.point (R.ambientReferenceTransverse ∘ I.indexAt HW.endpoint V.earlier) pw
          (frozenSlice (fun j => V.oldFree (fr j)) BW.point) (p.project ⁻¹' J.field.core.realDomain) := by
  obtain ⟨TW, mW, kW, nW, dW, FW, bW, YW, BW, HW, V, time, perm, p, proj, retain,
    clock, reorder, storedStart, ⟨extra, len, stores, changes⟩, valid, strict, idx, hp, lower, inp,
    ⟨w, fresh, hw, hf, reverseSlots, equation, ueq⟩,
    aligned⟩ := R.lift_open_selected_monomials calculus mode depth γ nonneg
  have kept := V.keeps_opening (J := J) R.mode depth (I.d + 1) (I.d + 1 + (cnt + I.n)) extra perm
    (fun c hc => (stores c hc).isStore) reorder changes
  let frozen (j : Fin kF) := V.oldFree (fr j)
  have same (j : Fin kF) : (frozen j).val = (C.retention.free (Fin.cast R.center.2.1 (fr j))).val := by
    have e := R.free_inputs (Fin.cast R.center.2.1 (fr j))
    simp only [Fin.cast_cast, Fin.cast_eq_self] at e
    simp only [frozen, Segment.oldFree, Fin.val_cast, retain]
    exact e
  have freshLimit : HW.endpoint.b fresh = u 0 := by
    have conv := tendsto_pi_nhds.mp HW.endpoint.anchors.ordinary_converges fresh
    exact tendsto_nhds_unique conv (tendsto_const_nhds.congr' (ueq.mono fun _ h => h.symm))
  have ratio : Tendsto (R.openingParameter (u 0)) atTop (𝓝 (HW.endpoint.b fresh)) := by
    rw [freshLimit]
    exact R.openingParameter_limit mode
  obtain ⟨s, B', H', S, hs, plain, ch, idxS, inpS, placed, points, rooms⟩ :=
    p.place_parameter_sel hp hf _ ratio L
      moderate.1.1 room.room (R.reference_scale calculus).1 R.augmented.2.2.2.1 V.earlier kept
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
    rw [R.selected_scale (V.extend S).earlier (time := time ∘ s) (congrFun index)]
    exact result

end LiftRequest

#print axioms Layout.prefix_hit_room_across
#print axioms Layout.transported_room_across
#print axioms LiftRequest.projected_room_across
#print axioms CommonInputs.place_parameter_sel
#print axioms LiftRequest.lift_open_placed_sel

end Hilbert16.CleanRoom
