import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CarriedCenters
import Hilbert16.CleanRoom.CarriedTools
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningMap
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseCenters
import Hilbert16.CleanRoom.ReverseFixed
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessAnchored
import Hilbert16.CleanRoom.TransverseFixed
/-! # The slots of the opening without calibration

The reverse Taylor block followed by the thickness change with a constant
passive value reaches a chart whose room contains the frozen cut balls about
its anchors. The images of its anchors in the start chart keep the lower
and free inputs of the old anchors, and their transverse coordinate is of
the size of the width at the center. So for every base slot of the start
some slot of the new chart is close in `C^order` to that base slot read at
the transverse center through the coordinate map. The old anchors need not
be calibrated. Source: `05-elimination.tex:233–302,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The transverse center of a point near a base on the zero section stays
near it and keeps the free inputs. -/
theorem transverseCenter_near {n K : ℕ} {c : Space (n + 1)} (hc : c (Fin.last n) = 0)
    (y : Space ((n + 1) + K)) {r : ℝ} (hr : 0 < r)
    (hy : ∀ j, dist (y (Fin.castAdd K j)) (c j) < r) :
    (∀ j, dist (transverseCenter (Fin.castAdd K (Fin.last n)) y (Fin.castAdd K j)) (c j) < r) ∧
    ∀ i, transverseCenter (Fin.castAdd K (Fin.last n)) y (Fin.natAdd (n + 1) i) =
      y (Fin.natAdd (n + 1) i) := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [transverseCenter, Function.update_self]
      rw [hc, dist_self]
      exact hr
    | cast j =>
      have ne : Fin.castAdd K (Fin.castSucc j) ≠ Fin.castAdd K (Fin.last n) := fun h' =>
        (Fin.castSucc_lt_last j).ne (Fin.castAdd_injective _ _ h')
      simp only [transverseCenter, Function.update_of_ne ne]
      exact hy (Fin.castSucc j)
  · have ne : Fin.natAdd (n + 1) i ≠ Fin.castAdd K (Fin.last n) := by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at this
      omega
    simp only [transverseCenter, Function.update_of_ne ne]

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem opening_slots_carried (calculus : Packages.FormulaPacketClosure source)
    {X : Endpoint source} (V : Segment X H.endpoint H.endpoint)
    (valid : ∀ (j : ℕ) (c : Change M K), V.changes[j]? = some c → V.validChange j c)
    (depth : ℕ) (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint) (power : ℕ)
    (hp : 0 < power) (u : Space 1) :
    ∃ (Tag' : Type) (D' : ℕ) (Y' : Fin (D' + 1) → RealPacketField Tag' G (n + 1) (Fin.append b u))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (h : H.endpoint.Earlier H'.endpoint),
      (∃ Vo : Segment X H.endpoint H'.endpoint, Vo.retention = V.retention ∧ Vo.clock = V.clock ∧
        (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
        Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
          [(Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
            Change H.endpoint.m H.endpoint.k)]) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (s : Fin (D + 1)) (ρ : ℕ → ℝ) (pw order requested : ℕ),
        order < depth →
        requested + order ≤ depth → 1 ≤ order → 1 ≤ pw → Tendsto ρ atTop (𝓝 0) →
        (∀ᶠ a in atTop, 0 < ρ a) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        (∃ C : ℝ, ∀ᶠ a in atTop, |H.value w.formula
          (transverseCenter (Fin.castAdd K (Fin.last n)) (B.point a))| ^ power ≤ C * ρ a) →
        ∃ j : Fin (D' + 1), NearIn H'.endpoint.anchors.point
          (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
          (frozenSlice free H'.endpoint.anchors.point) order requested
          (fun _ => (Y' j).value)
          (fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
            (H.endpoint.inputAt H'.endpoint h x))) := by
  have center : (Fin.append b (0 : Space 1) : Space (n + 1)) (Fin.last n) = 0 := by
    rw [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
    rfl
  -- the reverse block on the start
  obtain ⟨Y₁, B₁, H₁, W₁, hret, hclock, validW, hch, kW, idW, -, -, -, slotsW, roomW, v, hv, regv,
    vW⟩ :=
    reverse_block_fixed (fun E => (calculus.1 E).1) V valid (n' := n) rfl depth w hw (D + 1) le_rfl
  have h₁ := W₁.earlier
  have tend₁ := (Endpoint.indexAt_strictMono h₁).tendsto_atTop
  have anchors₁ : ∀ᶠ a in atTop, B₁.point a = B.point (H.endpoint.indexAt H₁.endpoint h₁ a) := by
    filter_upwards [kW] with a ha
    exact (congrFun idW _).symm.trans ha
  -- the thickness change with a constant passive value
  obtain ⟨Tag', D', Y', B', H', S, -, -, hS, validS, lower, freeΦ, transverse, -, room, ⟨jv, stored⟩,
    carried, vanish⟩ := H₁.thickness_step_anchored calculus v regv power hp u (fun _ => u)
      tendsto_const_nhds
  have h := h₁.trans S.earlier
  have input : ∀ x, H.endpoint.inputAt H'.endpoint h x =
      H₁.endpoint.inputAt H'.endpoint S.earlier x :=
    fun x => (congrFun (Endpoint.inputAt_trans h₁ S.earlier) x).trans (congrFun idW _)
  have index : H.endpoint.indexAt H'.endpoint h =
      H.endpoint.indexAt H₁.endpoint h₁ ∘ H₁.endpoint.indexAt H'.endpoint S.earlier :=
    Endpoint.indexAt_trans h₁ S.earlier
  have tendS := (Endpoint.indexAt_strictMono S.earlier).tendsto_atTop
  have tend := (Endpoint.indexAt_strictMono h).tendsto_atTop
  have rooms : ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
      (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
      RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
      RoomIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
        (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain := by
    intro k' free ρ pw unit roomH
    have r := room free (ρ ∘ H.endpoint.indexAt H₁.endpoint h₁) pw (tend₁.eventually unit)
      (roomW free ρ pw unit roomH)
    exact (congrArg (fun g => RoomIn H'.endpoint.anchors.point (ρ ∘ g) pw
      (frozenSlice free H'.endpoint.anchors.point) H'.endpoint.field.core.realDomain)
      index).mpr r
  -- the segment of the opening
  have segment : ∃ Vo : Segment X H.endpoint H'.endpoint, Vo.retention = V.retention ∧
      Vo.clock = V.clock ∧
      (∀ (j : ℕ) (c : Change M K), Vo.changes[j]? = some c → Vo.validChange j c) ∧
      Vo.changes = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
        [(Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
          Change H.endpoint.m H.endpoint.k)] := by
    refine ⟨W₁.extend S, hret, hclock, ?_, ?_⟩
    · refine Segment.extend_valid_tail W₁ S validW fun j c hc => Or.inr ⟨?_, validS j c hc⟩
      have hc' := (congrArg (fun l => l[j]? = some c) hS).mp hc
      rcases j with _ | j
      · exact ⟨_, _, b, u, ⟨v, power, hp⟩, (Option.some.inj hc').symm⟩
      · cases hc'
    · have whole : (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) =
          reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth :=
        List.take_of_length_le (by simp [reverseBlock])
      have last : Change.cast W₁.sameFlag.symm W₁.sameFree.symm
          (Change.thickness b u ⟨v, power, hp⟩) =
          (Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ : Change H.endpoint.m H.endpoint.k) :=
        Change.thickness_congr (by first | omega | (dsimp only [StageHistory.endpoint]; omega))
          b u ⟨v, power, hp⟩ ⟨w.shift (D + 1), power, hp⟩ hv rfl
      calc (W₁.extend S).changes
          = W₁.changes ++ S.changes.map (Change.cast W₁.sameFlag.symm W₁.sameFree.symm) :=
            Segment.extend_changes W₁ S
        _ = (V.changes ++ (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1)) ++
            [Change.cast W₁.sameFlag.symm W₁.sameFree.symm (Change.thickness b u ⟨v, power, hp⟩)] :=
            congrArg₂ (· ++ ·) hch (congrArg (List.map _) hS)
        _ = V.changes ++ reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++
            [(Change.thickness b u ⟨w.shift (D + 1), power, hp⟩ :
              Change H.endpoint.m H.endpoint.k)] :=
            congrArg₂ (fun l c => V.changes ++ l ++ [c]) whole last
  refine ⟨Tag', D', Y', B', H', h, segment, rooms, ?_⟩
  intro k' free s ρ pw order requested hdepth hacc one hpw lim positive roomH scale
  have unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 :=
    positive.and (lim.eventually (ge_mem_nhds one_pos))
  have unitσ : ∀ᶠ a in atTop, 0 < (ρ ∘ H.endpoint.indexAt H'.endpoint h) a ∧
      (ρ ∘ H.endpoint.indexAt H'.endpoint h) a ≤ 1 := tend.eventually unit
  -- the images of the new anchors in the start chart
  have convq : ∀ j : Fin (n + 1), Tendsto (fun a => H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.castAdd K j)) atTop
      (𝓝 ((Fin.append b (0 : Space 1) : Space (n + 1)) j)) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [center]
      exact vanish.congr fun a => (congrFun (input _) _).symm
    | cast j =>
      have lim₁ := (tendsto_pi_nhds.mp (B₁.ordinary_converges.comp tendS)) (Fin.castSucc j)
      refine lim₁.congr' ?_
      filter_upwards [carried] with a ha
      exact ((ha.1 j).symm.trans (lower _ j).symm).trans (congrFun (input _) _).symm
  have freeq : ∀ᶠ a in atTop, ∀ l, H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.natAdd (n + 1) l) =
      B.point (H.endpoint.indexAt H'.endpoint h a) (Fin.natAdd (n + 1) l) := by
    filter_upwards [carried, tendS.eventually anchors₁] with a ha hb l
    exact (congrFun (input _) _).trans ((freeΦ _ l).trans ((ha.2.1 l).trans
      ((congrFun hb _).trans (congrArg (fun t => B.point t (Fin.natAdd (n + 1) l))
        (congrFun index a).symm))))
  -- the width at the transverse center of the images is the width at the old centers
  obtain ⟨r₀, hr₀, room₀⟩ := H₁.room_of_anchor_free (.base 0) rfl
  have ordB₁ : ∀ᶠ a in atTop, ∀ j, dist (B₁.point a (Fin.castAdd K j))
      ((Fin.append b (0 : Space 1) : Space (n + 1)) j) < r₀ :=
    Filter.eventually_all.mpr fun j =>
      Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp B₁.ordinary_converges) j) r₀ hr₀
  have widthEq : ∀ᶠ a in atTop, H₁.value v.formula (transverseCenter (Fin.castAdd K (Fin.last n))
      (H₁.endpoint.inputAt H'.endpoint S.earlier (H'.endpoint.anchors.point a))) =
      H.value w.formula (transverseCenter (Fin.castAdd K (Fin.last n))
        (B.point (H.endpoint.indexAt H'.endpoint h a))) := by
    filter_upwards [carried, tendS.eventually anchors₁, tendS.eventually room₀,
      tendS.eventually ordB₁] with a ha hb hr hord
    have e₁ : transverseCenter (Fin.castAdd K (Fin.last n))
        (H₁.endpoint.inputAt H'.endpoint S.earlier (H'.endpoint.anchors.point a)) =
        transverseCenter (Fin.castAdd K (Fin.last n))
          (B₁.point (H₁.endpoint.indexAt H'.endpoint S.earlier a)) :=
      transverseCenter_eq_of (fun j => (lower _ j).trans (ha.1 j))
        (fun i => (freeΦ _ i).trans (ha.2.1 i))
    have mem : transverseCenter (Fin.castAdd K (Fin.last n))
        (B₁.point (H₁.endpoint.indexAt H'.endpoint S.earlier a)) ∈
        ((H₁.packet (.base 0)).get rfl).core.realDomain := by
      obtain ⟨near₁, free₁⟩ := transverseCenter_near center
        (B₁.point (H₁.endpoint.indexAt H'.endpoint S.earlier a)) hr₀ hord
      exact hr _ near₁ free₁
    have e₂ := vW _ mem
    have e₃ : transverseCenter (Fin.castAdd K (Fin.last n))
        (B₁.point (H₁.endpoint.indexAt H'.endpoint S.earlier a)) =
        transverseCenter (Fin.castAdd K (Fin.last n)) (B.point (H.endpoint.indexAt H'.endpoint h a)) :=
      congrArg (transverseCenter (Fin.castAdd K (Fin.last n)))
        (hb.trans (congrArg B.point (congrFun index a).symm))
    exact ((congrArg (H₁.value v.formula) e₁).trans e₂).trans (congrArg (H.value w.formula) e₃)
  -- the transverse coordinate of the images is of the size of the scale
  have tb := H₁.carried_transverse calculus v regv power (u 0)
    (H₁.endpoint.inputAt H'.endpoint S.earlier) H'.endpoint.field.core.realDomain
    H'.endpoint.anchors.point (H₁.endpoint.indexAt H'.endpoint S.earlier) tendS
    lower freeΦ transverse (fun a => H'.endpoint.anchors.admissible a) carried vanish
  obtain ⟨C, hC⟩ := scale
  have transverseq : ∃ C' : ℝ, ∀ᶠ a in atTop, |H.endpoint.inputAt H'.endpoint h
      (H'.endpoint.anchors.point a) (Fin.castAdd K (Fin.last n))| ≤
        C' * (ρ ∘ H.endpoint.indexAt H'.endpoint h) a := by
    refine ⟨2 * |u 0| * C, ?_⟩
    filter_upwards [tb, widthEq, tend.eventually hC] with a ht hwq hc
    calc |H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a) (Fin.castAdd K (Fin.last n))|
        = |H₁.endpoint.inputAt H'.endpoint S.earlier (H'.endpoint.anchors.point a)
            (Fin.castAdd K (Fin.last n))| := congrArg (fun t => |t|) (congrFun (input _) _)
      _ ≤ 2 * |u 0| * |H.value w.formula (transverseCenter (Fin.castAdd K (Fin.last n))
            (B.point (H.endpoint.indexAt H'.endpoint h a)))| ^ power :=
          ht.trans (le_of_eq (congrArg (fun t => 2 * |u 0| * |t| ^ power) hwq))
      _ ≤ 2 * |u 0| * (C * ρ (H.endpoint.indexAt H'.endpoint h a)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 2 * |u 0| * C * (ρ ∘ H.endpoint.indexAt H'.endpoint h) a := by
          simp only [Function.comp_apply]
          ring
  -- the room about the images
  have roomq := RoomIn.carried (U := (Y 0).core.realDomain) (Y 0).core.real_domain_product
    (Y 0).core.ordinaryDomain_open (Y 0).core.ordinary_contains
    (roomH.comp tend) freeq convq (unitσ.mono fun _ h => ⟨h.1.le, h.2⟩)
  -- the reverse Taylor comparison about the images
  have near₀ := H.reverse_nearIn_at (.base s) rfl (H.positive s)
    (fun a => H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a)) convq
    (H.endpoint.indexAt H'.endpoint h) tend freeq (Fin.last n) center depth order requested
    hdepth hacc hpw (lim.comp tend) (tend.eventually positive)
    (frozenSlice free (fun a => H.endpoint.inputAt H'.endpoint h (H'.endpoint.anchors.point a)))
    (by
      obtain ⟨c₀, hc₀, ev⟩ := roomq
      refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
      show z ∈ (Y s).core.realDomain
      rw [H.slot_domain s]
      exact ha hz)
    transverseq
  -- the coordinate map has derivatives of bounded growth on the new cut balls
  have room' := rooms free ρ pw (unit.mono fun _ h => ⟨h.1.le, h.2⟩) roomH
  have slotRoom : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ a in atTop,
      ∀ z ∈ region H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
        (frozenSlice free H'.endpoint.anchors.point) c₀ a,
      z ∈ ((H'.packet (.base jv)).get rfl).core.realDomain := by
    obtain ⟨c₀, hc₀, ev⟩ := room'
    refine ⟨c₀, hc₀, ev.mono fun a ha z hz => ?_⟩
    show z ∈ (Y' jv).core.realDomain
    rw [H'.slot_domain jv]
    exact ha hz
  have hv' : GrowIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
      (frozenSlice free H'.endpoint.anchors.point) order 0 (fun _ => (Y' jv).value) :=
    H'.growIn_value (.base jv) rfl (H'.positive jv) order (lim.comp tend)
      (tend.eventually positive) _ slotRoom
  have convA : Tendsto (fun a => H'.endpoint.anchors.point a (Fin.castAdd K (Fin.last n))) atTop
      (𝓝 (Fin.append b u (Fin.last n))) :=
    tendsto_pi_nhds.mp B'.ordinary_converges (Fin.last n)
  have growΦ := growDIn_thickness_map (U := H'.endpoint.field.core.realDomain) order power
    (H₁.endpoint.inputAt H'.endpoint S.earlier) (Y' jv).value lower freeΦ
    (fun x hx => (transverse x hx).trans (congrArg
      (fun t => t ^ power * x (Fin.castAdd K (Fin.last n))) (stored x hx).symm)) room'
    H'.endpoint.field.core.realDomain_open hv' convA unitσ
  have growΨ : ∀ l, GrowDIn H'.endpoint.anchors.point (ρ ∘ H.endpoint.indexAt H'.endpoint h) pw
      (frozenSlice free H'.endpoint.anchors.point) order 0
      (fun _ x => H.endpoint.inputAt H'.endpoint h x l) := by
    intro l
    have e : (fun (_ : ℕ) x => H.endpoint.inputAt H'.endpoint h x l) =
        fun _ x => H₁.endpoint.inputAt H'.endpoint S.earlier x l :=
      funext fun _ => funext fun x => congrFun (input x) l
    rw [e]
    exact growΦ l
  -- pull the comparison back to the new anchors
  have pulled := NearIn.pullback_carried (a := H'.endpoint.anchors.point)
    (Φ := H.endpoint.inputAt H'.endpoint h) near₀ growΨ one (frozenSlice_convex _ _)
    (Eventually.of_forall fun i => frozenSlice_anchor _ _ i)
    (Eventually.of_forall fun i x hx j =>
      (congrFun (input x) _).trans ((freeΦ x _).trans ((hx j).trans
        ((freeΦ _ _).symm.trans (congrFun (input _) _).symm))))
    le_rfl unitσ
  -- the stored reverse Taylor slot on the new chart
  have hd : H₁.endpoint.d ≤ H'.endpoint.d := Endpoint.Earlier.d_le S.earlier
  dsimp only [StageHistory.endpoint] at hd
  refine ⟨⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩, ?_⟩
  exact NearIn.of_room pulled room' H'.endpoint.field.core.realDomain_open
    (f' := fun _ => (Y' ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩).value)
    (g' := fun _ x => H.value (.base s) (transverseCenter (Fin.castAdd K (Fin.last n))
      (H.endpoint.inputAt H'.endpoint h x)))
    (fun _ x hx => by
      have e₁ := Endpoint.Earlier.slot S.earlier ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint]; omega)⟩
        ⟨D + 1 + s, by first | omega | (dsimp only [StageHistory.endpoint] at *; omega)⟩ rfl x hx
      have e₂ := slotsW s.val s.isLt _ (Endpoint.Earlier.inside S.earlier x hx)
      exact (congrArg (H.value ((PacketFormula.base s).reverseTaylor (Fin.last n) depth))
        (input x)).trans (e₂.symm.trans e₁.symm))
    (fun _ x _ => rfl)
    (unitσ.mono fun _ h => h.1.le)

end StageHistory

#print axioms transverseCenter_near
#print axioms StageHistory.opening_slots_carried

end Hilbert16.CleanRoom
