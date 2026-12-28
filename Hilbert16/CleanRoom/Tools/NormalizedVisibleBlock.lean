import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.FrontNormalizedCopy
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PaddedVisibleBlock
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.ReplayedCenterBounds
import Hilbert16.CleanRoom.Tools.ReplayedCenterScale
import Hilbert16.CleanRoom.Tools.ReplayedMeasuredCenterAt
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SectionResponse
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleMeasuredCenter
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The normalized block of a visible response

A visible response on a closed start, with its scalings read as their widths, is
read again on the normalized start whose tail after the section of the parent
holds selections only, with the cuts of the old tail as its first changes. The
normalized calculation keeps a regular layout with the old records, the stored
records, the bounds at every order in the size of the distinguished scalar along
its own clock, the charges, and the unit of the scalar at the end; its start is
closed without quiet stores, ends with a section followed by selections and
pairs the parents before the center sections, and its hits are a selection of the
old hits. Any such block, padded with a selection before each correction, is a
block for the replay.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–98,233–262,383–401,627–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

private def isScaling {m k : ℕ} : Change m k → Prop
  | .scaling .. => True
  | _ => False

private theorem not_isScaling_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k)
    (h : ¬ isScaling c) : ¬ isScaling (Change.cast hm hk c) := by
  subst hm hk
  exact h

private theorem val_of_slot_heq {a b c : ℕ} (h : b = c) (f : Fin a ↪o Fin b) (g : Fin a ↪o Fin c)
    (hfg : HEq f g) (i : Fin a) : (f i).val = (g i).val := by
  subst h
  obtain rfl := eq_of_heq hfg
  rfl

variable {X J E J' E' : Endpoint source}

/-- The distinguished output of a calculation read again is the old output. -/
theorem QuietCopy.outputSlot_heq {C : Segment X J E} {D : Segment X J' E'} {t : ℕ → ℕ}
    (q : C.QuietCopy D id t) (i : Fin (X.d+1)) (hC : X.d ≤ E.d) (hD : X.d ≤ E'.d) :
    HEq (D.outputSlot i hD) (C.outputSlot i hC) := by
  have hE : E'.d = E.d := by
    obtain ⟨_, _, rfl, _, _, _⟩ := q.final
    rfl
  rw [Fin.heq_ext_iff (by rw [hE])]
  simp only [Segment.outputSlot, Fin.coe_castLE]
  exact val_of_slot_heq (congrArg (· + 1) q.hd) _ _ q.slot i

variable {W Z I V : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The normalized block of a visible response with its scalings read as their
widths. -/
theorem normalized_visible_block (S : Segment Z I E) {r : ℕ} {L : Layout S 0 r} (i : Fin (Z.d+1))
    (resp : S.VisibleResponse i L)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (U K I₂ E₂ : Endpoint source) (_ : SectionOf U K) (C : Segment Z I₂ E₂) (w : ℕ → ℕ)
      (L₂ : Layout C 0 r) (reg₂ : L₂.Regular),
      HEq L₂.records L.records ∧ C.StoresRecords ∧ C.retention.Closed C.clock ∧
      C.retention.NoQuietStores ∧ C.retention.SectionParents C.clock ∧
      I₂.instructions = K.instructions ++ Instruction.select :: tail ∧ Z.d = I₂.d ∧
      (∀ order : ℕ, ∃ powers : Powers,
        L₂.Bounds (C.hitScale (fun a => min 1 |Z.samples i (C.clock a)|)) order powers none) ∧
      C.chargesAtHits (fun a => min 1 |Z.samples i (C.clock a)|) ∧
      E₂.UnitAt (C.outputSlot i reg₂.1.slots) ∧ StrictMono w ∧ C.index = S.index ∘ w ∧
      C.KeepsRoom (fun a => min 1 |Z.samples i (C.clock a)|) ∧
      (S.ReferenceAligned → C.ReferenceAligned) := by
  set σ : ℕ → ℝ := fun a => min 1 |Z.samples i (S.clock a)| with hσ
  have regT : L.asThickness.Regular := L.asThickness_regular resp.regular
  obtain ⟨U, K, I₂, E₂, sec, rest, C, w, q, closedC, quietC, parentsC, instrI, dZ, indexC, _,
    _, stages, named, alignedC⟩ :=
    S.asThickness.front_normalized_copy regT.1 resp.recipe resp.quiet sect pick tail steps only
  have hitsC := q.hits strictMono_id regT.1
  obtain ⟨L₂, _, hrec, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hitsC L.asThickness regT
  have scale : ∀ j' c', C.changes[j']? = some c' → C.SelectedScalingAdmission j' c' := by
    intro j' c' h
    rcases q.changes.new_place h with quiet' | ⟨j, hj, _⟩
    · cases c' <;> first | trivial | (simp only [Change.SelectOrCut] at quiet')
    · rw [List.getElem?_map] at hj
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hj
      have ns : ¬ isScaling c := by
        have ns₀ := S.asThickness_noScaling j c hc
        cases c <;> first | exact fun h => h | exact fun _ => ns₀
      have ns' := not_isScaling_cast q.hm.symm q.hk.symm c ns
      generalize Change.cast q.hm.symm q.hk.symm c = c' at ns' ⊢
      cases c' <;> first | trivial | exact False.elim (ns' trivial)
  have reg₂ := regOf (q.validChange stages scale regT.2.2.1)
  have width : ∀ a, C.hitScale (fun a => min 1 |Z.samples i (C.clock a)|) a =
      S.asThickness.hitScale σ (w a) := by
    intro a
    show min 1 |Z.samples i (C.index a)| = min 1 |Z.samples i (S.index (w a))|
    rw [indexC]
    rfl
  obtain ⟨j', hj', unit₂⟩ := resp.unit.selected_fields q.strict q.final
  have hslot : j' = C.outputSlot i reg₂.1.slots :=
    eq_of_heq (hj'.trans (q.outputSlot_heq i resp.regular.1.slots reg₂.1.slots).symm)
  refine ⟨U, K, I₂, E₂, sec, C, w, L₂, reg₂, hrec, q.stores (S.asThickness_stores resp.stores), closedC,
    quietC, parentsC, instrI, dZ, ?_, ?_, hslot ▸ unit₂, q.strict, indexC,
    q.keepsRoom width (S.asThickness_keepsRoom resp.room), fun h => alignedC h⟩
  · intro order
    obtain ⟨D, ctrl⟩ := resp.control order
    have bT : L.asThickness.Bounds (S.asThickness.hitScale σ) order (D.powers D.shape.length) none :=
      ctrl.2.2.2.2
    have bM := L.asThickness.selected_member_bounds (Endpoint.selectedFields_self Z) L₂ w q.strict
      hanchor hsquare hdomain houtput bT
    refine ⟨D.powers D.shape.length, ?_⟩
    have e : C.hitScale (fun a => min 1 |Z.samples i (C.clock a)|) = S.asThickness.hitScale σ ∘ w :=
      funext width
    rw [e]
    exact bM
  · have pos : ∀ᶠ a in atTop, 0 ≤ σ (I.indexAt E S.earlier a) :=
      Eventually.of_forall fun a => le_min zero_le_one (abs_nonneg _)
    obtain ⟨D₀, ctrl₀⟩ := resp.control 0
    have chS : S.chargesAtHits σ := fun γ mem => ctrl₀.2.1.moderate_at_hit pos γ mem
    have chT : S.asThickness.chargesAtHits σ := by
      intro γ mem
      change γ ∈ Factors.inventory I.F I.instructions (S.changes.map Change.asThickness) at mem
      rw [Change.asThickness_inventory] at mem
      exact chS γ mem
    exact q.charges_end named width chT

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- A regular block with stored records on a closed start without quiet stores,
with bounds at every order and charges in a scale and a unit at its end, read with
its scalings as their widths and padded with a selection before each correction. -/
theorem padded_block (S : Segment X I V) {r : ℕ} {L : Layout S 0 r} (reg : L.Regular) (i : Fin (X.d+1))
    {σ : ℕ → ℝ} (stores : S.StoresRecords) (closed : S.retention.Closed S.clock)
    (quiet : S.retention.NoQuietStores)
    (bounds : ∀ order : ℕ, ∃ powers : Powers, L.Bounds (S.hitScale σ) order powers none)
    (charged : S.chargesAtHits σ) (unit : V.UnitAt (S.outputSlot i reg.1.slots)) :
    ∃ (L' : Layout S.asThickness.padded 0 r) (reg' : L'.Regular),
      L'.records = L.records ∧ S.asThickness.padded.StoresRecords ∧
      S.asThickness.padded.retention.Closed S.asThickness.padded.clock ∧
      S.asThickness.padded.retention.NoQuietStores ∧
      Instruction.SelectsBeforeCorrections ((V.padAfter I.path.length).instructions.drop I.path.length) ∧
      (∀ c ∈ S.asThickness.padded.changes, ∀ j ∈ c.instructions, ∀ l, j ≠ .restrict l) ∧
      (∀ order : ℕ, ∃ powers : Powers, L'.Bounds (S.asThickness.padded.hitScale σ) order powers none) ∧
      S.asThickness.padded.chargesAtHits σ ∧
      (V.padAfter I.path.length).UnitAt (S.asThickness.padded.outputSlot i reg'.1.slots) ∧
      S.asThickness.padded.index = S.index ∧
      I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier = I.indexAt V S.earlier ∧
      S.asThickness.padded.atStart = S.atStart := by
  have regT : L.asThickness.Regular := L.asThickness_regular reg
  have q := S.asThickness.padded_quietCopy
  have hitsB := q.hits strictMono_id regT.1
  obtain ⟨L', _, hrec, _, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hitsB L.asThickness regT
  have scale : ∀ j' c', S.asThickness.padded.changes[j']? = some c' →
      S.asThickness.padded.SelectedScalingAdmission j' c' := by
    intro j' c' h
    rcases (padChanges_quietly S.asThickness.changes).new_place h with quiet' | ⟨j, hj, _⟩
    · cases c' <;> first | trivial | (simp only [Change.SelectOrCut] at quiet')
    · have ns := S.asThickness_noScaling j c' hj
      cases c' <;> first | trivial | exact False.elim ns
  have reg' := regOf (q.validChange S.asThickness.padded_stages scale regT.2.2.1)
  have width : ∀ a, S.asThickness.padded.hitScale σ a = S.asThickness.hitScale σ (id a) := fun a =>
    congrArg σ (congrFun (S.asThickness.earlier.padAfter_indexAt le_rfl) a)
  refine ⟨L', reg', eq_of_heq hrec, q.stores (S.asThickness_stores stores), closed, quiet,
    S.asThickness.padded_selectsBeforeCorrections, ?_, ?_, ?_, unit, S.asThickness.padded_index,
    S.asThickness.earlier.padAfter_indexAt le_rfl, S.asThickness.padded_atStart⟩
  · intro c hc j hj l
    exact Change.instructions_ne_restrict c (fun l' e => reg'.2.1 l' (e ▸ hc)) j hj l
  · intro order
    obtain ⟨powers, b⟩ := bounds order
    have bT : L.asThickness.Bounds (S.asThickness.hitScale σ) order powers none := b
    have bM := L.asThickness.selected_member_bounds (Endpoint.selectedFields_self X) L' id strictMono_id
      hanchor hsquare hdomain houtput bT
    refine ⟨powers, ?_⟩
    have e : S.asThickness.padded.hitScale σ = S.asThickness.hitScale σ ∘ id := funext width
    rw [e]
    exact bM
  · have chT : S.asThickness.chargesAtHits σ := by
      intro γ mem
      change γ ∈ Factors.inventory I.F I.instructions (S.changes.map Change.asThickness) at mem
      rw [Change.asThickness_inventory] at mem
      exact charged γ mem
    exact q.charges (fun _ => rfl) HEq.rfl width chT

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured center of the padded block of a regular block with the data of
a visible response in the size of its distinguished scalar along its clock. -/
theorem block_measured_center (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {J₀ : Endpoint source} (S : Segment X I V) {r : ℕ} {L : Layout S 0 r} (reg : L.Regular) (i : Fin (X.d+1))
    (stores : S.StoresRecords) (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (bounds : ∀ order : ℕ, ∃ powers : Powers,
      L.Bounds (S.hitScale (fun a => min 1 |X.samples i (S.clock a)|)) order powers none)
    (charged : S.chargesAtHits (fun a => min 1 |X.samples i (S.clock a)|))
    (unit : V.UnitAt (S.outputSlot i reg.1.slots))
    {θ : NumericalWidth} (seen : Visible θ (X.samples i))
    {p : Retention I J₀} {v : ℕ → ℕ} (hv : StrictMono v)
    (h : p.Admitted (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v) true)
    (count : I.d = J₀.d) (addedJ : J₀.n + J₀.k = I.n + I.k + 1) {cJ : Fin (J₀.n + J₀.k)}
    (hcJ : cJ ∉ Set.range p.position) (w : StageWidth J₀) (wreg : w.Regular J₀)
    (comparable : ComparableLogs (w.current J₀ ∘ J₀.anchors.point) (θ.value ∘ (S.index ∘ v)))
    {e : ℕ} {δ : ℕ → ℝ} (δpos : ∀ c, 0 < δ c)
    (floor : ∀ᶠ c in atTop, ∀ y : Space (J₀.n + J₀.k),
      p.project y = I.inputAt (V.padAfter I.path.length) S.asThickness.padded.earlier
        ((V.padAfter I.path.length).anchors.point (v c)) →
      y cJ = J₀.anchors.point c cJ →
      δ c ≤ w.current J₀ y)
    (ratio : Tendsto (fun c => |X.samples i (S.index (v c))| / δ c ^ e) atTop (𝓝 0)) (order : ℕ) :
    ∃ powers : Powers, ∀ accuracy : ℕ, Reached source fun E => ∃ (C : Segment X J₀ E) (M : Layout C 1 r),
      MeasuredCenterNear i S.asThickness.padded [] L.records p
        (I.indexAt (V.padAfter I.path.length) S.asThickness.padded.earlier ∘ v) v w e order accuracy powers C M := by
  obtain ⟨L', reg', hrec, stores', closed', _, paired', noR', bounds', charged', unit', index', _, _⟩ :=
    S.padded_block reg i stores closed quiet bounds charged unit
  obtain ⟨old, boundsOld⟩ := bounds' order
  have hclock : Tendsto (S.index ∘ v) atTop atTop := (reg.1.strict.comp hv).tendsto_atTop
  obtain ⟨positive, lim⟩ := wreg.vanishes
  obtain ⟨N₀, hN₀⟩ := seen.scale_below hclock comparable positive lim
  have unitσ : ∀ᶠ c in atTop,
      0 < S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) c ∧
      S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) c ≤ 1 := by
    have strictB := reg'.1.strict.tendsto_atTop
    have ev := seen.min_unit strictB
    filter_upwards [ev] with c hc
    exact hc
  have scale : ∀ᶠ c in atTop, 0 < (w.current J₀ ∘ J₀.anchors.point) c ∧
      (w.current J₀ ∘ J₀.anchors.point) c ≤ 1 ∧
      (w.current J₀ ∘ J₀.anchors.point) c ^ (N₀ + 1) ≤
        S.asThickness.padded.hitScale (fun a => min 1 |X.samples i (S.clock a)|) (v c) := by
    filter_upwards [hN₀] with c hc
    refine ⟨hc.1, hc.2.1, ?_⟩
    have le : (w.current J₀ ∘ J₀.anchors.point) c ^ (N₀ + 1) ≤ (w.current J₀ ∘ J₀.anchors.point) c ^ N₀ :=
      pow_le_pow_of_le_one hc.1.le hc.2.1 (Nat.le_succ N₀)
    refine le.trans (hc.2.2.trans (le_of_eq ?_))
    show min 1 |X.samples i ((S.index ∘ v) c)| = min 1 |X.samples i (S.asThickness.padded.index (v c))|
    rw [index']
    rfl
  have ratio' : Tendsto (fun c => |X.samples i (S.asThickness.padded.index (v c))| / δ c ^ e) atTop (𝓝 0) := by
    rw [index']
    exact ratio
  refine ⟨centerPowers order (N₀ + 1) old, fun accuracy => ?_⟩
  have member := Segment.replayed_measured_center_at solved calculus arrays S.asThickness.padded L' reg' stores'
    closed' paired' noR' hv h through count addedJ hcJ w wreg boundsOld unitσ charged' lim (Nat.le_add_left 1 N₀)
    scale i unit' δpos floor ratio' accuracy
  rw [hrec] at member
  exact member

#print axioms QuietCopy.outputSlot_heq
#print axioms normalized_visible_block
#print axioms padded_block
#print axioms block_measured_center

end Segment

end Hilbert16.CleanRoom
