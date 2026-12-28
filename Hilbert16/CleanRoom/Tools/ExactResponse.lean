import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedCopyAdmission
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.EndSlotCopy
import Hilbert16.CleanRoom.Tools.PaddedVisibleBlock
import Hilbert16.CleanRoom.Tools.PhysicalControlledReplay
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.PhysicalSelectedBounds
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.ScalingRegroupControl
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # A visible response whose start is anchored at its hits

A visible response at whose hits the scalar does not vanish has a copy which is
again a visible response and whose start is anchored at the readings of its
final anchors. The scalings are read as their widths, the old chart is selected
along the hits with a zero correction, the start is selected and corrected to
the readings, and the changes are replayed there. The admission of the changes,
the whole prefix conditioning, the room, the stored records and the unit are
read on the copy along a selection of the old hits.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:59–98,138–155,233–262,383–401,627–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem embedding_val_heq {a a' c c' : ℕ} (f : Fin a ↪o Fin c) (g : Fin a' ↪o Fin c')
    (ha : a' = a) (hc : c' = c) (hfg : HEq g f) (x : Fin a) (x' : Fin a') (hx : HEq x' x) :
    (g x').val = (f x).val := by
  subst ha hc
  obtain rfl := eq_of_heq hfg
  obtain rfl := eq_of_heq hx
  rfl

/-- A selection and a correction store no name. -/
theorem Factors.named_select_adjust (M : ℕ) (ps : List Instruction) :
    Factors.named M (ps ++ [.select, .adjust]) = Factors.named M ps := by
  simp [Factors.named_append, Factors.remember]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A visible response at whose hits the scalar does not vanish has a copy
which is a visible response anchored at the readings of its final anchors: the
old chart and the end are selections of the old ones with the same fields, and
the hits are read along a selection of the old hits. -/
theorem Segment.exact_response (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source)
    {Z I E : Endpoint source} (S : Segment Z I E) {r : ℕ} {L : Layout S 0 r} (i : Fin (Z.d+1))
    (resp : S.VisibleResponse i L) (positive : ∀ᶠ a in atTop, Z.samples i (S.index a) ≠ 0) :
    ∃ (Z' I' E' : Endpoint source) (S' : Segment Z' I' E') (L' : Layout S' 0 r) (ν τ : ℕ → ℕ),
      StrictMono ν ∧ StrictMono τ ∧ Z.SelectedFields Z' ν ∧ E.SelectedFields E' τ ∧
      Z.Earlier Z' ∧ I.Earlier I' ∧ ν ∘ S'.index = S.index ∘ τ ∧ HEq L'.records L.records ∧
      HEq S'.retention.free S.retention.free ∧
      ∃ i' : Fin (Z'.d+1), HEq i' i ∧ S'.VisibleResponse i' L' ∧ S'.ReferenceAligned := by
  rcases resp.recipe.unchanged_or_stage with ⟨same, hp, hs⟩ | ⟨here, pairs⟩
  · -- an unchanged start is already anchored at its hits
    subst same
    have hp' := eq_of_heq hp
    refine ⟨Z, Z, E, S, L, id, id, strictMono_id, strictMono_id, Endpoint.selectedFields_self Z,
      Endpoint.selectedFields_self E, Or.inl rfl, Or.inl rfl, rfl, HEq.rfl, HEq.rfl, i, HEq.rfl, resp, ?_⟩
    refine Eventually.of_forall fun a => ?_
    have hit := resp.regular.1.exact_hit a
    change S.retention.project (Z.inputAt E S.earlier (E.anchors.point a)) =
      Z.anchors.point (S.clock (Z.indexAt E S.earlier a)) at hit
    rw [hp', hs, Retention.identity_project] at hit
    exact hit
  -- the response with its scalings read as widths
  set σ : ℕ → ℝ := fun a => min 1 |Z.samples i (S.clock a)| with hσ
  have units : ∀ᶠ a in atTop, 0 < S.hitScale σ a ∧ S.hitScale σ a ≤ 1 := by
    filter_upwards [positive] with a ha
    exact ⟨lt_min one_pos (abs_pos.mpr ha), min_le_left _ _⟩
  let Ws := S.asThickness
  let Ls := L.asThickness
  have regS : Ls.Regular := L.asThickness_regular resp.regular
  have validWs := S.asThickness_valid resp.regular.2.2.1
  have closedWs : Ws.retention.Closed Ws.clock := resp.recipe
  have fixedWs : Ws.FreeResidualsFixed :=
    Ws.closed_free_residuals_fixed_of_closed solved closedWs validWs
  have names : Z.d = I.d := resp.recipe.count resp.quiet
  -- the copy
  obtain ⟨Z', I', E', S', ν, τ, hν, q, beforeZ, beforeI, instrZ, instrI, closed', _, clock', changes',
    _, ⟨x, s, start, _⟩, geo, stages, aligned⟩ :=
    Ws.end_slot_copy calculus regS.1 here pairs names
  have receiptZ := q.physical
  obtain ⟨BZ, HZ, hZ, _, pointsZ, _⟩ := receiptZ
  subst hZ
  have receiptI := start
  obtain ⟨BI, HI, hI, _, _, _⟩ := receiptI
  subst hI
  have receiptE := q.final
  obtain ⟨BE, HE, hE, _, _, _⟩ := receiptE
  subst hE
  have qcopy := q
  obtain ⟨physical, final, hτ, hn, hk, hm, hd, flag, index, input, map, changes, position, node, free, slot⟩ :=
    qcopy
  -- the hits, the layout and the admission of the copy
  have hits' := q.hits hν regS.1
  obtain ⟨M, _, hrec, hexo, hanchor, hsquare, hdomain, houtput, regOf⟩ := q.layout hits' Ls regS
  have noScale : ∀ j d l (b : Space l) (u : Space 1) (γ : Space I.m) (strict : 0 < exponentOfCoordinates I.m γ)
      p positive (v : Option (PacketFormula d (l+1) I.m I.k)),
      S'.changes[j]? = some (.scaling d b u γ strict p positive v) →
      S'.ReferenceAdmission j (.scaling d b u γ strict p positive v) := by
    intro j d l b u γ strict p pos v h
    have e : S'.changes = Ws.changes := eq_of_heq changes'
    rw [e] at h
    exact False.elim (S.asThickness_noScaling j _ h)
  have validS' : ∀ j c, S'.changes[j]? = some c → S'.validChange j c :=
    Segment.valid_on_copied_references fixedWs validWs calculus physical start changes' node free position
      stages noScale
  have regM : M.Regular := regOf validS'
  -- the widths along the hits
  let σ' : ℕ → ℝ := fun a => min 1 |HZ.endpoint.samples i (S'.clock a)|
  have samples' : ∀ a, HZ.endpoint.samples i a = Z.samples i (ν a) := by
    intro a
    show (Z.slots i).value (BZ.point a) = (Z.slots i).value (Z.anchors.point (ν a))
    rw [pointsZ]
    rfl
  have width : ∀ a, S'.hitScale σ' a = Ws.hitScale σ (τ a) := by
    intro a
    show min 1 |HZ.endpoint.samples i (S'.clock (HI.endpoint.indexAt _ S'.earlier a))| =
      min 1 |Z.samples i (S.clock (I.indexAt E S.earlier (τ a)))|
    rw [clock', samples']
    have e := congrFun index a
    change ν (S'.clock (HI.endpoint.indexAt _ S'.earlier a)) = S.clock (I.indexAt E S.earlier (τ a)) at e
    rw [clock'] at e
    exact congrArg (fun y => min 1 |Z.samples i y|) e
  have units' : ∀ᶠ a in atTop, 0 < S'.hitScale σ' a ∧ S'.hitScale σ' a ≤ 1 := by
    filter_upwards [hτ.tendsto_atTop.eventually units] with a ha
    rw [width]
    exact ha
  have namesI : HEq (Factors.named HI.endpoint.m HI.endpoint.instructions) (Factors.named I.m I.instructions) := by
    rw [instrI, Factors.named_select_adjust]
    exact HEq.rfl
  -- the prefix conditioning of the copy
  have control' : ∀ order : ℕ, ∃ D : PrefixData HI.endpoint, M.Controlled D σ' order none := by
    intro order
    obtain ⟨D, hD⟩ := resp.control order
    have hDs : Ls.Controlled (D.asThickness S) σ order none := Layout.asThickness_controlled hD units
    exact geo.controlled_replay calculus hDs regM physical start q.final hτ changes'
      position free map namesI index (funext width) units' hrec hexo hanchor hsquare hdomain houtput
  -- the unit at the end of the copy
  obtain ⟨j', hj', unit'⟩ := resp.unit.selected_fields hτ q.final
  have hslot : j' = S'.outputSlot i regM.1.slots := by
    apply Fin.ext
    have v1 : j'.val = (S.outputSlot i resp.regular.1.slots).val :=
      (Fin.heq_ext_iff rfl).mp hj'
    have v2 : (S'.retention.slot i).val = (S.retention.slot i).val :=
      embedding_val_heq S.retention.slot S'.retention.slot rfl (congrArg (· + 1) hd) slot i i HEq.rfl
    rw [v1]
    exact v2.symm
  have visible : S'.VisibleResponse i M :=
    { regular := regM
      control := control'
      recipe := closed'
      quiet := Retention.noQuietStores_of_count _ names
      room := q.keepsRoom width (S.asThickness_keepsRoom resp.room)
      stores := q.stores (S.asThickness_stores resp.stores)
      unit := hslot ▸ unit' }
  exact ⟨HZ.endpoint, HI.endpoint, HE.endpoint, S', M, ν, τ, hν, hτ, physical, q.final, beforeZ,
    beforeI, index, hrec, free, i, HEq.rfl, visible, Eventually.of_forall aligned⟩

#print axioms Factors.named_select_adjust
#print axioms Segment.exact_response

end Hilbert16.CleanRoom
