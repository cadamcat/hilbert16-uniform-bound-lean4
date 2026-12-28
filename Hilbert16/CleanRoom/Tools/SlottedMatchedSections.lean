import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMatchedSections
import Hilbert16.CleanRoom.Tools.ClosedPairedReferences
import Hilbert16.CleanRoom.Tools.ClosedPhysicalReference
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.PhysicalMatchedRegimes
import Hilbert16.CleanRoom.Tools.PhysicalSectionThroughSelection
import Hilbert16.CleanRoom.Tools.PhysicalTransverseReference
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.TrackedRegime
/-! # The matched sections of a closed start with a selection, a selection and a correction

The parent before the section of a center and its partner in a closed start are
first selected along one clock, then moved to the physical reference points:
the parent of the center keeps its anchors off the transverse coordinate and
takes the transverse value there, and the partner is moved to the readings of
the final anchors with the same transverse value. Both moved parents end with a
selection, a selection and a correction, their comparison is closed on the
identity clock, and their direct sections are compared by a closed comparison on
the identity clock. When the start ends with its section followed by
selections, the section of the moved partner carries the fields of the start at
the readings of the final anchors.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:138–155,233–262,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem restrict_le {x y u v : List Instruction} {a c : ℕ}
    (eq : x ++ [.restrict a] ++ u = y ++ [.restrict c] ++ v)
    (none : ∀ i ∈ u, ∀ d, i ≠ .restrict d) : y.length ≤ x.length := by
  by_contra! h
  have atRight : (y ++ [.restrict c] ++ v)[y.length]? = some (.restrict c) := by
    rw [List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [← eq,List.getElem?_append_right (by simp; omega)] at atRight
  obtain ⟨index,read⟩ := List.getElem?_eq_some_iff.mp atRight
  exact none _ (List.getElem_mem index) c read

/-- After the last restriction, a run of selections and cuts which is also a
run of selections is a run of selections. -/
theorem Instruction.front_rest_select {u a rest sels : List Instruction} {c l : ℕ}
    (eq : u ++ [.restrict c] ++ rest = a ++ [.restrict l] ++ sels)
    (front : ∀ i ∈ rest, i.Front) (selected : ∀ i ∈ sels, i = .select) :
    ∀ i ∈ rest, i = .select := by
  have noneRest : ∀ i ∈ rest, ∀ d, i ≠ .restrict d := by
    intro i hi d e
    subst e
    exact front _ hi
  have noneSels : ∀ i ∈ sels, ∀ d, i ≠ .restrict d := by
    intro i hi d e
    rw [selected i hi] at e
    cases e
  have len : u.length = a.length :=
    le_antisymm (restrict_le eq.symm noneSels) (restrict_le eq noneRest)
  have split := List.append_inj (by simpa only [List.append_assoc] using eq) len
  have tails : rest = sels := (by simpa using split.2 : c = l ∧ rest = sels).2
  subst tails
  exact selected

namespace Endpoint

/-- Fields at points over a selection of the anchors are fields at those
points over the chart along the selection. -/
theorem FieldsAt.of_selectAnchors {U V : Endpoint source} {u : ℕ → ℕ} {hu : StrictMono u}
    {x : ℕ → Space (U.n+U.k)} (h : (U.selectAnchors u hu).FieldsAt V x id) : U.FieldsAt V x u := by
  obtain ⟨B', H', rfl, free, pts, idx⟩ := h
  refine ⟨B', H', rfl, free, pts, ?_⟩
  have early := U.history.subsequence_earlier u hu
  have e := early.index_eq
  rw [U.history.subsequence_indexAt u hu early] at e
  rw [idx]
  change (U.history.subsequence u hu).endpoint.index ∘ id = U.index ∘ u
  rw [e]
  rfl

/-- Fields at points keep the counts. -/
theorem FieldsAt.dims {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ}
    (h : U.FieldsAt V x u) : V.n = U.n ∧ V.k = U.k ∧ V.m = U.m ∧ V.d = U.d := by
  obtain ⟨_, _, rfl, _, _, _⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

end Endpoint

namespace Segment

variable {W J Z I E : Endpoint source}

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matched sections of a closed start, with the parents moved by a
selection, a selection and a correction. The parent of the center is moved to
the physical points along the hits, the partner in the start to the readings of
the final anchors with the physical transverse value, and the comparison of
the moved parents and of their direct sections are closed on the identity
clock. The start ends with its section followed by selections, and the section
of the moved partner carries the fields of the start at the readings of the
final anchors. -/
theorem closed_slotted_sections (S : Segment Z I E) (hits : S.Hits)
    (closed : S.retention.Closed S.clock) (quiet : S.retention.NoQuietStores)
    (tailI : Instruction.SelectTail I.instructions)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (x : ℕ → Space (W.n+W.k)) (w : ℕ → ℝ) (small : Tendsto w atTop (𝓝 0))
    (track : Tracks W.anchors.point W.b x (W.indexAt Z (sect.2.2.2.1.trans pick)))
    (physical : ∀ i, x i (Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n))) = w i)
    (unchanged : ∀ i l, l ≠ Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J.n)) →
      x i l = W.inputAt Z (sect.2.2.2.1.trans pick) (Z.anchors.point i) l)
    (admitted : ∀ᶠ i in atTop, x i ∈ W.field.core.realDomain)
    {test : ℕ → Prop} (condition : ∀ᶠ i in atTop, test i)
    (basePick : ℕ → ℕ) (hbase : StrictMono basePick) :
    ∃ (U K : Endpoint source) (before : K.Earlier I) (sec : SectionOf U K)
      (W' U' Z' K' : Endpoint source) (q : Retention W' U') (r : Retention Z' K')
      (hW : W.Earlier W') (hU : U.Earlier U') (v : ℕ → ℕ)
      (_ : SectionOf W' Z') (_ : SectionOf U' K'),
      StrictMono v ∧ (∃ extra : ℕ → ℕ, StrictMono extra ∧ v = basePick ∘ extra) ∧
      (∃ rest : List Instruction, I.instructions = K.instructions ++ rest ∧ ∀ i ∈ rest, i = .select) ∧
      q.Closed id ∧ r.Closed id ∧ S.retention.sameInsertion q ∧ q.sameInsertion r ∧
      W'.d = U'.d ∧ Z'.d = K'.d ∧
      (∀ a, q.project (U'.anchors.point a) = W'.anchors.point a) ∧
      (∀ᶠ a in atTop, r.project (K'.anchors.point a) = Z'.anchors.point a) ∧
      W.FieldsAt W' (x ∘ S.index ∘ v) (W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v) ∧
      U.FieldsAt U' (fun a => Function.update (U.inputAt E ((sec.2.2.2.1.trans before).trans S.earlier)
          (E.anchors.point (v a))) sec.transverseIndex (w (S.index (v a))))
        (U.indexAt E ((sec.2.2.2.1.trans before).trans S.earlier) ∘ v) ∧
      Z.SelectedFields Z' (S.index ∘ v) ∧
      I.FieldsAt K' (I.inputAt E S.earlier ∘ E.anchors.point ∘ v) (I.indexAt E S.earlier ∘ v) ∧
      HEq r.node S.retention.node ∧ HEq r.free S.retention.free ∧
      HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) ∧
      W.indexAt W' hW = W.indexAt Z (sect.2.2.2.1.trans pick) ∘ S.index ∘ v ∧
      HEq (U.inputAt U' hU) (@id (Space (U.n+U.k))) ∧
      U.indexAt U' hU = U.indexAt E ((sec.2.2.2.1.trans before).trans S.earlier) ∘ v ∧
      W'.instructions = W.instructions ++ [.select,.select,.adjust] ∧
      U'.instructions = U.instructions ++ [.select,.select,.adjust] ∧
      (∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
        ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v)) ∧
      ∀ a, test (S.index (v a)) := by
  let old := sect.2.2.2.1.trans pick
  obtain ⟨U,K,before,q,sub,sec,qcl,ins,_,names,last,clock,map,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet sect pick tail steps only
  have restOnly : ∀ i ∈ rest, i = .select := by
    obtain ⟨A₀, sels, l, eA, hsels⟩ := tailI
    have eq : U.instructions ++ [.restrict K.n] ++ rest = A₀ ++ [.restrict l] ++ sels := by
      rw [← sec.2.2.2.2, ← restSteps, eA]
    exact Instruction.front_rest_select eq restFront hsels
  let new := sec.2.2.2.1.trans before
  let h := new.trans S.earlier
  let t := U.indexAt E h
  let j := Fin.cast sect.1.symm (Fin.last J.n)
  have last' : (q.ordinary j).val = K.n := last
  have zero : U.b (q.ordinary j) = 0 := by
    have read := U.restrict_base sec.2.2.2.1 sec.2.2.2.2
    have zeros {a d : ℕ} (eq : a=d) : HEq (0 : Space a) (0 : Space d) := by
      subst d
      rfl
    exact congrFun (eq_of_heq (read.1.trans (zeros sec.1.symm))) _
  let y a := Function.update (U.inputAt E h (E.anchors.point a)) (Fin.castAdd U.k (q.ordinary j)) (w (S.index a))
  obtain ⟨v₀,hv₀,⟨extra,hExtra,readExtra⟩,trW,trU,regW,regU,fixedW,fixedU,project⟩ :=
    S.paired_physical_regimes hits old new q qcl.strictMono clock map j zero x w small track physical
      unchanged admitted basePick hbase
  have clock' : ∀ᶠ a in atTop, sub (t (v₀ a)) = W.indexAt Z old (S.index (v₀ a)) := by
    filter_upwards [(hv₀.tendsto_atTop).eventually
      ((Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually clock)] with a ha
    change sub (U.indexAt E h (v₀ a)) = W.indexAt Z old (S.clock (I.indexAt E S.earlier (v₀ a)))
    rw [Endpoint.indexAt_trans new S.earlier]
    exact ha
  obtain ⟨N,good⟩ := eventually_atTop.mp
    (clock'.and ((hits.strict.comp hv₀).tendsto_atTop.eventually condition))
  let a₀ (a : ℕ) := a+N
  have ha₀ : StrictMono a₀ := fun _ _ h => Nat.add_lt_add_right h _
  let v₁ := v₀ ∘ a₀
  have hv₁ := hv₀.comp ha₀
  obtain ⟨u,hu,regs⟩ := E.common_pullback_regimes (reindex E.anchors v₁ hv₁)
  let v := v₁ ∘ u
  have hv := hv₁.comp hu
  let f := a₀ ∘ u
  have hf := ha₀.comp hu
  have exactTime (a : ℕ) : sub (t (v a)) = W.indexAt Z old (S.index (v a)) :=
    (good _ (Nat.le_add_left N (u a))).1
  have goodTest (a : ℕ) : test (S.index (v a)) := (good _ (Nat.le_add_left N (u a))).2
  obtain ⟨BW,readW⟩ := regW
  obtain ⟨BU,readU⟩ := regU
  have rw' : RegimeAt W.field.core (x ∘ S.index ∘ v) := ⟨reindex BW f hf,congrArg (· ∘ f) readW⟩
  have ru' : RegimeAt U.field.core (y ∘ v) := ⟨reindex BU f hf,congrArg (· ∘ f) readU⟩
  -- the first selection of the slot, on both parents along one clock
  have hnew : StrictMono (t ∘ v) := (Endpoint.indexAt_strictMono h).comp hv
  have hold : StrictMono (sub ∘ (t ∘ v)) := qcl.strictMono.comp hnew
  obtain ⟨here, pairs⟩ := qcl.frontStage_pairs
  obtain ⟨here₁, pairs₁, names₁⟩ :=
    Retention.select_closed here pairs names hold hnew strictMono_id (fun _ => rfl)
  let W₁ := W.selectAnchors (sub ∘ (t ∘ v)) hold
  let U₁ := U.selectAnchors (t ∘ v) hnew
  let q₁ := q.selectAnchors hold hnew
  have cl₁ : q₁.Closed id := .stage here₁ pairs₁.allow_last
  have trW₁ : Tracks W₁.anchors.point W₁.b (x ∘ S.index ∘ v) (id ∘ id) := by
    have tr := trW.selected hf
    exact ⟨tendsto_id, tr.2.1, tr.2.2⟩
  have trU₁ : Tracks U₁.anchors.point U₁.b (y ∘ v) id := by
    have tr := trU.selected hf
    exact ⟨tendsto_id, tr.2.1, tr.2.2⟩
  -- the selection and the correction to the physical points
  obtain ⟨W',U',q',hE,hD,qcl',names',Wref₁,Uref₁,qhits,qnode,qfree,_,_,Wmap₁,Umap₁,Wtime₁,Utime₁,
    Wsteps₁,Usteps₁⟩ :=
    cl₁.paired_references names₁ id strictMono_id (x ∘ S.index ∘ v) (y ∘ v) trW₁ trU₁
      (fun a => fixedW (f a)) (fun a => fixedU (f a)) rw' ru' (fun a => project (f a))
  have eW : W.Earlier W₁ := W.history.subsequence_earlier (sub ∘ (t ∘ v)) hold
  have eU : U.Earlier U₁ := U.history.subsequence_earlier (t ∘ v) hnew
  have ein : W.inputAt W₁ eW = id := W.history.subsequence_inputAt _ hold eW
  have uin : U.inputAt U₁ eU = id := U.history.subsequence_inputAt _ hnew eU
  have eidx : W.indexAt W₁ eW = sub ∘ (t ∘ v) := W.history.subsequence_indexAt _ hold eW
  have uidx : U.indexAt U₁ eU = t ∘ v := U.history.subsequence_indexAt _ hnew eU
  have einstr : W₁.instructions = W.instructions ++ [.select] := W.history.subsequence_instructions _ hold
  have uinstr : U₁.instructions = U.instructions ++ [.select] := U.history.subsequence_instructions _ hnew
  have hW : W.Earlier W' := eW.trans hE
  have hU : U.Earlier U' := eU.trans hD
  have eqClock : sub ∘ (t ∘ v) = W.indexAt Z old ∘ S.index ∘ v := funext exactTime
  have Wref : W.FieldsAt W' (x ∘ S.index ∘ v) (W.indexAt Z old ∘ S.index ∘ v) := by
    rw [← eqClock]
    exact Endpoint.FieldsAt.of_selectAnchors Wref₁
  have Uref : U.FieldsAt U' (y ∘ v) (t ∘ v) := Endpoint.FieldsAt.of_selectAnchors Uref₁
  have hnU : U'.n = U.n := (Endpoint.FieldsAt.dims Uref).1
  have Wmap : HEq (W.inputAt W' hW) (@id (Space (W.n+W.k))) := by
    change HEq (W.inputAt W' (eW.trans hE)) _
    rw [Endpoint.inputAt_trans eW hE, ein]
    obtain ⟨BW₁,HW₁,rfl,_,_,_⟩ := Wref₁
    rw [eq_of_heq Wmap₁]
    rfl
  have Umap : HEq (U.inputAt U' hU) (@id (Space (U.n+U.k))) := by
    change HEq (U.inputAt U' (eU.trans hD)) _
    rw [Endpoint.inputAt_trans eU hD, uin]
    obtain ⟨BU₁,HU₁,rfl,_,_,_⟩ := Uref₁
    rw [eq_of_heq Umap₁]
    rfl
  have Wtime : W.indexAt W' hW = W.indexAt Z old ∘ S.index ∘ v := by
    change W.indexAt W' (eW.trans hE) = _
    rw [Endpoint.indexAt_trans eW hE, eidx, Wtime₁, ← eqClock]
    rfl
  have Utime : U.indexAt U' hU = t ∘ v := by
    change U.indexAt U' (eU.trans hD) = _
    rw [Endpoint.indexAt_trans eU hD, uidx, Utime₁]
    rfl
  have Wsteps : W'.instructions = W.instructions ++ [.select,.select,.adjust] := by
    rw [Wsteps₁, einstr]
    simp
  have Usteps : U'.instructions = U.instructions ++ [.select,.select,.adjust] := by
    rw [Usteps₁, uinstr]
    simp
  have commonRegs : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ v) :=
    fun j hj => regs j hj
  have startReg : RegimeAt I.field.core (I.inputAt E S.earlier ∘ E.anchors.point ∘ v) := by
    have transport {D : Endpoint source} (eq : D = I) (hD : D.Earlier E)
        (R : RegimeAt D.field.core (D.inputAt E hD ∘ E.anchors.point ∘ v)) :
        RegimeAt I.field.core (I.inputAt E S.earlier ∘ E.anchors.point ∘ v) := by
      subst D
      exact R
    have le : I.path.length ≤ E.path.length := by
      have eq := congrArg List.length S.earlier.instructions_eq
      simp [Endpoint.instructions,List.length_take] at eq
      omega
    exact transport S.earlier.atStep_length (E.atStep_earlier _) (commonRegs _ le)
  -- the section of the moved parent of the center
  have sameOld := Wref
  obtain ⟨BW',HW',hWend,freeW,readW',timeW'⟩ := sameOld
  subst hWend
  let sJ := J.indexAt Z pick ∘ S.index ∘ v
  have hsJ := (Endpoint.indexAt_strictMono pick).comp (hits.strict.comp hv)
  have timeW : HW'.endpoint.index = J.index ∘ sJ := by
    rw [timeW']
    funext a
    exact (congrFun old.index_eq (S.index (v a))).symm.trans (congrFun pick.index_eq (S.index (v a)))
  have offAxis (a : ℕ) (l : Fin (W.n+W.k)) (ne : l.val ≠ J.n) :
      BW'.point a l = W.inputAt J sect.2.2.2.1 (J.anchors.point (sJ a)) l := by
    have ne' : l ≠ Fin.castAdd W.k j := by
      intro eq
      apply ne
      simpa only [j,Fin.val_castAdd,Fin.val_cast,Fin.val_last] using congrArg Fin.val eq
    rw [readW',Function.comp_apply,Function.comp_apply,unchanged _ _ ne',
      Endpoint.inputAt_trans sect.2.2.2.1 pick,Function.comp_apply,pick.select_only_anchors tail steps only]
    rfl
  obtain ⟨Z',secW,selectJ⟩ := sect.2.2.2.1.selected_section_at_reference sect.2.2.2.2
    sect.2.2.2.1 BW' HW' sJ hsJ freeW timeW offAxis
  have selectZ : Z.SelectedFields Z' (S.index ∘ v) := (pick.select_only_receipt tail steps only).cancel selectJ
  -- the section of the moved partner, at the readings of the final anchors
  have offAxisU (a : ℕ) (l : Fin (U.n+U.k)) (ne : l.val ≠ K.n) :
      (y ∘ v) a l = U.inputAt E ((sec.2.2.2.1.trans before).trans S.earlier) (E.anchors.point (v a)) l := by
    have ine : l ≠ Fin.castAdd U.k (q.ordinary j) := by
      intro eq
      apply ne
      simpa only [Fin.val_castAdd,last'] using congrArg Fin.val eq
    exact Function.update_of_ne ine _ _
  obtain ⟨K',secU,selectI⟩ := Endpoint.section_through_selection_at_regime sec before rest restSteps restOnly
    S.earlier v (y ∘ v) Uref startReg offAxisU
  obtain ⟨r,rcl,rins,rd,rhits⟩ := qcl'.section_pair names' (Eventually.of_forall qhits) secW secU
  have node : HEq r.node S.retention.node := rins.1.trans (qnode.trans ins.1)
  have free : HEq r.free S.retention.free := rins.2.1.trans (qfree.trans ins.2.1)
  have insQ : S.retention.sameInsertion q' :=
    ⟨qnode.trans ins.1, qfree.trans ins.2.1, qcl'.passive, by rw [hnU]; exact ins.2.2.2⟩
  have tIdx : Fin.castAdd U.k (q.ordinary j) = sec.transverseIndex := Fin.ext (by
    simp only [Fin.val_castAdd, SectionOf.transverseIndex, Fin.val_cast, Fin.val_last]
    exact last')
  have Uref' : U.FieldsAt U' (fun a => Function.update (U.inputAt E ((sec.2.2.2.1.trans before).trans S.earlier)
      (E.anchors.point (v a))) sec.transverseIndex (w (S.index (v a))))
      (U.indexAt E ((sec.2.2.2.1.trans before).trans S.earlier) ∘ v) := by
    have e : (y ∘ v) = fun a => Function.update (U.inputAt E ((sec.2.2.2.1.trans before).trans S.earlier)
        (E.anchors.point (v a))) sec.transverseIndex (w (S.index (v a))) := by
      funext a
      simp only [y, Function.comp_apply, tIdx]
    rw [← e]
    exact Uref
  have extraReceipt : ∃ t : ℕ → ℕ, StrictMono t ∧ v = basePick ∘ t := by
    refine ⟨extra ∘ a₀ ∘ u,(hExtra.comp ha₀).comp hu,?_⟩
    change v₀ ∘ a₀ ∘ u = _
    rw [readExtra]
    rfl
  exact ⟨U,K,before,sec,HW'.endpoint,U',Z',K',q',r,hW,hU,v,secW,secU,hv,extraReceipt,
    ⟨rest,restSteps,restOnly⟩,qcl',rcl,insQ,rins,names',rd,qhits,rhits,Wref,
    Uref',selectZ,selectI,node,free,Wmap,Wtime,Umap,Utime,Wsteps,Usteps,commonRegs,goodTest⟩

#print axioms Instruction.front_rest_select
#print axioms Endpoint.FieldsAt.of_selectAnchors
#print axioms Endpoint.FieldsAt.dims
#print axioms closed_slotted_sections

end Segment

end Hilbert16.CleanRoom
