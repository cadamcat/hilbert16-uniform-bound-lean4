import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.MatchedThicknessPrefix
import Hilbert16.CleanRoom.Tools.NegligibleBelowWidth
import Hilbert16.CleanRoom.Tools.ReplayedLastAnchor
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Tools.StartClockCongr
import Hilbert16.CleanRoom.Tools.StoredLiftComparison
import Hilbert16.CleanRoom.Tools.StoredLiftRequest
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The inputs of the lift read through the two sections

A passive comparison of an ambient chart with a later chart, and a passive
comparison of their two zero sections, insert the inputs of the lower
section in their order with the transverse input last. Equal free
insertions read the same free positions, and the names of a composite are
read through the names of its parts. A store of a width and a selection on
the new side keep every insertion and every old name.
Source: `05-elimination.tex:233–252,254–262,383–400,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Passive comparisons of two charts and of their zero sections insert the
inputs of the lower section in their order, the transverse input last. -/
theorem passive_section_ordinary {X I Y J : Endpoint source} (center : SectionOf X Y) (cut : SectionOf I J)
    {p : Retention X I} {c : Retention Y J} (hp : p.Passive) (hc : c.Passive) :
    (∀ i : Fin Y.n, (p.ordinary (Fin.cast center.1.symm i.castSucc)).val = (c.ordinary i).val) ∧
      (p.ordinary (Fin.cast center.1.symm (Fin.last Y.n))).val = J.n := by
  have le : Y.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding c.ordinary
  have e₁ := center.1
  have e₂ := cut.1
  refine ⟨fun i => ?_,?_⟩
  · rw [hp.1,hc.1,Fin.coe_cast,Fin.coe_castSucc]
    omega
  · rw [hp.1,Fin.coe_cast,Fin.val_last]
    omega

/-- Equal free insertions read the same free positions across the sections. -/
theorem section_free_val {X I Y J : Endpoint source} (center : SectionOf X Y) (cut : SectionOf I J)
    {p : Retention X I} {c : Retention Y J} (e : HEq p.free c.free) (i : Fin Y.k) :
    (p.free (Fin.cast center.2.1.symm i)).val = (c.free i).val :=
  (heq_embedding_val center.2.1 cut.2.1 e i).symm

/-- The names of a composite are read through the names of its parts. -/
theorem composed_slot_val {X W Y I K J : Endpoint source} (hX : X.d = Y.d)
    (p₁ : Retention X W) (p₂ : Retention W K) (c₁ : Retention Y I) (c₂ : Retention I J)
    (first : ∀ j : Fin (X.d+1), ∃ j' : Fin (Y.d+1), j'.val = j.val ∧ (c₁.slot j').val = (p₁.slot j).val)
    (second : ∀ (j : Fin (I.d+1)) (j' : Fin (W.d+1)), j.val = j'.val → (c₂.slot j).val = (p₂.slot j').val)
    (i : Fin (Y.d+1)) :
    ((p₁.compose p₂).slot (Fin.cast (congrArg Nat.succ hX.symm) i)).val = ((c₁.compose c₂).slot i).val := by
  obtain ⟨j',hj',e⟩ := first (Fin.cast (congrArg Nat.succ hX.symm) i)
  have same : j' = i := Fin.ext (by rw [hj',Fin.coe_cast])
  subst same
  change (p₂.slot (p₁.slot _)).val = (c₂.slot (c₁.slot j')).val
  exact (second _ _ e).symm

section stored

variable {E D : Endpoint source} (f : PacketFormula (D.d+1) D.n D.m D.k)
  (admitted : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t)

/-- A store and a selection of the new chart keep the value of every old name. -/
theorem storeSelect_slot_val (p : Retention E D) (j : Fin (E.d+1)) :
    (((p.storeRight f admitted ok pos can).selectRight ht).slot j).val = (p.slot j).val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A store and a selection of the new chart keep every insertion. -/
theorem sameInsertion.storeSelect {I U : Endpoint source} {q : Retention I U} {p : Retention E D}
    (h : q.sameInsertion p) : q.sameInsertion ((p.storeRight f admitted ok pos can).selectRight ht) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- A store and a selection of the new chart keep the insertions of a
comparison as they are read against another one. -/
theorem sameInsertion.of_storeSelect {I U : Endpoint source} {q : Retention I U} {p : Retention E D}
    (h : p.sameInsertion q) : ((p.storeRight f admitted ok pos can).selectRight ht).sameInsertion q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

end stored

/-- A start hits the old anchors exactly on its clock. -/
theorem Starts.hits {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ} (h : p.Starts s) :
    StrictMono s ∧ ∀ᶠ a in Filter.atTop, p.project (D.anchors.point a) = E.anchors.point (s a) := by
  rcases h with ⟨eq,hid,hc⟩ | ⟨chron,_,_,_⟩
  · subst eq hc
    have hp : p = Retention.identity E := eq_of_heq hid
    subst hp
    exact ⟨strictMono_id,Filter.Eventually.of_forall fun a => by simp only [Retention.identity_project,id]⟩
  · exact ⟨chron.1.1,chron.1.2.1⟩

/-- Two starts which read the names of a third comparison at the same
positions, followed by comparisons which agree on the old names, read
every name of the first composite at the same position in the second. -/
theorem composed_slot_through {S X W U₀ W' J K I : Endpoint source} (hW : W.Earlier W')
    (c : Retention S I) (Q : Retention X W) (p : Retention W J) (g : Retention U₀ W') (out : Retention W' K)
    (Qslots : ∀ j : Fin (X.d+1), ∃ j' : Fin (S.d+1), j'.val = j.val ∧ (c.slot j').val = (Q.slot j).val)
    (gslots : ∀ j : Fin (U₀.d+1), ∃ j' : Fin (S.d+1), j'.val = j.val ∧ (c.slot j').val = (g.slot j).val)
    (outSlots : ∀ j : Fin (W.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ hW.d_le) j)).val = (p.slot j).val)
    (j : Fin (X.d+1)) (x : Fin (U₀.d+1)) (same : x.val = j.val) :
    ((Q.compose p).slot j).val = (out.slot (g.slot x)).val := by
  obtain ⟨a,ha,ea⟩ := Qslots j
  obtain ⟨b,hb,eb⟩ := gslots x
  have ab : a = b := Fin.ext (by rw [ha,hb,same])
  subst ab
  have read : g.slot x = Fin.castLE (Nat.succ_le_succ hW.d_le) (Q.slot j) :=
    Fin.ext (by rw [Fin.coe_castLE,← eb,ea])
  change (p.slot (Q.slot j)).val = (out.slot (g.slot x)).val
  rw [read,outSlots]

/-- The last ordinary anchor of a chart whose comparison with a physical
chart hits its anchors on a clock is the last ordinary anchor of the
physical chart on that clock; when that anchor is negligible against a
floor comparable with a width of the chart, it lies below every power of
the width. -/
theorem last_anchor_small {U K : Endpoint source} (R : Retention U K) (pass : R.Passive) {a : ℕ}
    (dimU : U.n = a+1) {s : ℕ → ℕ}
    (hits : ∀ᶠ c in Filter.atTop, R.project (K.anchors.point c) = U.anchors.point (s c))
    {w δ : ℕ → ℝ} (last : ∀ᶠ c in Filter.atTop,
      U.anchors.point (s c) (Fin.castAdd U.k (Fin.cast dimU.symm (Fin.last a))) = w c)
    (v : StageWidth K) (comp : ComparableLogs (v.current K ∘ K.anchors.point) δ)
    (neg : ∀ N : ℕ, ∀ᶠ c in Filter.atTop, |w c| ≤ δ c ^ N)
    (hρ : ∀ᶠ c in Filter.atTop, 0 < v.current K (K.anchors.point c) ∧ v.current K (K.anchors.point c) ≤ 1)
    (hδ : ∀ᶠ c in Filter.atTop, 0 < δ c ∧ δ c ≤ 1) (M : ℕ) :
    ∀ᶠ c in Filter.atTop, ∀ i : Fin K.n, i.val + 1 = K.n →
      |K.anchors.point c (Fin.castAdd K.k i)| ≤ v.current K (K.anchors.point c) ^ M := by
  filter_upwards [comp.le_pow_of_negligible (x := w) neg hρ hδ M,hits,last] with c h₁ h₂ h₃ i hi
  rw [R.project_last pass dimU (K.anchors.point c) i hi,h₂,h₃]
  exact h₁

/-- The exponent of a width is kept by a cast along an equal number of
ordinary inputs. -/
theorem _root_.Hilbert16.CleanRoom.Width.cast_exponent {d l l' m k : ℕ} (e : l = l') (v : Width d l m k) :
    HEq (cast (congrArg (fun l => Width d l m k) e) v).exponent v.exponent := by
  subst e
  rfl

/-- A plain segment reads its inputs by its input map. -/
theorem _root_.Hilbert16.CleanRoom.Segment.Plain.input_eq {E E' : Endpoint source} {S : Segment E E E'}
    (plain : S.Plain) (x : Space (E'.n+E'.k)) : S.input x = S.atStart x := by
  change S.retention.project (S.atStart x) = S.atStart x
  rw [plain.1,Retention.identity_project]

/-- The width of the stored chart reads the width of the admitted chart
through the matched prefix continued by the store and the selection. -/
theorem ambient_width_of_stored {X J K K' : Endpoint source} (G : Segment X J K) (wJ : StageWidth J)
    (vK : StageWidth K) (readK : Set.EqOn (vK.current K) (wJ.current J ∘ G.atStart) K.field.core.realDomain)
    (S : Segment K K K') (plain : S.Plain) (hits : S.Hits) (v : StageWidth K')
    (readV : Set.EqOn (v.current K') (vK.current K ∘ S.atStart) K'.field.core.realDomain) :
    Set.EqOn (v.current K') (wJ.current J ∘ (G.extend S).atStart) K'.field.core.realDomain := by
  intro x hx
  have inside := hits.inside hx
  rw [plain.input_eq] at inside
  rw [Function.comp_apply,Segment.extend_atStart,Function.comp_apply,readV hx,Function.comp_apply]
  exact readK inside

set_option backward.isDefEq.respectTransparency false in
/-- The physical prefix read through the lift comparison is the matched
prefix continued by the store and the selection. -/
theorem physical_map_of_stored {X W J K U₀ : Endpoint source} (A₀ : Segment X X U₀) (plain : A₀.Plain)
    (G : Segment X J K) (Qret : Retention X W) (p : Retention W J) (hret : G.retention = Qret.compose p)
    (f : PacketFormula (K.d+1) K.n K.m K.k) (admitted : Stage.wellFormed K.slots K.anchors f)
    (ok : (K.history.packet f).isSome) (pos : ((K.history.packet f).get ok).Positive)
    (can : Stage.canStore K.slots K.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t)
    (S : Segment K K ((rightStored f admitted ok pos can).selectAnchors t ht))
    (hS : HEq S.atStart (@id (Space (K.n + K.k))))
    (R : Retention U₀ ((rightStored f admitted ok pos can).selectAnchors t ht))
    (along : R.AlongFree (fun x =>
      (Qret.compose p).project (J.inputAt K G.earlier x) = X.inputAt U₀ A₀.earlier (R.project x))) :
    R.AlongFree (fun x => (G.extend S).input x = A₀.input (R.project x)) := by
  have hid : S.atStart = id := eq_of_heq hS
  refine along.weaken fun x h => ?_
  rw [Segment.extend_input,Function.comp_apply,hid,id_eq,plain.input_eq]
  change G.retention.project (J.inputAt K G.earlier x) = _
  rw [hret]
  exact h

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The thickness request of a lower member on the zero section of the
stored replay: its comparison is the start of the physical chart at the
active chart followed by the replay with its stored width and selection,
its clock is the lower clock read on the member's clock. -/
theorem of_stored_replay
    {U₀ S I W' K U D : Endpoint source} (center : SectionOf U₀ S)
    (centerClock : U₀.indexAt S center.2.2.2.1 = id)
    (hW' : W'.Earlier I) (restrictClock : W'.indexAt I hW' = id)
    (B : Segment S I D) (strict : StrictMono B.clock)
    (g : Retention U₀ W') {sg : ℕ → ℕ} (gins : B.retention.sameInsertion g)
    (gslots : ∀ j : Fin (U₀.d+1), ∃ j' : Fin (S.d+1), j'.val = j.val ∧ (B.retention.slot j').val = (g.slot j).val)
    (gclock : ∀ᶠ a in atTop, sg (W'.indexAt I hW' a) = U₀.indexAt S center.2.2.2.1 (B.clock a))
    (out : Retention W' K) {sub : ℕ → ℕ} (_match₀ : out.MatchesAlongFree)
    (f : PacketFormula (K.d+1) K.n K.m K.k) (admitted : Stage.wellFormed K.slots K.anchors f)
    (ok : (K.history.packet f).isSome) (pos : ((K.history.packet f).get ok).Positive)
    (can : Stage.canStore K.slots K.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t)
    (starts : (g.compose ((out.storeRight f admitted ok pos can).selectRight ht)).Starts
      (sg ∘ ((sub ∘ Retention.storeClock f ok can) ∘ t)))
    (longer : U₀.path.length < ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).path.length)
    (cut : SectionOf ((Retention.rightStored f admitted ok pos can).selectAnchors t ht) U)
    (cutClock : ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).indexAt U cut.2.2.2.1 = id)
    (q : Retention I U) (qins : q.sameInsertion out)
    (qslots : ∀ (j : Fin (I.d+1)) (j' : Fin (W'.d+1)), j.val = j'.val → (q.slot j).val = (out.slot j').val)
    {E : Endpoint source} (C : Segment S U E) (L : Layout C e r) {s : ℕ → ℕ} (hs : StrictMono s)
    (clock : C.clock = B.clock ∘ s) (onClock : s = (sub ∘ Retention.storeClock f ok can) ∘ t)
    (freePosition : ∀ i, C.retention.free i = q.free (B.retention.free i))
    (slotPosition : ∀ i, C.retention.slot i = q.slot (B.retention.slot i))
    (w : StageWidth ((Retention.rightStored f admitted ok pos can).selectAnchors t ht))
    (regular : w.Regular _) (moderate : w.moderateUnit _) (power : ℕ) (positive : 0 < power) :
    ∃ R : LiftRequest U₀ ((Retention.rightStored f admitted ok pos can).selectAnchors t ht) L,
      R.center = center ∧ R.augmented = cut ∧
      R.retention = g.compose ((out.storeRight f admitted ok pos can).selectRight ht) ∧
      R.clock = B.clock ∘ s ∧ R.width = w ∧
      R.mode = .thickness (0 : Space U.n) 0
        (⟨cast (congrArg (fun l => Width (((Retention.rightStored f admitted ok pos can).selectAnchors t ht).d+1)
          l ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).m
          ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).k) cut.1) w,power,positive⟩ :
          ThicknessFloor (((Retention.rightStored f admitted ok pos can).selectAnchors t ht).d+1) U.n
            ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).m
            ((Retention.rightStored f admitted ok pos can).selectAnchors t ht).k) := by
  let out' := (out.storeRight f admitted ok pos can).selectRight ht
  have ins' : q.sameInsertion out' := Retention.sameInsertion.storeSelect f admitted ok pos can ht qins
  have both := Retention.sameInsertion.compose (p := B.retention) (q := q) gins ins'
    center.2.2.2.1 hW' cut.2.2.2.1
  -- the composite start on the lower clock
  have tail : ∀ᶠ a in atTop, sg a = B.clock a := by
    simpa only [restrictClock,centerClock,id_eq] using gclock
  have ev : ∀ᶠ a in atTop, (B.clock ∘ s) a = (sg ∘ ((sub ∘ Retention.storeClock f ok can) ∘ t)) a := by
    rw [← onClock]
    filter_upwards [hs.tendsto_atTop.eventually tail] with a ha
    exact ha.symm
  have start : (g.compose out').Starts (B.clock ∘ s) :=
    starts.congr_clock (strict.comp hs) ev longer
  -- the inputs of the lower section
  have passiveC : C.retention.Passive := C.initial.passive_block
  obtain ⟨ordinary,transverse⟩ := Retention.passive_section_ordinary center cut both.2.2.1 passiveC
  have freeC : C.retention.free = (B.retention.compose q).free :=
    DFunLike.ext _ _ fun i => freePosition i
  have free : ∀ i, ((g.compose out').free (Fin.cast center.2.1.symm i)).val = (C.retention.free i).val := by
    rw [freeC]
    exact Retention.section_free_val center cut both.2.1
  have slots : ∀ i : Fin (S.d+1),
      ((g.compose out').slot (Fin.cast (congrArg Nat.succ center.2.2.1.symm) i)).val = (C.retention.slot i).val := by
    intro i
    rw [slotPosition]
    exact Retention.composed_slot_val center.2.2.1 g out' B.retention q gslots
      (fun j j' e => (qslots j j' e).trans (Retention.storeSelect_slot_val f admitted ok pos can ht out j').symm) i
  have aligned : ∀ a, (B.clock ∘ s) (((Retention.rightStored f admitted ok pos can).selectAnchors t ht).indexAt U
      cut.2.2.2.1 (U.indexAt E C.earlier a)) = U₀.indexAt S center.2.2.2.1 (C.index a) := by
    intro a
    rw [cutClock,centerClock]
    change B.clock (s (U.indexAt E C.earlier a)) = C.clock (U.indexAt E C.earlier a)
    exact congrFun clock.symm _
  exact of_sections L center cut (g.compose out') (B.clock ∘ s) start aligned ordinary transverse free slots
    w regular moderate power positive

/-- The physical width of a request whose comparison hits the physical
anchors on a clock is the last ordinary anchor of the physical chart on
that clock; when that anchor is negligible against a floor comparable with
the width of the request, it lies below every power of the width. -/
theorem small_of_hits {e r : ℕ} {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
    (R : LiftRequest X I L) {a : ℕ} (dimX : X.n = a+1) (pass : R.retention.Passive) {s : ℕ → ℕ}
    (hits : ∀ᶠ c in atTop, R.retention.project (I.anchors.point c) = X.anchors.point (s c))
    {w δ : ℕ → ℝ} (last : ∀ᶠ c in atTop, X.anchors.point (s c) (Fin.castAdd X.k (Fin.cast dimX.symm (Fin.last a))) = w c)
    (comp : ComparableLogs (R.width.current I ∘ I.anchors.point) δ) (neg : ∀ N : ℕ, ∀ᶠ c in atTop, |w c| ≤ δ c ^ N)
    (hρ : ∀ᶠ c in atTop, 0 < R.width.current I (I.anchors.point c) ∧ R.width.current I (I.anchors.point c) ≤ 1)
    (hδ : ∀ᶠ c in atTop, 0 < δ c ∧ δ c ≤ 1) :
    ∀ N : ℕ, ∀ᶠ j in atTop, |R.physicalWidth j| ≤ (R.width.current I (I.anchors.point j))^N := by
  intro N
  refine comp.le_pow_of_negligible (x := R.physicalWidth) (fun M => ?_) hρ hδ N
  filter_upwards [neg M,hits,last] with c h₁ h₂ h₃
  have read := R.retention.project_last pass dimX (I.anchors.point c) (Fin.cast R.augmented.1.symm (Fin.last J.n))
    (by simp only [Fin.coe_cast,Fin.val_last]; exact R.augmented.1.symm)
  change |I.anchors.point c (Fin.castAdd I.k (Fin.cast R.augmented.1.symm (Fin.last J.n)))| ≤ δ c ^ M
  rw [read,h₂,h₃]
  exact h₁

end Hilbert16.CleanRoom.LiftRequest

namespace Hilbert16.CleanRoom.Retention

#print axioms passive_section_ordinary
#print axioms section_free_val
#print axioms composed_slot_val
#print axioms storeSelect_slot_val
#print axioms sameInsertion.storeSelect
#print axioms Starts.hits
#print axioms sameInsertion.of_storeSelect
#print axioms composed_slot_through
#print axioms last_anchor_small
#print axioms Width.cast_exponent
#print axioms Segment.Plain.input_eq
#print axioms ambient_width_of_stored
#print axioms physical_map_of_stored
#print axioms LiftRequest.of_stored_replay
#print axioms LiftRequest.small_of_hits

end Hilbert16.CleanRoom.Retention
