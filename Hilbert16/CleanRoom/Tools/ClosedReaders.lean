import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.CalibrationReplayTrace
import Hilbert16.CleanRoom.Tools.ClosedBlocks
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.ComposedRecords
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The replayed prefix read change by change

The replay of a prefix on a closed start pairs each old change with a partner
and puts quiet changes between: selections, cuts and stores. A quiet change
holds no restriction, no promotion and no shape, so the replayed list has no
restriction, as many promotions as the old one, and the traces of the partners.
The inputs added by the start of the response are kept by the replayed list,
and every input which the prefix stores is stored by the partner of its store.
Source: `05-elimination.tex:84–118,233–269,793–816,935–937`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed start is the unchanged chart or a start at its stage with a closed
pairing of the two paths. -/
theorem Retention.Closed.unchanged_or_stage {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (h : p.Closed s strict) :
    (∃ _ : X = D, HEq p (Retention.identity X) ∧ s = id) ∨
      (p.FrontStage s ∧ Retention.ClosedPairs p s true true X.path D.path strict) := by
  cases h with
  | unchanged X => exact .inl ⟨rfl, HEq.rfl, rfl⟩
  | stage here pairs => exact .inr ⟨here, pairs⟩

/-- A replayed list holds no restriction when the old one holds none. -/
theorem Change.noRestriction_of_paired {m k e M K : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (rp : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds)
    (whole : ∀ l, .restrict l ∉ cs) : ∀ l, .restrict l ∉ ds := by
  intro l mem
  rcases rp.target_mem _ mem with q | ⟨x, hx, r⟩
  · exact q
  · have single := Change.noRestriction_of_matched_instructions (e := e) (R := LiftedReplay source e f)
      (List.Forall₂.cons r .nil) (fun h => h.1.1)
      (fun l' h' => whole l' ((List.mem_singleton.mp h') ▸ hx))
    exact single l (List.mem_singleton_self _)

/-- A replayed list has as many promotions as the old one. -/
theorem Segment.promotionCount_of_paired {X I E X' I' E' : Endpoint source} (B : Segment X I E)
    (C : Segment X' I' E') {e : ℕ} {f : Fin I.k ↪o Fin I'.k}
    (rp : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet B.changes C.changes) :
    C.promotionCount = B.promotionCount := by
  have key : ∀ {M K M' K' : ℕ} {f : Fin K' ↪o Fin K} (cs : List (Change M' K')) (ds : List (Change M K)),
      Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds →
        (ds.filter Change.isPromotion).length = (cs.filter Change.isPromotion).length := by
    intro M K M' K' f cs ds h
    induction h with
    | nil => rfl
    | pair r _ ih =>
      rw [List.filter_cons, List.filter_cons, ← r.1.2.2.1]
      split <;> simp [ih]
    | @quiet y _ _ q _ ih =>
      have off : y.isPromotion = false := by
        cases y <;> first | rfl | exact False.elim q
      rw [List.filter_cons, off]
      simpa using ih
  have hC : C.promotionCount = (C.changes.filter Change.isPromotion).length :=
    congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  have hB : B.promotionCount = (B.changes.filter Change.isPromotion).length :=
    congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  rw [hC, hB]
  exact key _ _ rp

/-- The partners of the whole old list read the traces of the replayed list. -/
theorem Retention.PairedPaths.partners_preserve {m k e M K : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (rp : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds) :
    ∃ zs : List (Change M K), List.Forall₂ (LiftedReplay source e f) cs zs ∧
      ∀ u v, Change.preserves ds u v ↔ Change.preserves zs u v := by
  obtain ⟨zs, fa, eq⟩ := rp.subsequence
  refine ⟨zs, fa, fun u v => ?_⟩
  unfold Change.preserves
  rw [eq Change.shape fun _ h => Change.shape_of_quiet h]

private theorem range_heq_cast' {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin c) :
    y ∈ range f ↔ Fin.cast hc y ∈ range g := by
  subst ha hc
  rw [eq_of_heq h]
  simp

open Retention in
/-- The inputs which the start of a response added are kept by the prefix
replayed change by change, and they are not retained inputs of the replay.
Source: `05-elimination.tex:100–118,233–269,793–816`. -/
theorem replayed_added_inputs_paired {X I E J K : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (p : Retention E K) (q : Retention I J)
    (pass : p.Passive) (insertion : p.sameInsertion q) (start : C.retention = B.retention.compose q)
    (rp : PairedPaths (LiftedReplay source (K.n-E.n) q.free) Change.Quiet B.changes C.changes) :
    ∀ j ∉ range p.position, ∃ l ∉ range C.retention.position,
      Change.preserves C.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  obtain ⟨zs, pairs, transfer⟩ := rp.partners_preserve
  have kI : I.k = E.k := B.sameFree
  have kJ : J.k = K.k := C.sameFree
  have qpass := insertion.2.2.1
  have size := insertion.2.2.2
  have leJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have leK : E.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  intro j fresh
  rw [start]
  induction j using Fin.addCases with
  | left o =>
    have small : o.val < K.n - E.n := by
      by_contra! big
      apply fresh
      refine ⟨Fin.castAdd E.k ⟨o.val - (K.n - E.n),by omega⟩,?_⟩
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [pass.1]
      simp only
      omega
    let l : Fin (J.n+J.k) := Fin.castAdd J.k ⟨o.val,by omega⟩
    refine ⟨l,not_mem_range_compose_position ?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [l,Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_castAdd] at val
        rw [qpass.1] at val
        omega
      | right g =>
        simp only [l,Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
    · simp only [l,InputPlace.ofIndex_left]
      exact (transfer _ _).mpr
        (LiftedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) small)
  | right f =>
    have notFree : f ∉ range p.free := by
      rintro ⟨g,rfl⟩
      exact fresh ⟨Fin.natAdd E.n g,by simp [Retention.position]⟩
    let f' : Fin J.k := Fin.cast kJ.symm f
    have notQ : f' ∉ range q.free := by
      rw [range_heq_cast' kI kJ insertion.2.1 f']
      simpa [f'] using notFree
    refine ⟨Fin.natAdd J.n f',not_mem_range_compose_position ?_,?_⟩
    · rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd] at val
        omega
      | right g =>
        simp only [Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd] at val
        exact notQ ⟨g,Fin.ext (by omega)⟩
    · have kept := (transfer _ _).mpr
        (LiftedResidual.preserves_added_free (pairs.imp fun _ _ h => h.2.1) f' notQ)
      simpa [InputPlace.ofIndex,f'] using kept

/-- The prefix replayed change by change, followed by the response, is an
admissible calculation. Source: `05-elimination.tex:51–55,100–118,233–269,793–816`. -/
theorem replayed_extend_valid_paired {X I E J K E' : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (S : Segment E K E') (q : Retention I J)
    (pass : S.retention.Passive) (insertion : S.retention.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (rp : Retention.PairedPaths (LiftedReplay source (K.n-E.n) q.free) Change.Quiet B.changes C.changes)
    (active : 0 < B.shape.length)
    (first : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (second : ∀ j c, S.changes[j]? = some c → S.validChange j c) :
    ∀ j c, (C.extend S.suffix).changes[j]? = some c → (C.extend S.suffix).validChange j c := by
  have shapes := rp.filterMap_length Change.shape Change.shape
    (fun c d h => by
      have iso := h.1.2.1
      cases hc : c.shape <;> cases hd : d.shape <;> rw [hc, hd] at iso <;> first | rfl | simp at iso)
    (fun _ h => Change.shape_of_quiet h)
  apply Segment.extend_valid_retested C S _ first second
    (replayed_added_inputs_paired B C S.retention q pass insertion start rp)
  unfold Segment.shape at active ⊢
  omega

open Retention in
/-- The composed calculation stores every input which it added: an input added
by the start of the response is stored by the response, and an input added by
the start of the prefix is stored by the partner of its store.
Source: `05-elimination.tex:84–98,108–118,233–269,935–937`. -/
theorem composed_storesRecords_along {X I E J K E' : Endpoint source}
    (B : Segment X I E) (C : Segment X J K) (S : Segment E K E') (q : Retention I J)
    {s σ : ℕ → ℕ} (rep : S.retention.ReplayedAlong s q B C σ)
    (pass : S.retention.Passive) (insertion : S.retention.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (old : B.StoresRecords) (new : S.StoresRecords) :
    (C.extend S.suffix).StoresRecords := by
  have whole := rep.2.2.2.1 B.changes.length le_rfl
  rw [List.take_length, rep.2.1, List.take_length] at whole
  obtain ⟨zs, pairs, transfer⟩ := whole.partners_preserve
  have qpass := insertion.2.2.1
  have size := insertion.2.2.2
  have leJ : I.n ≤ J.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have leK : E.n ≤ K.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding S.retention.ordinary
  intro j fresh
  change Fin.castAdd J.k j ∉ range C.retention.position at fresh
  rw [start] at fresh
  by_cases small : j.val < K.n - E.n
  · let j' : Fin K.n := ⟨j.val,by omega⟩
    have fresh' : Fin.castAdd K.k j' ∉ range S.retention.position := by
      rintro ⟨y,hy⟩
      induction y using Fin.addCases with
      | left i =>
        simp only [Retention.position,Fin.addCases_left] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_castAdd,j'] at val
        rw [pass.1] at val
        omega
      | right g =>
        simp only [Retention.position,Fin.addCases_right] at hy
        have val := congrArg Fin.val hy
        simp only [Fin.val_natAdd,Fin.val_castAdd,j'] at val
        omega
    obtain ⟨t,d,l,z,stored,kept⟩ := new j' fresh'
    refine ⟨C.changes.length + t,d,l,z,?_,?_⟩
    · rw [Segment.extend_getElem?_tail]
      have read : S.suffix.changes[t]? =
          some (Change.store (PacketFormula.ordinary z : PacketFormula d l K.m K.k)) := stored
      rw [read,Option.map_some,Change.cast_store_ordinary]
    · rw [Segment.extend_changes,List.take_length_add_append,← List.map_take]
      apply Change.preserves_append _ _
        ((transfer _ _).mpr (LiftedRetestedChange.preserves_added_ordinary (pairs.imp fun _ _ h => h.1) small))
      exact (Change.preserves_cast _ _ _ _ _).mpr kept
  · let i : Fin I.n := ⟨j.val - (K.n - E.n),by omega⟩
    have image : Fin.castAdd J.k j = q.position (Fin.castAdd I.k i) := by
      simp only [Retention.position,Fin.addCases_left]
      congr 1
      apply Fin.ext
      rw [qpass.1]
      simp only [i]
      omega
    have fresh' : Fin.castAdd I.k i ∉ range B.retention.position := by
      rintro ⟨y,hy⟩
      apply fresh
      refine ⟨y,?_⟩
      rw [Retention.compose_position,Function.comp_apply,hy,image]
    obtain ⟨t,d,l,z,stored,kept⟩ := old i fresh'
    have ht := (List.getElem?_eq_some_iff.mp stored).1
    obtain ⟨hσ, pair, _⟩ := rep.2.2.1 t ht
    have left : B.changes[t] = Change.store (PacketFormula.ordinary z : PacketFormula d l I.m I.k) :=
      (List.getElem?_eq_some_iff.mp stored).2
    rw [left] at pair
    obtain ⟨z',val,eq⟩ := pair.1.store_ordinary
    obtain ⟨ws, pre, iff⟩ := rep.partners ht.le
    have shifted := Change.preserves_shifted_ordinary (e := K.n - E.n)
      (pre.imp fun _ _ h => fun i j old => h.1.keeps_shifted h.2.1 i j old) kept
    have hv : K.n - E.n + i.val = j.val := by simp only [i]; omega
    rw [← val, hv] at shifted
    refine ⟨σ t,d,K.n - E.n + l,z',?_,?_⟩
    · rw [Segment.extend_getElem? _ _ hσ, List.getElem?_eq_getElem hσ]
      exact congrArg some eq
    · rw [Segment.extend_changes,List.take_append_of_le_length hσ.le]
      exact (iff _ _).mpr shifted

#print axioms Retention.Closed.unchanged_or_stage
#print axioms Change.noRestriction_of_paired
#print axioms Segment.promotionCount_of_paired
#print axioms Retention.PairedPaths.partners_preserve
#print axioms replayed_added_inputs_paired
#print axioms replayed_extend_valid_paired
#print axioms composed_storesRecords_along

end Hilbert16.CleanRoom
