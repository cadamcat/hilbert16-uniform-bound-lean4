import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ComposedCut
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The exact hits of the composed calculation

A calculation whose input map is, on its whole real domain, the input map of a
completed prefix after that of a response, and whose clock, nodes, free inputs
and names are the composed ones, hits the original anchors exactly.
Source: `05-elimination.tex:35–48,383–400,618–649,803–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X I E J I' D : Endpoint source}

/-- Exact hits through a composed input map.
Source: `05-elimination.tex:35–48,383–400,618–649`. -/
theorem Hits.of_composed (C : Segment X I E) (hitsC : C.Hits) (S : Segment E I' D) (hitsS : S.Hits)
    (V : Segment X J D)
    (map : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (S.input x))
    (clock : V.index = C.index ∘ S.index)
    (nodes : ∀ i, V.oldNode i = S.oldNode (C.oldNode i))
    (frees : ∀ j, V.oldFree j = S.oldFree (C.oldFree j))
    (names : ∀ (i : Fin (X.d+1)) (h : X.d ≤ D.d),
      (V.outputSlot i h).val = (S.outputSlot (C.outputSlot i hitsC.slots) hitsS.slots).val) :
    V.Hits := by
  refine
    { slots := hitsC.slots.trans hitsS.slots
      analytic := ?_
      inside := ?_
      current := ?_
      explicit := ?_
      values := ?_
      strict := ?_
      exact_hit := ?_ }
  · intro x hx
    have near : (C.input ∘ S.input) =ᶠ[𝓝 x] V.input := by
      filter_upwards [D.field.core.realDomain_open.mem_nhds hx] with y hy
      exact (map y hy).symm
    exact ((hitsC.analytic (S.input x) (hitsS.inside hx)).comp (hitsS.analytic x hx)).congr near
  · intro x hx
    rw [map x hx]
    exact hitsC.inside (hitsS.inside hx)
  · intro x hx i
    rw [nodes,hitsS.current x hx,map x hx]
    exact hitsC.current (S.input x) (hitsS.inside hx) i
  · intro x hx j
    rw [map x hx,frees,hitsC.explicit (S.input x) (hitsS.inside hx) j]
    exact hitsS.explicit x hx (C.oldFree j)
  · intro i x hx
    have slot : V.outputSlot i (hitsC.slots.trans hitsS.slots) =
        S.outputSlot (C.outputSlot i hitsC.slots) hitsS.slots := Fin.ext (names i _)
    rw [slot,hitsS.values _ x hx,map x hx]
    exact hitsC.values i (S.input x) (hitsS.inside hx)
  · rw [clock]
    exact hitsC.strict.comp hitsS.strict
  · intro a
    rw [map _ (D.anchors.admissible a),hitsS.exact_hit,hitsC.exact_hit,clock]
    rfl

end Segment

private theorem heq_apply_val {a a' c c' : ℕ} (ha : a = a') (hc : c = c')
    {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (h : HEq f g) (y : Fin a) :
    (f y).val = (g (Fin.cast ha y)).val := by
  subst ha hc
  rw [eq_of_heq h]
  rfl

/-- The nodes and free inputs of the replayed prefix followed by the response
are those of the prefix read through the response. -/
theorem composed_nodes_frees {X I E J I' E' D : Endpoint source}
    (C : Segment X I E) (S : Segment E I' E') (q : Retention I J) (insertion : S.retention.sameInsertion q)
    (V : Segment X J I') (ret : V.retention = C.retention.compose q) (R : Segment E' E' D) :
    (∀ i, ((V.extend S.suffix).extend R).oldNode i = (S.extend R).oldNode (C.oldNode i)) ∧
      ∀ j, ((V.extend S.suffix).extend R).oldFree j = (S.extend R).oldFree (C.oldFree j) := by
  have read : ((V.extend S.suffix).extend R).retention = C.retention.compose q := ret
  constructor
  · intro i
    apply Fin.ext
    unfold Segment.oldNode
    rw [read]
    simp only [Fin.val_cast]
    exact heq_apply_val C.sameFlag V.sameFlag insertion.1 (C.retention.node i)
  · intro j
    apply Fin.ext
    unfold Segment.oldFree
    rw [read]
    simp only [Fin.val_cast]
    exact heq_apply_val C.sameFree V.sameFree insertion.2.1 (C.retention.free j)

set_option backward.isDefEq.respectTransparency false in
/-- After one product cut of the final chart, the response and the replayed
prefix followed by the response hit their anchors exactly, through the composed
input map and on the composed clock.
Source: `05-elimination.tex:35–58,254–269,383–400,618–649,803–816`. -/
theorem composed_cut_hits {X I E J I' E' : Endpoint source}
    (C : Segment X I E) (hitsC : C.Hits) (S : Segment E I' E') (hitsS : S.Hits)
    (pass : S.retention.Passive) {skip : ℕ} (receipt : S.retention.StageReceipts skip)
    (selected : ∀ i < skip, I'.instructions[i]? = some .select)
    (primitive : S.retention.FrontStart)
    (before : J.Earlier I') (q : Retention I J) (t : ℕ → ℕ) (insertion : S.retention.sameInsertion q)
    (length : J.path.length = I.path.length + skip) (full : I'.path.length = E.path.length + skip)
    (clock : ∀ᶠ a in atTop, t (J.indexAt I' before a) = I.indexAt E C.earlier (S.clock a))
    (countQ : I.d = J.d) (countP : E.d = I'.d)
    (V : Segment X J I') (ret : V.retention = C.retention.compose q) (vclock : V.clock = C.clock ∘ t) :
    ∃ (N : ℕ) (O : Set (Space E'.n)) (Wf : Set (Space E'.k)) (cut : Stage.cuttable E'.slots O Wf)
      (keep : ∀ a, E'.anchors.point (a+N) ∈ productSet O Wf),
      (S.extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).Hits ∧
      ((V.extend S.suffix).extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).Hits ∧
      (∀ x ∈ (E'.selectedCut (fun _ _ h => Nat.add_lt_add_right h N) cut keep).endpoint.field.core.realDomain,
        ((V.extend S.suffix).extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).input x =
          C.input ((S.extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).input x)) ∧
      ((V.extend S.suffix).extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).index =
        C.index ∘ (S.extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).index := by
  obtain ⟨N,O,Wf,cut,keep,map,index⟩ :=
    replayed_cut C S hitsS pass receipt selected primitive before q t insertion length full clock V ret vclock
  let hs : StrictMono (fun a => a+N) := fun _ _ h => Nat.add_lt_add_right h N
  let R := E'.readingSegment hs cut keep
  have hitsS' : (S.extend R).Hits :=
    Segment.Hits.extend hitsS (E'.readingSegment_hits hs cut keep) (E'.readingSegment_plain hs cut keep)
  obtain ⟨nodes,frees⟩ := composed_nodes_frees C S q insertion V ret R
  have names : ∀ (i : Fin (X.d+1)) (h : X.d ≤ (E'.selectedCut hs cut keep).endpoint.d),
      (((V.extend S.suffix).extend R).outputSlot i h).val =
        ((S.extend R).outputSlot (C.outputSlot i hitsC.slots) hitsS'.slots).val := by
    intro i h
    unfold Segment.outputSlot
    simp only [Fin.coe_castLE]
    have read : ((V.extend S.suffix).extend R).retention = C.retention.compose q := ret
    have readS : (S.extend R).retention = S.retention := rfl
    rw [read,readS]
    show (q.slot (C.retention.slot i)).val =
      (S.retention.slot (Fin.castLE (Nat.succ_le_succ C.earlier.d_le) (C.retention.slot i))).val
    rw [q.slot_eq_cast countQ,S.retention.slot_eq_cast countP]
    simp
  exact ⟨N,O,Wf,cut,keep,hitsS',
    Segment.Hits.of_composed C hitsC (S.extend R) hitsS' _ map index nodes frees names,map,index⟩

#print axioms Segment.Hits.of_composed
#print axioms composed_nodes_frees
#print axioms composed_cut_hits

end Hilbert16.CleanRoom
