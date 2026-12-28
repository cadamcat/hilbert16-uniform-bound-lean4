import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The added free inputs of the anchors along a retested start

The corrections of a retested start keep the inputs which it adds, and every
other step reads the free inputs of its end exactly. So each free input which
the start adds has the same value at the anchors of every earlier stage of the
start and at the anchors of the start itself.
Source: `05-elimination.tex:383–401,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Along a retested start whose corrections keep its added inputs, the free
inputs which the start adds pass from every earlier stage to the start. -/
theorem Segment.CorrectionsKeepAdded.passesFresh {Z I V W : Endpoint source} {B : Segment Z I V}
    (h : B.CorrectionsKeepAdded) (hW : W.Earlier I) :
    W.PassesAdded I hW 0 B.retention.freshFree := by
  have le : W.path.length ≤ I.path.length := by
    have read := congrArg List.length hW.instructions_eq
    simp only [List.length_take,Endpoint.instructions,List.length_map] at read
    omega
  have steps := I.passesAdded_steps (p := W.path.length) (e := 0) (fresh := B.retention.freshFree)
    (I.path.length - W.path.length) (by omega) (fun _ _ _ => Nat.zero_le _)
    (fun _ _ _ _ _ _ _ _ _ _ _ small => absurd small (Nat.not_lt_zero _))
    (fun c _ _ read a => ⟨fun _ _ _ small => absurd small (Nat.not_lt_zero _), (h c read a).2⟩)
  exact steps.congr hW.atStep_length (by rw [Nat.add_sub_cancel' le, I.atStep_length]) hW

/-- The free inputs added by a retested start are those of the anchors of
each of its earlier stages. -/
theorem Segment.CorrectionsKeepAdded.fresh_anchors {Z I V W : Endpoint source} {B : Segment Z I V}
    (h : B.CorrectionsKeepAdded) (hW : W.Earlier I) (a : ℕ) (j : Fin W.k) (j' : Fin I.k)
    (hj : j'.val = j.val) (fresh : j.val ∈ B.retention.freshFree) :
    I.anchors.point a (Fin.natAdd I.n j') = W.anchors.point (W.indexAt I hW a) (Fin.natAdd W.n j) :=
  (h.passesFresh hW).2.2.2 a j j' hj fresh

/-- Two order embeddings which agree up to the identification of their counts
have the same values. -/
theorem embedding_val_of_heq {a a' c c' : ℕ} (ha : a = a') (hc : c = c') {f : Fin a ↪o Fin c}
    {g : Fin a' ↪o Fin c'} (h : HEq f g) (j : Fin a) : (g (Fin.cast ha j)).val = (f j).val := by
  subst ha hc
  rw [← eq_of_heq h]
  rfl

/-- The free inputs of the anchors of an earlier stage `J` of a retested start
`I'` are those of the anchors of the start, when `J` starts at a stage `X'` of
the old chart whose anchors keep their free inputs up to the old chart `D`,
at the clock of the start. The retained free inputs are read through the two
projections, the added ones are kept by the corrections of the start. -/
theorem Segment.free_anchors_of_replay {X' J D I' V' : Endpoint source} {q : Retention X' J}
    {t : ℕ → ℕ} (qs : q.Starts t) (B : Segment D I' V') (keeps : B.CorrectionsKeepAdded)
    (ins : B.retention.sameInsertion q) (h : J.Earlier I') (g : X'.Earlier D)
    (clock : ∀ᶠ b in atTop, t (J.indexAt I' h b) = X'.indexAt D g (B.clock b))
    (kept : ∀ᶠ c in atTop, ∀ (j : Fin X'.k) (j' : Fin D.k), j'.val = j.val →
      X'.anchors.point (X'.indexAt D g c) (Fin.natAdd X'.n j) = D.anchors.point c (Fin.natAdd D.n j')) :
    ∀ᶠ b in atTop, ∀ (j : Fin J.k) (j' : Fin I'.k), j'.val = j.val →
      J.anchors.point (J.indexAt I' h b) (Fin.natAdd J.n j) = I'.anchors.point b (Fin.natAdd I'.n j') := by
  have hk : X'.k = D.k := g.counts.2
  have hk' : I'.k = J.k := h.counts.2.symm
  filter_upwards [clock, (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually qs.project_anchors,
    B.initial.project_anchors, B.clock_strict.tendsto_atTop.eventually kept] with b hc hq hB hkept
  intro j j' hj
  by_cases r : ∃ i, q.free i = j
  · obtain ⟨i, rfl⟩ := r
    let iD : Fin D.k := Fin.cast hk i
    have same : (q.free (Fin.cast hk.symm iD)).val = (B.retention.free iD).val :=
      embedding_val_of_heq hk.symm hk' ins.2.1.symm iD
    have back : Fin.cast hk.symm iD = i := by simp [iD]
    rw [back] at same
    have readJ : J.anchors.point (J.indexAt I' h b) (Fin.natAdd J.n (q.free i)) =
        X'.anchors.point (t (J.indexAt I' h b)) (Fin.natAdd X'.n i) := by
      have e := congrFun hq (Fin.natAdd X'.n i)
      simpa only [Retention.project, Fin.append_right] using e
    have readI : I'.anchors.point b (Fin.natAdd I'.n (B.retention.free iD)) =
        D.anchors.point (B.clock b) (Fin.natAdd D.n iD) := by
      have e := congrFun hB (Fin.natAdd D.n iD)
      simpa only [Retention.project, Fin.append_right] using e
    have pos : j' = B.retention.free iD := Fin.ext (hj.trans same)
    rw [readJ, hc, hkept i iD rfl, pos, readI]
  · have fresh : j.val ∈ B.retention.freshFree := by
      intro i' eq
      apply r
      refine ⟨Fin.cast hk.symm i', Fin.ext ?_⟩
      rw [embedding_val_of_heq hk.symm hk' ins.2.1.symm i']
      exact eq
    exact (keeps.fresh_anchors h b j j' hj fresh).symm

#print axioms Segment.CorrectionsKeepAdded.passesFresh
#print axioms Segment.CorrectionsKeepAdded.fresh_anchors
#print axioms Segment.free_anchors_of_replay

end Hilbert16.CleanRoom
