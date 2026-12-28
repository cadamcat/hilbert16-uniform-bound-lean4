import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AdmittedRegularStart
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.TraceChangeLift
/-! # The anchors of the active block replayed on an admitted chart

The replay of the active block on an admitted chart reads the anchors of
its end back to the anchors of the admitted chart: the retained part
through the exact hits of the original block, the added ordinary and the
free coordinates unchanged along the replay.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–262,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replay of a plain block with exact hits on an admitted chart keeps
the anchors of that chart. -/
theorem Segment.admitted_replay_anchorsKept (B : Segment X X W) (hits : B.Hits)
    (C : Segment X J K) (p : Retention W K) (s : ℕ → ℕ) (stage : p.SameStage s)
    (start : C.retention.SameStage C.clock) (pass : C.retention.Passive)
    (clock : ∀ᶠ a in atTop, C.index a = B.index (s a))
    (compare : p.AlongFree (fun x => C.input x = B.input (p.project x)))
    {js : List Instruction} (trace : C.retention.Trace p (W.instructions.drop X.path.length) js)
    (allowed : ∀ j ∈ js, j.KeepsRoom) :
    J.AnchorsKept K C.earlier := by
  have size : K.n - W.n = J.n - X.n := trace.size
  have noAdj : ∀ i ∈ K.instructions.drop J.instructions.length, i ≠ Instruction.adjust := by
    rw [trace.instructions.1,List.drop_left]
    intro i hi bad
    have := allowed i hi
    rw [bad] at this
    exact this
  obtain ⟨eq,read⟩ := Endpoint.anchor_free_of C.earlier noAdj
  obtain ⟨freeEq,freeRead⟩ := Endpoint.inputAt_free C.earlier
  have admitted : ∀ᶠ a in atTop, p.FreeAdmitted (K.anchors.point a) := by
    filter_upwards [stage.2.1] with a ha
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((W.field.core.real_domain_product _).mp (W.anchors.admissible _)).2
  have hitJ := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.2.1
  unfold Endpoint.AnchorsKept
  filter_upwards [stage.2.1,hitJ,clock,compare K.anchors,admitted] with a hk hj hc cmp adm
  apply C.retention.eq_of_project_eq
  · calc C.retention.project (J.inputAt K C.earlier (K.anchors.point a))
        = C.input (K.anchors.point a) := rfl
      _ = B.input (p.project (K.anchors.point a)) := (cmp adm).self_of_nhds
      _ = B.input (W.anchors.point (s a)) := by rw [hk]
      _ = X.anchors.point (B.index (s a)) := hits.exact_hit (s a)
      _ = X.anchors.point (C.index a) := by rw [hc]
      _ = C.retention.project (J.anchors.point (J.indexAt K C.earlier a)) := hj.symm
  · intro i fresh
    have small : i.val < J.n - X.n := (pass.ordinary_not_range i).mp fresh
    let i' : Fin K.n := ⟨i.val,by omega⟩
    rw [trace.firstInputs C.earlier _ i i' rfl small,trace.firstAnchors allowed C.earlier a i i' rfl small]
  · intro i _
    let l : Fin K.k := Fin.cast eq i
    have value := read a l
    have input := freeRead (K.anchors.point a) l
    have same : Fin.cast eq.symm l = i := Fin.ext rfl
    have same' : Fin.cast freeEq.symm l = i := Fin.ext rfl
    rw [same] at value
    rw [same'] at input
    exact input.trans value.symm

#print axioms Segment.admitted_replay_anchorsKept

end Hilbert16.CleanRoom
