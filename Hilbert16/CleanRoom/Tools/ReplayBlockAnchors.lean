import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.TraceMaps
/-! # The anchors of a block replayed on an admitted chart

Let a block run from `W` to a later chart `W'` and keep its anchors along
the indices which the replay reads. Its
replay on a chart `J` compared with `W` ends at a chart `K` compared with
`W'`. The input map from `K` back to `J` then carries the anchors of `K` to
those of `J`: on the inputs retained from `W` through the commuting input
maps of the replay and the kept anchors of the block, and on the added
inputs because the replay keeps them at the anchors of `J`. Corrections of
the block are allowed.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:233–262,383–401,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replay of a block which keeps its anchors along the indices which the
replay reads keeps the anchors of the replaying chart. -/
theorem Retention.Trace.anchorsKept_of_block {W W' J K : Endpoint source} (hW : W.Earlier W')
    {p : Retention W J} {out : Retention W' K} {is js : List Instruction}
    (trace : p.Trace out is js) (g : J.Earlier K) {s sub : ℕ → ℕ} (keptW : W.AnchorsKeptAlong W' hW sub)
    (hitsJ : ∀ᶠ a in atTop, p.project (J.anchors.point a) = W.anchors.point (s a))
    (hitsK : ∀ᶠ a in atTop, out.project (K.anchors.point a) = W'.anchors.point (sub a))
    (clock : ∀ᶠ a in atTop, W.indexAt W' hW (sub a) = s (J.indexAt K g a))
    (keep : out.KeepsAddedAt J (J.indexAt K g)) (pass : p.Passive) (passOut : out.Passive)
    (ins : out.sameInsertion p) :
    J.AnchorsKept K g := by
  have maps := trace.maps hW g
  have size : K.n - W'.n = J.n - W.n := ins.2.2.2.symm
  obtain ⟨_,hkJ⟩ := g.counts
  obtain ⟨_,hkW⟩ := hW.counts
  have fresh : out.freshFree = p.freshFree := fresh_eq_of_heq hkW.symm hkJ.symm ins.2.1.symm
  have admitted : ∀ᶠ a in atTop, out.FreeAdmitted (K.anchors.point a) := by
    filter_upwards [hitsK] with a ha
    unfold Retention.FreeAdmitted
    rw [ha]
    exact ((W'.field.core.real_domain_product _).mp (W'.anchors.admissible _)).2
  have hitJ := (Endpoint.indexAt_strictMono g).tendsto_atTop.eventually hitsJ
  unfold Endpoint.AnchorsKept
  filter_upwards [hitsK,hitJ,clock,maps K.anchors,admitted,keptW] with
    a hk hj hc cmp adm kw
  apply p.eq_of_project_eq
  · calc p.project (J.inputAt K g (K.anchors.point a))
        = W.inputAt W' hW (out.project (K.anchors.point a)) := (cmp adm).self_of_nhds
      _ = W.inputAt W' hW (W'.anchors.point (sub a)) := by rw [hk]
      _ = W.anchors.point (W.indexAt W' hW (sub a)) := kw
      _ = W.anchors.point (s (J.indexAt K g a)) := by rw [hc]
      _ = p.project (J.anchors.point (J.indexAt K g a)) := hj.symm
  · intro i outside
    have small : i.val < J.n - W.n := (pass.ordinary_not_range i).mp outside
    let i' : Fin K.n := ⟨i.val,by omega⟩
    have outside' : i' ∉ range out.ordinary := (passOut.ordinary_not_range i').mpr (by
      change i.val < K.n - W'.n
      omega)
    rw [trace.firstInputs g _ i i' rfl small]
    exact (keep a).2.1 i' i rfl outside'
  · intro i outside
    let i' : Fin K.k := ⟨i.val,hkJ ▸ i.isLt⟩
    have freshI : i.val ∈ p.freshFree := fun j hj => outside ⟨j,Fin.ext hj⟩
    have outside' : i' ∉ range out.free := by
      rintro ⟨j,hj⟩
      rw [← fresh] at freshI
      exact freshI j (congrArg Fin.val hj)
    rw [Endpoint.inputAt_free_at g _ i i' rfl]
    exact (keep a).2.2 i' i rfl outside'

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart replays a block which keeps its anchors along its clock
and whose corrections follow selections up to cuts, operation by operation, as
an admitted chart; the replay keeps the anchors of the admitted chart. -/
theorem Retention.Admitted.replay_block_kept [flag : Retention.StoreFlag] {W W' J : Endpoint source} (past : W.Earlier W')
    {p : Retention W J} {v : ℕ → ℕ} (hv : StrictMono v) (keptW : W.AnchorsKeptAlong W' past v)
    (h : p.Admitted (W.indexAt W' past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (paired : Instruction.SelectsBeforeCorrectionsUpToCuts (W'.instructions.drop W.path.length)) :
    Reached source fun K => ∃ (out : Retention W' K) (w : ℕ → ℕ),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt J w ∧
      p.ClosesTo out (W.indexAt W' past ∘ v) (v ∘ w) ∧
      ∃ g : J.Earlier K, J.indexAt K g = w ∧ J.AnchorsKept K g ∧
        ∃ js, p.Trace out (W'.instructions.drop W.path.length) js := by
  apply Reached.elim (Retention.Admitted.replay_paired_cuts past hv h calculus arrays paired)
  rintro K ⟨out,w,hw,adm,ins,keep,⟨g,time⟩,closedOut,js,trace⟩
  have keep' : out.KeepsAddedAt J (J.indexAt K g) := by
    rw [time]
    exact keep
  have kept := trace.anchorsKept_of_block past g (s := W.indexAt W' past ∘ v) (sub := v ∘ w)
    (keptW.comp hw.tendsto_atTop) h.stage.2.1 adm.stage.2.1 (Eventually.of_forall fun a => by rw [time]; rfl)
    keep' h.passive adm.passive ins
  exact K.reached _ ⟨out,w,hw,adm,ins,keep,closedOut,g,time,kept,js,trace⟩

#print axioms Retention.Trace.anchorsKept_of_block
#print axioms Retention.Admitted.replay_block_kept

end Hilbert16.CleanRoom
