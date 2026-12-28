import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.FreeReplayAdvance
import Hilbert16.CleanRoom.Tools.FreeReplaySuffix
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Replaying a continuation from an admitted chart

A chart which replays the start of a continuation without corrections
replays the whole continuation, on a further cofinal selection of its
anchors. Its added inputs keep their values.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The added inputs of a chart keep their own values. -/
theorem Retention.keepsAdded_self {E D : Endpoint source} (p : Retention E D) : p.KeepsAddedAt D id := by
  intro a
  refine ⟨rfl,?_,?_⟩
  · intro i l eq _
    rw [show i = l from Fin.ext eq]
    rfl
  · intro i l eq _
    rw [show i = l from Fin.ext eq]
    rfl

theorem Retention.Replays.freeData {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    (h : p.Replays s) : p.FreeReplayData D s id :=
  ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,p.keepsAdded_self⟩

theorem Retention.FreeReplayData.replays {E D J : Endpoint source} {p : Retention E D} {s t : ℕ → ℕ}
    (h : p.FreeReplayData J s t)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    p.Replays s :=
  ⟨h.passive,h.stage,h.room,h.background,h.steps,h.hits,primitive⟩

/-- The primitive comparison of the first charts passes to every later
comparison with the same insertion. -/
theorem Retention.primitive_transport {E E' D V : Endpoint source}
    (hE : E.first = E'.first) (hD : D.first = V.first) {p : Retention E D} {out : Retention E' V}
    (same : out.sameInsertion p)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (g : Retention E'.first V.first) (u : ℕ → ℕ), g.Primitive u ∧ out.sameInsertion g := by
  obtain ⟨g,u,hg,ins⟩ := primitive
  rw [← hE,← hD]
  exact ⟨g,u,hg,Retention.sameInsertion_trans same ins⟩

set_option backward.isDefEq.respectTransparency false in
/-- Replay a continuation without corrections from a replaying chart,
operation by operation. -/
theorem Retention.Replays.replay {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Replays (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (noAdjust : ∀ c ∈ E.instructions.drop I.path.length, c ≠ .adjust) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Replays (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧ ∃ js, p.Trace out (E.instructions.drop I.path.length) js := by
  apply Reached.elim (past.replay_free_suffix p calculus arrays noAdjust hv h.freeData)
  rintro V ⟨out,w,same,data,⟨g,time⟩,js,trace⟩
  have hw : StrictMono w := time ▸ Endpoint.indexAt_strictMono g
  exact V.reached _ ⟨out,w,hw,
    data.replays (Retention.primitive_transport past.first_eq g.first_eq same h.primitive),
    same,data.added,⟨g,time⟩,js,trace⟩

#print axioms Retention.Replays.replay

/-- The width condition reads a position only through its chart and
its operation. -/
theorem Position.storesWidth_of_same {N N' : ℕ} {c : Position source N} {c' : Position source N'}
    (hb : c'.before = c.before) (hi : c'.instruction = c.instruction) (h : c'.StoresWidth) :
    c.StoresWidth := by
  rcases c with ⟨b,i,f,s⟩
  rcases c' with ⟨b',i',f',s'⟩
  simp only at hb hi
  subst hb hi
  exact h

/-- A replayed operation stores a name only at the position of the
replayed old name, so the further stores are those of the earlier
comparison. -/
theorem Retention.StepRecord.extraStores {E D E₁ V : Endpoint source} {p : Retention E D}
    {q : Retention E₁ V} {i j : Instruction} (actual : ActualStep E E₁ i)
    (record : p.StepRecord q i j) (widths : p.ExtraStoresWidths) : q.ExtraStoresWidths := by
  obtain ⟨step,act,_,_,old,new,_⟩ := record
  intro c hc d n m k f hf fresh
  rcases act.earlier.path_mem_of_step act.instructions hc with ⟨c',mem,hb,hi⟩ | ⟨hb,hi⟩
  · apply Position.storesWidth_of_same hb hi
    refine widths c' mem f (hi.trans hf) ?_
    rintro ⟨x,hx⟩
    obtain ⟨y,_,hy⟩ := old x
    exact fresh ⟨y,hy.trans hx⟩
  · exfalso
    have hj : j = .absorb f := hi.symm.trans hf
    rcases step with ⟨f₀,hi₀,hj₀⟩ | ⟨_,_,_,_,_,hj₀,_⟩ | ⟨_,_,_,hj₀⟩ | ⟨_,_,_,_,_,hj₀,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,_,hj₀,_⟩ | ⟨_,_,_,_,_,hj₀,_,_⟩ | ⟨_,hj₀⟩ | ⟨_,hj₀⟩
    · have count : E₁.d = E.d+1 := actual.names_absorb hi₀
      obtain ⟨hd,_,_,_,_⟩ := Instruction.absorb.inj (hj₀.symm.trans hj)
      let y : Fin (E₁.d+1) := ⟨E.d+1,by omega⟩
      have read := new y (by change E.d < E.d+1; omega)
      apply fresh
      refine ⟨y,?_⟩
      change (q.slot y).val = d
      rw [read]
      change D.d + (E.d+1-E.d) = d
      omega
    all_goals (rw [hj₀] at hj; cases hj)

/-- Further stores stay stores of widths along a replayed continuation. -/
theorem Retention.Trace.extraStores {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js)
    (widths : p.ExtraStoresWidths) : r.ExtraStoresWidths := by
  induction h with
  | nil => exact widths
  | cons actual _ record _ ih => exact ih (record.extraStores actual widths)
  | selected actual _ _ _ slots _ _ ih =>
    apply ih
    intro c hc d n m k f hf fresh
    rcases actual.earlier.path_mem_of_step actual.instructions hc with ⟨c',mem,hb,hi⟩ | ⟨_,hi⟩
    · apply Position.storesWidth_of_same hb hi
      refine widths c' mem f (hi.trans hf) ?_
      rintro ⟨x,hx⟩
      exact fresh ⟨x,(slots x).trans hx⟩
    · exact absurd (hi.symm.trans hf) (by intro h; cases h)

set_option backward.isDefEq.respectTransparency false in
/-- Replay a continuation without corrections from an admitted chart:
the replaying chart replays the continuation, and its further stores
are still stores of widths. -/
theorem Retention.Admitted.replay {I E D : Endpoint source} (past : I.Earlier E)
    {p : Retention I D} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt E past ∘ v))
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    (noAdjust : ∀ c ∈ E.instructions.drop I.path.length, c ≠ .adjust) :
    Reached source fun V => ∃ (out : Retention E V) (w : ℕ → ℕ),
      StrictMono w ∧ out.Replays (v ∘ w) ∧ out.ExtraStoresWidths ∧ out.sameInsertion p ∧
      out.KeepsAddedAt D w ∧
      (∃ g : D.Earlier V, D.indexAt V g = w) ∧ ∃ js, p.Trace out (E.instructions.drop I.path.length) js := by
  apply Reached.elim (h.toReplays.replay past hv calculus arrays noAdjust)
  rintro V ⟨out,w,hw,replays,same,added,prior,js,trace⟩
  exact V.reached _ ⟨out,w,hw,replays,trace.extraStores h.widths,same,added,prior,js,trace⟩

#print axioms Retention.Trace.extraStores
#print axioms Retention.Admitted.replay

end Hilbert16.CleanRoom
