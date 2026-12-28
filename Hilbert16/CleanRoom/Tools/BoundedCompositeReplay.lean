import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.BoundedCompositeArmed
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CutPairedReplay
import Hilbert16.CleanRoom.Tools.FrontStoreAllow
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.Retest.PrefixSupport
/-! # The bounded composite replayed on a realization of its start

A replay keeps sections exactly where they were, and its further operations are
selections and cuts; so the composite of the bounded case has no section after
its start, since neither the fixed prefix nor the lift has one. Every change
of the composite after its start is then reconstructed by a replay through a
running comparison. Replayed one for one on an admitted realization of its
start, whose comparison is a weak closed start, its continuation to the start of
the smaller block is a segment of the realization: the realization of the
smaller block's start which the smaller family is asked about, with the changes
of the composite raised along the realization.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,598–605,654–656,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Instruction

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A change other than a section is reconstructed by a replay. -/
theorem Change.TraceReplayable.of_ne_restrict {m k : ℕ} {c : Change m k} (h : ∀ l, c ≠ .restrict l) :
    c.TraceReplayable := by
  cases c <;> first | trivial | exact (h _ rfl).elim

/-- A section is replayed by a section, and only by one. -/
theorem Retention.step_restrict_iff {E D : Endpoint source} {p : Retention E D} {i j : Instruction}
    (h : p.step i j) : (∃ l, i = .restrict l) ↔ (∃ l, j = .restrict l) := by
  rcases h with ⟨_,hi',hj⟩ | ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,hi',hj⟩ |
    ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi',hj,_⟩ |
    ⟨_,_,_,_,hi',hj,_,_⟩ | ⟨hi',hj⟩ | ⟨hi',hj⟩
  all_goals
    subst hi'
    subst hj
    simp

/-- The only change whose operations are one section is that section. -/
theorem Change.eq_restrict_of_instructions {m k : ℕ} {c : Change m k} {l : ℕ}
    (h : c.instructions = [.restrict l]) : c = .restrict l := by
  cases c <;> simp_all [Change.instructions, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.thickness, Replacement.promotion]

/-- A lifted replay of a change other than a section is not a section. -/
theorem LiftedReplay.ne_restrict {e m₀ k₀ m₁ k₁ : ℕ} {f : Fin k₀ ↪o Fin k₁} {c : Change m₀ k₀}
    {d : Change m₁ k₁} (h : LiftedReplay source e f c d) (hc : ∀ l, c ≠ .restrict l) :
    ∀ l, d ≠ .restrict l := by
  intro l hd
  subst hd
  have fa : List.Forall₂ (LiftedInstruction source e m₁ k₁) c.instructions [.restrict l] := h.1.1
  obtain ⟨x, u, rel, rest, hx⟩ := List.forall₂_cons_right_iff.mp fa
  rw [List.forall₂_nil_right_iff] at rest
  subst rest
  obtain ⟨_,_,_,_,_,_,_,_,_,step,_⟩ := rel
  obtain ⟨l', hl'⟩ := (Retention.step_restrict_iff step).mpr ⟨l, rfl⟩
  subst hl'
  exact hc l' (Change.eq_restrict_of_instructions hx)

/-- A property of the old entries passed to the new ones by every pair and held
by every extra entry holds for all new entries. -/
theorem Retention.PairedPaths.forall_new {α β : Type*} {R : α → β → Prop} {Q : β → Prop}
    {P₁ : α → Prop} {P₂ : β → Prop} (hR : ∀ x y, R x y → P₁ x → P₂ y) (hQ : ∀ y, Q y → P₂ y) :
    ∀ {xs : List α} {ys : List β}, Retention.PairedPaths R Q xs ys → (∀ x ∈ xs, P₁ x) → ∀ y ∈ ys, P₂ y
  | _, _, .nil, _ => fun _ h => by cases h
  | x :: _, _ :: _, .pair r rest, hx => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hR _ _ r (hx x (by simp))
    · exact forall_new hR hQ rest (fun x' hx' => hx x' (by simp [hx'])) y hy
  | _, _ :: _, .quiet q rest, hx => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hQ _ q
    · exact forall_new hR hQ rest hx y hy

/-- A replay through a closed pairing without quiet stores has no section where
the old list has none. -/
theorem Retention.ReplayedBy.noRestriction {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {q : Retention I J} {B : Segment X I E} {C : Segment X J K} (rep : p.ReplayedBy s q B C)
    (quiet : p.NoQuietStores) (hB : B.noRestriction) : C.noRestriction := by
  obtain ⟨σ, along⟩ := rep
  have all := (along.paired quiet).forall_new (P₁ := fun c => ∀ l, c ≠ .restrict l)
    (P₂ := fun d => ∀ l, d ≠ .restrict l) (fun _ _ r hc => r.ne_restrict hc)
    (fun d q l e => by subst e; exact q)
    (fun c hc l e => hB l (e ▸ hc))
  exact fun l mem => all _ mem l rfl

/-- An extension has no section when its two parts have none. -/
theorem Segment.extend_noRestriction {X I E E' : Endpoint source} (V : Segment X I E) (S : Segment E E E')
    (hV : V.noRestriction) (hS : S.noRestriction) : (V.extend S).noRestriction := by
  intro l mem
  change Change.restrict l ∈ V.changes ++ S.changes.map (Change.cast V.sameFlag.symm V.sameFree.symm) at mem
  rcases List.mem_append.mp mem with h | h
  · exact hV l h
  · obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    have ne : ∀ l', c ≠ .restrict l' := fun l' e' => hS l' (e' ▸ hc)
    have cast_ne : ∀ {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k),
        (∀ l', c ≠ .restrict l') → ∀ l', Change.cast hm hk c ≠ .restrict l' := by
      intro m k m' k' hm hk c h' l' e'
      subst hm
      subst hk
      exact h' l' e'
    exact cast_ne _ _ c ne l e

set_option maxHeartbeats 4000000 in
/-- The continuation of a segment whose corrections follow selections up to
cuts and which has no section, replayed one for one on an admitted realization
of its start whose comparison is a weak closed start: an admitted realization of
its end, with the replaying segment, whose changes are the old ones raised along
the realization. -/
theorem Segment.replay_on_realization (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X J I' : Endpoint source} (R₂ : Segment X J I')
    (closedR : R₂.retention.Closed (flag := .keep) R₂.clock) (noR : R₂.noRestriction)
    (paired : SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    {flag : Retention.StoreFlag} {J₁ : Endpoint source} {p : Retention J J₁} {v t : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted (J.indexAt I' R₂.earlier ∘ v)) (closedP : p.Closed t false)
    (first : (R₂.retention.compose p).FirstCompared) :
    Reached source fun K => ∃ (out : Retention I' K) (w : ℕ → ℕ) (G : Segment X J₁ K),
      StrictMono w ∧ out.Admitted (v ∘ w) ∧ out.sameInsertion p ∧ out.KeepsAddedAt J₁ w ∧
      (∃ g : J₁.Earlier K, J₁.indexAt K g = w) ∧
      p.ClosesTo out (J.indexAt I' R₂.earlier ∘ v) (v ∘ w) ∧
      G.retention = R₂.retention.compose p ∧ G.clock = R₂.clock ∘ t ∧
      G.changes.length = R₂.changes.length ∧ (∀ c ∈ G.changes, c.TraceReplayable) ∧
      (∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free) ∧
      List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes ∧
      List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape ∧
      ∃ js, p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘ v) strict) out
        (I'.instructions.drop J.path.length) js ∧ G.changes.flatMap Change.instructions = js := by
  apply Reached.elim (adm.replay_paired_cuts_staged R₂.earlier hv calculus arrays paired)
  rintro K ⟨out, w, hw, admOut, same, added, time, closes, js, trace⟩
  have initial : (R₂.retention.compose p).Starts (R₂.clock ∘ t) :=
    Retention.Closed.starts_of_firstCompared (Retention.Closed.compose_closed solved closedR.weaken closedP) first
  have replayable : ∀ c ∈ R₂.changes, c.TraceReplayable :=
    fun c hc => Change.TraceReplayable.of_ne_restrict (fun l e => noR l (e ▸ hc))
  obtain ⟨G, ret, clock, len, reps, instr, shapes, keeps, raised⟩ :=
    R₂.replayed_any_segment replayable p trace.toTrace initial
  exact K.reached _ ⟨out, w, G, hw, admOut, same, added, time, closes, ret, clock, len, reps, keeps,
    raised (fun c hc l e => noR l (e ▸ hc)), shapes, js, trace, instr⟩

set_option maxHeartbeats 4000000 in
/-- A realization of the start of the continuation, on the clock of the smaller
block read through the continuation, gives a realization of the smaller block's
start on its own clock: admitted, with a weak closed start in pairing form and
quiet cuts in front, together with the replaying segment. -/
theorem Segment.lower_realization (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X J I' : Endpoint source} (R₂ : Segment X J I')
    (closedR : R₂.retention.Closed (flag := .keep) R₂.clock) (noR : R₂.noRestriction)
    (paired : SelectsBeforeCorrectionsUpToCuts (I'.instructions.drop J.path.length))
    {clockD : ℕ → ℕ} (hD : StrictMono clockD)
    {flag : Retention.StoreFlag} {J₁ : Endpoint source} {p : Retention J J₁} {v : ℕ → ℕ} (hv : StrictMono v)
    (adm : p.Admitted ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v))
    (closedP : p.ClosedThroughFront ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v) false)
    (first : (R₂.retention.compose p).FirstCompared) :
    Reached source fun K => ∃ (out : Retention I' K) (w : ℕ → ℕ) (G : Segment X J₁ K),
      StrictMono w ∧ out.Admitted (clockD ∘ (v ∘ w)) ∧
      out.ClosedThroughFront (clockD ∘ (v ∘ w)) false ∧
      out.sameInsertion p ∧ out.KeepsAddedAt J₁ w ∧
      (∃ g : J₁.Earlier K, J₁.indexAt K g = w) ∧
      G.retention = R₂.retention.compose p ∧
      G.clock = R₂.clock ∘ ((J.indexAt I' R₂.earlier ∘ clockD) ∘ v) ∧
      G.changes.length = R₂.changes.length ∧ (∀ c ∈ G.changes, c.TraceReplayable) ∧
      (∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free) ∧
      List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes ∧
      List.Forall₂ (Shape.extended p.node p.free) R₂.shape G.shape ∧
      ∃ js, p.StagedTrace (fun strict => p.ClosedThrough (J.indexAt I' R₂.earlier ∘ (clockD ∘ v)) strict) out
        (I'.instructions.drop J.path.length) js ∧ G.changes.flatMap Change.instructions = js := by
  apply Reached.elim (R₂.replay_on_realization solved calculus arrays closedR noR paired (hD.comp hv) adm
    closedP.closed.toClosed first)
  rintro K ⟨out, w, G, hw, admOut, same, added, time, closes, ret, clock, len, reps, keeps, raised, shapes, js,
    trace, instr⟩
  exact K.reached _ ⟨out, w, G, hw, admOut, closes.2 false closedP, same, added, time, ret, clock, len, reps,
    keeps, raised, shapes, js, trace, instr⟩

/-- A padded calculation has no section where the old one has none. -/
theorem Segment.padded_noRestriction {X I E : Endpoint source} (C : Segment X I E) (h : C.noRestriction) :
    C.padded.noRestriction :=
  (padChanges_quietly C.changes).noRestriction h

/-- The bounded composite has no section after its start when neither the
prefix nor the lift has one. -/
theorem bounded_composite_noRestriction {X W' X' U' D J I' V' : Endpoint source}
    {C : Segment X X W'} {VV : Segment W' U' D} {q₁ : Retention X X'} {R₁ : Segment X X' U'}
    {B : Segment D I' V'} {q₂ : Retention X' J} {R₂ : Segment X J I'}
    (hC : C.noRestriction) (hV : VV.noRestriction)
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁) (quietV : VV.retention.NoQuietStores)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂)
    (quietB : B.retention.NoQuietStores) : R₂.noRestriction :=
  rep₂.noRestriction quietB (Segment.extend_noRestriction R₁ VV.suffix (rep₁.noRestriction quietV hC) hV)

#print axioms Change.TraceReplayable.of_ne_restrict
#print axioms Retention.step_restrict_iff
#print axioms Change.eq_restrict_of_instructions
#print axioms LiftedReplay.ne_restrict
#print axioms Retention.PairedPaths.forall_new
#print axioms Retention.ReplayedBy.noRestriction
#print axioms Segment.extend_noRestriction
#print axioms Segment.replay_on_realization
#print axioms Segment.lower_realization
#print axioms Segment.padded_noRestriction
#print axioms bounded_composite_noRestriction

end Hilbert16.CleanRoom
