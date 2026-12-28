import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.Tools.ReplayedShapes
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.TraceBlockLift
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.TracePromotionLift
import Hilbert16.CleanRoom.Tools.TraceThicknessLift
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A list of changes replayed through a running comparison, of every kind

A replay through a running comparison reconstructs, besides the structural
changes, every thickness, every scaling, read as the thickness which it
executes, and every promotion, as a change of the replaying chart of the same
kind. The shapes of the replayed changes are those of the old ones raised to the
larger flag along the node and free embeddings of the comparison: the order and
the sign of a promotion and its affine logarithm on the retained inputs, the
exponent of a width on the larger flag. A running comparison keeps these
embeddings along the whole replay.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,233–269,653–673,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The shapes of `Shape.extended`, raised along embeddings of the nodes and of
the free inputs between any two flags. -/
def Shape.ExtendedVia {m k M K : ℕ} (node : Fin m ↪o Fin M) (free : Fin k ↪o Fin K) :
    Shape m k → Shape M K → Prop
  | .block _ u, .block _ u' => HEq u u'
  | .regular _ u v, .regular _ u' v' => u = u' ∧ v = v'
  | .affine (n := n) b c L, .affine (n := l) b' c' L' =>
      ∃ σ : Fin n ↪ Fin l,
        (∀ i, (σ i).val = (l - n) + i.val) ∧ RetainedAffine σ b c L b' c' L'
  | .thickness _ u γ a, .thickness _ u' γ' a' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ a = a'
  | .scaling _ u γ l, .scaling _ u' γ' l' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ l = l'
  | .scaling _ u γ _, .thickness _ u' γ' a' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ a' = 1
  | .promotion _ p, .promotion _ p' =>
      p.retains p' free ∧ extendScaleCoefficient node p.exponent = p'.exponent
  | _, _ => False

/-- Raised shapes between the flags of two charts are the extended shapes. -/
theorem Shape.ExtendedVia.extended {I J : Endpoint source} {node : Fin I.m ↪o Fin J.m}
    {free : Fin I.k ↪o Fin J.k} {a : Shape I.m I.k} {b : Shape J.m J.k} (h : a.ExtendedVia node free b) :
    Shape.extended node free a b := by
  cases a <;> cases b <;> exact h

/-- A replayed structural shape is raised along any embeddings. -/
theorem Shape.Replayed.via {m k M K : ℕ} (node : Fin m ↪o Fin M) (free : Fin k ↪o Fin K)
    {a : Shape m k} {b : Shape M K} (h : a.Replayed b) : a.ExtendedVia node free b := by
  cases a <;> cases b <;> first | exact h | exact False.elim h

theorem Option.Rel.mono' {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    ∀ {x : Option α} {y : Option β}, Option.Rel r x y → Option.Rel s x y
  | _, _, .none => .none
  | _, _, .some hr => .some (h _ _ hr)

/-- A running comparison keeps its embeddings of the nodes and of the free
inputs along a replay. -/
theorem Retention.Trace.node_free {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.Trace r is js) : HEq r.node p.node ∧ HEq r.free p.free := by
  induction tr with
  | nil => exact ⟨HEq.rfl, HEq.rfl⟩
  | cons _ _ record _ ih => exact ⟨ih.1.trans record.2.2.1.1.symm, ih.2.trans record.2.2.1.2.1.symm⟩
  | selected _ _ same _ _ _ _ ih => exact ⟨ih.1.trans same.1.symm, ih.2.trans same.2.1.symm⟩

/-- The changes which a replay through a running comparison reconstructs one
for one: the replayable structural changes, the regular blocks, the
thicknesses, the scalings and the promotions. -/
def Change.TraceReplayable {m k : ℕ} : Change m k → Prop
  | .block .. => True
  | .thickness .. => True
  | .scaling .. => True
  | .promotion .. => True
  | c => c.Replayable

theorem Change.TraceReplayable.of_replayable {m k : ℕ} {c : Change m k} (h : c.Replayable) :
    c.TraceReplayable := by
  cases c <;> trivial

/-- A replayed change keeps the inputs which the comparison adds: the first `e`
ordinary inputs, in front, and every free input outside the free embedding. -/
def Change.KeepsAdded (e : ℕ) {k' M K : ℕ} (free : Fin k' ↪o Fin K) (c : Change M K) : Prop :=
  ∀ sh, c.shape = some sh → (∀ x < e, sh.keeps (.ordinary x) (.ordinary x)) ∧
    ∀ j : ℕ, (∀ i, (free i).val ≠ j) → sh.keeps (.free j) (.free j)

/-- A shape which is not a promotion keeps every free input. -/
theorem Shape.keeps_free_of_ne_promotion {m k : ℕ} (sh : Shape m k)
    (h : ∀ {n : ℕ} (b : Space n) (p : Promotion n m k), sh ≠ .promotion b p) (j : ℕ) :
    sh.keeps (.free j) (.free j) := by
  cases sh with
  | promotion b p => exact absurd rfl (h b p)
  | affine b c L => exact Or.inl ⟨j, rfl, rfl⟩
  | _ => exact And.intro trivial rfl

/-- A shape of a change of the larger chart keeping a block of `l ≥ e` ordinary
inputs in front keeps the first `e` of them, and, not being a promotion, every
free input. -/
theorem Shape.keeps_added_of_front {m k e l : ℕ} (sh : Shape m k) {Q : ℕ → Prop}
    (h : ∀ {n' : ℕ} (b : Space n') (p : Promotion n' m k), sh ≠ .promotion b p) (le : e ≤ l)
    (front : ∀ x, x < l → sh.keeps (.ordinary x) (.ordinary x)) :
    (∀ x < e, sh.keeps (.ordinary x) (.ordinary x)) ∧ ∀ j : ℕ, Q j → sh.keeps (.free j) (.free j) :=
  ⟨fun x hx => front x (by omega), fun j _ => sh.keeps_free_of_ne_promotion h j⟩

/-- A raised promotion keeps the added ordinary inputs in front and the free
inputs outside the free embedding: its residual is the old one, shifted past the
added block or carried by the free embedding. -/
theorem Shape.promotion_keeps_added {n n' m k M K e : ℕ} {b : Space n'} {q : Promotion n' M K}
    {Q₀ : Promotion n m k} {free : Fin k ↪o Fin K} (ret : Q₀.retains q free) (hn : n' = e + n) :
    (∀ x < e, (Shape.promotion b q).keeps (.ordinary x) (.ordinary x)) ∧
      ∀ j : ℕ, (∀ i, (free i).val ≠ j) → (Shape.promotion b q).keeps (.free j) (.free j) := by
  constructor
  · intro x hx
    show (InputPlace.ordinary x).retained n' ∧ InputPlace.ordinary x ≠ InputPlace.residual q.residual ∧
      InputPlace.ordinary x = InputPlace.ordinary x
    refine ⟨show x < n' by omega, ?_, rfl⟩
    cases hres : Q₀.residual with
    | bounded i =>
      obtain ⟨j, hj, hv⟩ := Promotion.retains_bounded ret hres
      rw [hj]
      intro eq
      simp only [InputPlace.residual, InputPlace.ordinary.injEq] at eq
      omega
    | free i =>
      rw [Promotion.retains_free ret hres]
      simp [InputPlace.residual]
  · intro j hj
    show (InputPlace.free j).retained n' ∧ InputPlace.free j ≠ InputPlace.residual q.residual ∧
      InputPlace.free j = InputPlace.free j
    refine ⟨trivial, ?_, rfl⟩
    cases hres : Q₀.residual with
    | bounded i =>
      obtain ⟨j', hj', _⟩ := Promotion.retains_bounded ret hres
      rw [hj']
      simp [InputPlace.residual]
    | free i =>
      rw [Promotion.retains_free ret hres]
      simp only [InputPlace.residual, ne_eq, InputPlace.free.injEq]
      exact fun eq => hj i eq.symm

/-- A replayed change has the kind of the old one: a promotion exactly when the
old change is one, structural exactly when the old change is, and structural or
a thickness unless a promotion; a replayed promotion consumes the old input, read
past the added inputs, and keeps the old remainder, exponent and correction. -/
def Change.ReplayedKind (e : ℕ) {m k M K : ℕ} (free : Fin k ↪o Fin K) (c : Change m k) (c' : Change M K) :
    Prop :=
  c.isPromotion = c'.isPromotion ∧ (c.Structural ↔ c'.Structural) ∧
    (c'.StructuralOrThickness ∨ c'.isPromotion = true) ∧ LiftedResidual e free c c' ∧ LiftedPromotion free c c'

theorem Change.Replayable.isPromotion_false {m k : ℕ} {c : Change m k} (h : c.Replayable) :
    c.isPromotion = false := by
  cases c <;> first | rfl | exact False.elim h

theorem Change.Replayable.structuralOrThickness {m k : ℕ} {c : Change m k} (h : c.Replayable) :
    c.StructuralOrThickness := by
  cases c <;> first | trivial | exact False.elim h

theorem Option.Rel.same_isSome {α β : Type} {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) : a.isSome = b.isSome := by
  cases h <;> rfl

private theorem instructions_no_restrict {m k : ℕ} (c : Change m k) (hc : ∀ l, c ≠ .restrict l) :
    ∀ i ∈ c.instructions, ∀ l, i ≠ Instruction.restrict l := by
  intro i hi l
  rintro rfl
  cases c <;> simp_all [Change.instructions, Replacement.thickness, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.promotion]

/-- A trace without sections keeps the difference of the name counts. -/
theorem Retention.Trace.names_raised {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.Trace r is js) (δ : ℕ) :
    (∀ i ∈ is, ∀ l, i ≠ .restrict l) → D.d = E.d + δ → D'.d = E'.d + δ := by
  induction tr with
  | nil => intro _ h; exact h
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro noR count
    have count' : D₁.d = E₁.d + δ := by
      by_cases hab : ∃ (d N M K : ℕ) (f : PacketFormula d N M K), i = .absorb f
      · obtain ⟨d,N,M,K,f,hf⟩ := hab
        have st := record.1
        rw [hf] at st
        obtain ⟨_,_,_,_,hj⟩ := Retention.step_absorb_map st
        have h₁ := actual.names_absorb hf
        have h₂ := record.2.1.names_absorb hj
        omega
      · have hi : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), i ≠ .absorb f :=
          fun d N M K f h => hab ⟨d,N,M,K,f,h⟩
        have hj : ∀ (d N M K : ℕ) (f : PacketFormula d N M K), j ≠ .absorb f := by
          intro d N M K f h
          obtain ⟨_,_,_,_,f',h'⟩ := Retention.step_absorb_of_new record.1 h
          exact hi _ _ _ _ f' h'
        have h₁ := actual.names_other hi
        have h₂ := record.2.1.names_other hj
        omega
    exact ih (fun x hx => noR x (List.mem_cons_of_mem _ hx)) count'
  | selected _ _ _ _ _ _ _ _ =>
    intro noR _
    exact (noR _ (List.mem_cons.mpr (Or.inl rfl)) _ rfl).elim

/-- A change replayed along a trace without sections, of the old kind and
keeping the added inputs, is a raised replay of the old change. -/
theorem Change.raisedReplay_of_trace {m' k' M K : ℕ} {c : Change m' k'} {c' : Change M K}
    {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (tr : p.Trace r c.instructions js) (eq : c'.instructions = js) (hM : D.m = M) (hK : D.k = K)
    {free : Fin k' ↪o Fin K} (shape : c.shape.isSome = c'.shape.isSome)
    (keeps : c'.KeepsAdded (D.n - E.n) free) (kind : c.ReplayedKind (D.n - E.n) free c')
    {δ : ℕ} (noR : ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l) (hδ : D.d = E.d + δ) :
    RaisedReplay source (D.n - E.n) δ free c c' := by
  subst hM hK eq
  exact ⟨⟨tr.raised δ noR hδ, shape, kind.1, kind.2.1, kind.2.2.1, fun x hx sh hsh => (keeps sh hsh).1 x hx⟩,
    kind.2.2.2⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each change which a replay reconstructs is replayed as a change of the
replaying chart, whose shape is the old one raised along the embeddings of the
comparison, keeping the inputs which the comparison adds. -/
theorem Change.replay_traced_any {m' k' M K : ℕ} (c : Change m' k') (h : c.TraceReplayable)
    {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (tr : p.Trace r c.instructions js) (node : Fin m' ↪o Fin M) (free : Fin k' ↪o Fin K)
    (hnode : HEq node p.node) (hfree : HEq free p.free) (hM : D.m = M) (hK : D.k = K) :
    ∃ c' : Change M K, c'.instructions = js ∧ c'.TraceReplayable ∧
      Option.Rel (Shape.ExtendedVia node free) c.shape c'.shape ∧ c'.KeepsAdded (D.n - E.n) free ∧
      c.ReplayedKind (D.n - E.n) free c' := by
  subst hM hK
  cases c <;> try exact False.elim h
  case block d b root fs idx =>
    have noR : ∀ i ∈ Replacement.system d b root fs idx, ∀ l, i ≠ .restrict l := by
      intro i hi l hl
      subst hl
      simp [Replacement.system] at hi
    have le : E.d ≤ D.d := by simpa using Fintype.card_le_of_embedding p.slot.toEmbedding
    obtain ⟨δ, hδ⟩ : ∃ δ, D.d = E.d + δ := ⟨D.d - E.d, by omega⟩
    obtain ⟨b',fs',idx',instr⟩ := Change.replay_raised_block b root fs idx js (tr.raised δ noR hδ)
    refine ⟨.block (d+δ) b' root fs' idx', instr, trivial, .some HEq.rfl, ?_,
      rfl, ⟨fun _ => trivial, fun _ => trivial⟩, .inl trivial, trivial, trivial⟩
    intro sh hsh
    cases hsh
    exact Shape.keeps_added_of_front _ (fun _ _ h => by cases h) (Nat.le_add_right _ _) fun x hx => And.intro hx rfl
  case thickness b u R =>
    obtain ⟨b',R',instr,pow,_,hm,hk,γ₀,hγ,hexp⟩ := Change.replay_traced_thickness b u R tr
    subst hm hk
    obtain rfl := eq_of_heq hnode
    obtain rfl := eq_of_heq hγ
    refine ⟨.thickness b' u R', instr, trivial, .some ⟨rfl, hexp.symm, pow.symm⟩, ?_,
      rfl, ⟨False.elim, False.elim⟩, .inl trivial, trivial, trivial⟩
    intro sh hsh
    cases hsh
    exact Shape.keeps_added_of_front _ (fun _ _ h => by cases h) (Nat.le_add_right _ _) fun x hx => And.intro hx rfl
  case scaling n d b u ν strict l pos corr =>
    obtain ⟨b',R',instr,pow,_,hm,hk,γ₀,hγ,hexp⟩ := Change.replay_traced_thickness b u
      ⟨(⟨ν, strict, .const 1⟩ : Width d (n+1) m' k').corrected corr, 1, Nat.one_pos⟩ tr
    subst hm hk
    obtain rfl := eq_of_heq hnode
    have same : ((⟨ν, strict, .const 1⟩ : Width d (n+1) E.m E.k).corrected corr).exponent = ν := by
      cases corr <;> rfl
    refine ⟨.thickness b' u R', instr, trivial, .some ⟨rfl, ?_, pow⟩, ?_,
      rfl, ⟨False.elim, False.elim⟩, .inl trivial, trivial, trivial⟩
    · rw [hexp, eq_of_heq hγ, same]
    · intro sh hsh
      cases hsh
      exact Shape.keeps_added_of_front _ (fun _ _ h => by cases h) (Nat.le_add_right _ _) fun x hx => And.intro hx rfl
  case promotion n d b Q v =>
    obtain ⟨q,v',instr,vsome,hm,hk,Q₀,hQ,ret,qexp⟩ := Change.replay_traced_promotion b Q v tr
    subst hm hk
    obtain rfl := eq_of_heq hnode
    obtain rfl := eq_of_heq hfree
    obtain rfl := eq_of_heq hQ
    refine ⟨.promotion (D.d+1) (Fin.append 0 b) q v', instr, trivial, .some ⟨ret, qexp.symm⟩, ?_,
      rfl, Iff.rfl, .inr rfl, ?_, ret, ⟨p.node, qexp⟩, vsome.symm⟩
    · intro sh hsh
      cases hsh
      exact Shape.promotion_keeps_added ret rfl
    · show Residual.Shifted (D.n - E.n) p.free Q₀.residual q.residual
      obtain ⟨_, _, σ, hσ, _, _, res⟩ := ret
      cases hQ' : Q₀.residual with
      | bounded i =>
        cases hq' : q.residual with
        | bounded j =>
          simp only [hQ', hq'] at res
          have h1 := hσ i.castSucc
          rw [res, Fin.val_castSucc, Fin.val_castSucc] at h1
          show j.val = D.n - E.n + i.val
          omega
        | free j => simp only [hQ', hq'] at res
      | free i =>
        cases hq' : q.residual with
        | bounded j => simp only [hQ', hq'] at res
        | free j =>
          simp only [hQ', hq'] at res
          exact res
  all_goals
    obtain ⟨c',struct,rep,eq,_,rel,keep,_⟩ := Change.replay_traced _ (by trivial) tr
    refine ⟨c', eq, Change.TraceReplayable.of_replayable rep,
      Option.Rel.mono' (fun _ _ r => r.via node free) rel, fun sh hsh => ⟨fun x hx => keep x hx sh hsh,
        fun j _ => sh.keeps_free_of_ne_promotion (fun b P hP => ?_) j⟩,
      rep.isPromotion_false.symm, ⟨fun _ => struct, fun _ => trivial⟩, .inl rep.structuralOrThickness,
      LiftedResidual.of_other (e := D.n - E.n) free rfl rep.isPromotion_false⟩
    subst hP
    cases c' <;> first | exact rep | simp [Change.shape] at hsh

set_option maxHeartbeats 4000000 in
/-- A replayed list of changes which a replay reconstructs gives one change of
the replaying chart for each old change, with the old shapes raised along the
embeddings of the comparison. -/
theorem Change.replay_traced_list_any {m' k' : ℕ} (cs : List (Change m' k')) (h : ∀ c ∈ cs, c.TraceReplayable)
    {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'} {js : List Instruction}
    (tr : p.Trace r (cs.flatMap Change.instructions) js) {M K : ℕ} (node : Fin m' ↪o Fin M)
    (free : Fin k' ↪o Fin K) (hnode : HEq node p.node) (hfree : HEq free p.free) (hM : D.m = M) (hK : D.k = K) :
    ∃ cs' : List (Change M K), cs'.flatMap Change.instructions = js ∧ cs'.length = cs.length ∧
      (∀ c ∈ cs', c.TraceReplayable) ∧
      List.Forall₂ (Shape.ExtendedVia node free) (cs.filterMap Change.shape) (cs'.filterMap Change.shape) ∧
      (∀ c ∈ cs', c.KeepsAdded (D.n - E.n) free) ∧
      ∀ δ, (∀ c ∈ cs, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l) → D.d = E.d + δ →
        List.Forall₂ (RaisedReplay source (D.n - E.n) δ free) cs cs' := by
  induction cs generalizing E D js with
  | nil =>
    cases tr
    exact ⟨[], rfl, rfl, by simp, .nil, by simp, fun _ _ _ => .nil⟩
  | cons c cs ih =>
    rw [List.flatMap_cons] at tr
    obtain ⟨E₁,D₁,q,js₁,js₂,rfl,first,second⟩ := tr.split c.instructions
    obtain ⟨c',eq,rep,rel,keep,kind⟩ := c.replay_traced_any (h c (by simp)) first node free hnode hfree hM hK
    obtain ⟨_,_,cm,ck⟩ := first.instructions
    have along := first.node_free
    obtain ⟨cs',eqs,length,reps,rels,keeps,raised⟩ := ih (fun c hc => h c (by simp [hc])) second
      (hnode.trans along.1.symm) (hfree.trans along.2.symm) (cm.trans hM) (ck.trans hK)
    have size : D₁.n - E₁.n = D.n - E.n := first.size
    refine ⟨c' :: cs', ?_, by simp [length], ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, eq, eqs]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact rep
      · exact reps a ha
    · rw [List.filterMap_cons, List.filterMap_cons]
      generalize c.shape = x at rel ⊢
      generalize c'.shape = y at rel ⊢
      cases rel with
      | none => exact rels
      | some r => exact .cons r rels
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact keep
      · rw [← size]
        exact keeps a ha
    · intro δ noR hδ
      have noR₁ : ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l := noR c (by simp)
      have hδ₁ : D₁.d = E₁.d + δ := first.names_raised δ noR₁ hδ
      refine .cons (Change.raisedReplay_of_trace first eq hM hK (Option.Rel.same_isSome rel) keep kind noR₁ hδ) ?_
      rw [← size]
      exact raised δ (fun a ha => noR a (by simp [ha])) hδ₁

set_option maxHeartbeats 2000000 in
/-- A block whose changes a replay reconstructs, replayed along a trace from a
comparison of its start whose composite with the block starts, is a segment of
the replaying chart with one change for each change of the block, whose shapes
are those of the block raised along the comparison. -/
theorem Segment.replayed_any_segment {X W W' J K : Endpoint source} (Q : Segment X W W')
    (h : ∀ c ∈ Q.changes, c.TraceReplayable) (p : Retention W J) {out : Retention W' K} {js : List Instruction}
    (tr : p.Trace out (W'.instructions.drop W.path.length) js) {s : ℕ → ℕ}
    (initial : (Q.retention.compose p).Starts s) :
    ∃ G : Segment X J K, G.retention = Q.retention.compose p ∧ G.clock = s ∧
      G.changes.length = Q.changes.length ∧ (∀ c ∈ G.changes, c.TraceReplayable) ∧
      G.changes.flatMap Change.instructions = js ∧
      List.Forall₂ (Shape.extended p.node p.free) Q.shape G.shape ∧
      (∀ c ∈ G.changes, c.KeepsAdded (J.n - W.n) p.free) ∧
      ((∀ c ∈ Q.changes, ∀ l, c ≠ .restrict l) →
        List.Forall₂ (RaisedReplay source (J.n - W.n) (J.d - W.d) p.free) Q.changes G.changes) := by
  have flat : W'.instructions.drop W.path.length = Q.changes.flatMap Change.instructions := by
    rw [← Q.expands, show W.path.length = W.instructions.length by simp [Endpoint.instructions],
      List.drop_left]
  have later := tr.earlier.2
  obtain ⟨hK, _, hm, hk⟩ := tr.instructions
  rw [flat] at tr
  obtain ⟨cs, eq, length, reps, shapes, keeps, raised⟩ :=
    Change.replay_traced_list_any Q.changes h tr p.node p.free HEq.rfl HEq.rfl rfl rfl
  let G : Segment X J K :=
    { retention := Q.retention.compose p
      clock := s
      initial := initial
      earlier := later
      sameFlag := hm.symm
      sameFree := hk.symm
      changes := cs
      expands := by rw [eq, hK] }
  have le : W.d ≤ J.d := by simpa using Fintype.card_le_of_embedding p.slot.toEmbedding
  exact ⟨G, rfl, rfl, length, reps, eq, shapes.imp fun _ _ r => r.extended, keeps,
    fun noR => raised _ (fun c hc => instructions_no_restrict c (noR c hc)) (by omega)⟩

#print axioms Shape.ExtendedVia.extended
#print axioms Segment.replayed_any_segment
#print axioms Retention.Trace.node_free
#print axioms Change.replay_traced_any
#print axioms Change.replay_traced_list_any
#print axioms Shape.keeps_free_of_ne_promotion
#print axioms Shape.keeps_added_of_front
#print axioms Shape.promotion_keeps_added
#print axioms Change.Replayable.isPromotion_false
#print axioms Change.Replayable.structuralOrThickness
#print axioms Option.Rel.same_isSome
#print axioms Retention.Trace.names_raised
#print axioms Change.raisedReplay_of_trace

end Hilbert16.CleanRoom
