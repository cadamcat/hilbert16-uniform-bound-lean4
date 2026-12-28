import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ComposedRecipeReceipts
import Hilbert16.CleanRoom.Tools.ComposedRecipeStart
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedRecipeSteps
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # Starts which repeat the operations of the old chart

A start which selects its anchors any number of times and then repeats every
operation of the old chart is an embedded retest: the selections are quiet
positions, they store nothing, and the scalar names of the matched operations
are the old ones. Two such starts compose, with the selections of both in
front. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X D J : Endpoint source}

/-- The projection to the retained inputs is continuous. -/
theorem project_continuous_real (p : Retention X D) : Continuous (p.project (𝕜 := ℝ)) := by
  apply continuous_pi
  intro q
  induction q using Fin.addCases with
  | left i =>
    simp only [project,Fin.append_left]
    exact continuous_apply _
  | right j =>
    simp only [project,Fin.append_right]
    exact continuous_apply _

/-- Quiet positions in front of an ordered correspondence. -/
theorem PairedPaths.quiet_prefix {α β : Type*} {R : α → β → Prop} {Q : β → Prop}
    {xs : List α} {zs : List β} (ys : List β) (quiet : ∀ y ∈ ys, Q y) (h : PairedPaths R Q xs zs) :
    PairedPaths R Q xs (ys ++ zs) := by
  induction ys with
  | nil => exact h
  | cons y ys ih =>
    exact .quiet (quiet y List.mem_cons_self) (ih fun z hz => quiet z (List.mem_cons_of_mem _ hz))

/-- The positions in front of the repeated operations are selections. -/
theorem RepeatsSteps.front_selections {skip : ℕ}
    (selected : ∀ i < skip, D.instructions[i]? = some .select) :
    ∀ y ∈ D.path.take skip, y.instruction = .select := by
  intro y hy
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hy
  have lt : i < skip := by
    simp only [List.length_take] at hi
    omega
  have read := selected i lt
  have get : D.path[i]? = some y := by
    rw [← eq]
    simp
  unfold Endpoint.instructions at read
  rw [List.getElem?_map,get] at read
  exact Option.some.inj read

/-- Selections store no scalar. -/
theorem RepeatsSteps.front_stores {skip : ℕ}
    (selected : ∀ i < skip, D.instructions[i]? = some .select) :
    Position.scalarStores (D.path.take skip) = 0 := by
  unfold Position.scalarStores
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [RepeatsSteps.front_selections selected y hy]
  rfl

/-- A start repeating the old operations has the old number of scalars. -/
theorem RepeatsSteps.count {p : Retention X D} {sub : ℕ → ℕ} (h : p.RepeatsSteps sub) : X.d = D.d := by
  obtain ⟨skip,selected,steps⟩ := h
  have paired : Position.scalarStores X.path = Position.scalarStores (D.path.drop skip) := by
    apply Position.scalarStores_steps
    apply steps.imp
    rintro old new ⟨g,t,_,_,step,_,_⟩
    exact Retention.step.scalarStores g step
  have split := Position.scalarStores_append (D.path.take skip) (D.path.drop skip)
  rw [List.take_append_drop,RepeatsSteps.front_stores selected,zero_add] at split
  rw [← X.scalarStores,← D.scalarStores,paired,split]

/-- A start with any number of selections in front of the repeated operations
is an embedded retest whose quiet positions are these selections.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
theorem RepeatsSteps.embedded {p : Retention X D} {sub : ℕ → ℕ} (h : p.RepeatsSteps sub) :
    p.EmbeddedSteps sub := by
  have count := h.count
  obtain ⟨skip,selected,steps⟩ := h
  have storePair : List.Forall₂ (fun (old : Position source (X.n+X.k)) (new : Position source (D.n+D.k)) =>
      old.instruction.scalarStores=new.instruction.scalarStores)
      X.path (D.path.drop skip) := by
    apply steps.imp
    rintro old new ⟨g,t,stage,ins,step,_,_⟩
    exact Retention.step.scalarStores g step
  have dropped (j : ℕ) : Position.scalarStores (D.path.take (skip+j)) =
      Position.scalarStores ((D.path.drop skip).take j) := by
    rw [List.take_add,Position.scalarStores_append,RepeatsSteps.front_stores selected,zero_add]
  unfold EmbeddedSteps
  have pair : List.Forall₂ (fun (old : Position source (X.n+X.k)) (new : Position source (D.n+D.k)) =>
      ∃ (g : Retention old.before new.before) (s : ℕ → ℕ), g.SameStage s ∧ p.sameInsertion g ∧
        g.step old.instruction new.instruction ∧
        (∀ i : Fin (old.before.d+1), ∃ j : Fin (X.d+1),
          j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
        (match old.instruction with
         | .absorb _ => ∃ j : Fin (X.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
         | _ => True) ∧
        (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
        ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
          g.project (new.input x) = old.input (p.project x)) X.path (D.path.drop skip) := by
    have exactPairs := List.forall₂_iff_get.mp steps
    refine List.forall₂_of_length_eq_of_get exactPairs.1 ?_
    intro i hi hj
    let old := X.path.get ⟨i,hi⟩
    let new := (D.path.drop skip).get ⟨i,hj⟩
    obtain ⟨g,t,stage,ins,step,clock,maps⟩ := exactPairs.2 i hi hj
    have oldGet : X.path[i]?=some old := List.getElem?_eq_getElem hi
    have newGet : D.path[skip+i]?=some new := by
      rw [← List.getElem?_drop,List.getElem?_eq_getElem hj]
      rfl
    have eqStores := Position.scalarStores_steps (List.forall₂_take i storePair)
    have oldCount := Endpoint.scalarStores_before oldGet
    have newCount := Endpoint.scalarStores_before newGet
    rw [← dropped i,oldCount,newCount] at eqStores
    have beforeCount : old.before.d ≤ X.d := by
      rw [← oldCount,← X.scalarStores]
      exact Position.scalarStores_take_le X.path i
    refine ⟨g,t,stage,ins,step,?_,?_,clock,maps⟩
    · intro l
      let j : Fin (X.d+1) := Fin.castLE (Nat.succ_le_succ beforeCount) l
      refine ⟨j,rfl,?_⟩
      simp only [p.slot_eq_cast count,g.slot_eq_cast eqStores,Fin.val_cast]
      rfl
    · cases name : old.instruction with
      | absorb f =>
        have added : old.before.d+1 ≤ X.d := by
          have take := Position.scalarStores_take_le X.path (i+1)
          rw [List.take_succ_eq_append_getElem hi,Position.scalarStores_append] at take
          change Position.scalarStores (X.path.take i)+old.instruction.scalarStores ≤
            Position.scalarStores X.path at take
          rw [oldCount,name,Instruction.scalarStores,X.scalarStores] at take
          exact take
        let j : Fin (X.d+1) := ⟨old.before.d+1,by omega⟩
        refine ⟨j,rfl,?_⟩
        rw [p.slot_eq_cast count,Fin.val_cast]
        exact congrArg Nat.succ eqStores
      | affine => trivial
      | passive => trivial
      | restrict => trivial
      | solve => trivial
      | narrow => trivial
      | select => trivial
      | adjust => trivial
  have embedded := PairedPaths.ofForall₂ (Q := fun new : Position source (D.n+D.k) =>
    p.quietWithNames new.instruction ∨ new.instruction = .adjust) pair
  rw [← List.take_append_drop skip D.path]
  apply PairedPaths.quiet_prefix _ _ embedded
  intro y hy
  rw [RepeatsSteps.front_selections selected y hy]
  simp [quietWithNames,quiet]

/-- A start of a visible recipe is a start of a segment.
Source: `05-elimination.tex:233–239,254–262,598–605`. -/
theorem RepeatedStart.starts {p : Retention X D} {s : ℕ → ℕ} (h : p.RepeatedStart s) : p.Starts s := by
  rcases h with unchanged | ⟨stage,pass,steps,formulas,leading,primitive⟩
  · exact .inl unchanged
  · exact .inr ⟨⟨stage,pass,.inr steps.embedded⟩,formulas,leading,
      primitive.firstCompared⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two starts which repeat the operations of their old charts compose; the
selections of both stand in front.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
theorem RepeatsSteps.compose {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.RepeatsSteps s) (second : q.RepeatsSteps t) (stage : q.SameStage t) :
    (p.compose q).RepeatsSteps (s ∘ t) := by
  obtain ⟨a,selA,l0⟩ := first
  obtain ⟨b,selB,r0⟩ := second
  have receipt : q.StageReceipts b := r0.imp fun _ _ ⟨g,u,st,ins,step,_,_⟩ => ⟨g,u,st,ins,step⟩
  refine ⟨b+a,receipt.initial_selections selA selB,?_⟩
  have tail := List.forall₂_drop a r0
  rw [List.drop_drop] at tail
  have l := List.forall₂_iff_get.mp l0
  have r := List.forall₂_iff_get.mp tail
  refine List.forall₂_iff_get.mpr ⟨l.1.trans r.1,?_⟩
  intro j hj hk
  have hm : j < (D.path.drop a).length := l.1 ▸ hj
  obtain ⟨u,s',st,ins,step,clock,maps⟩ := l.2 j hj hm
  obtain ⟨v,t',st',ins',step',clock',maps'⟩ := r.2 j hm hk
  have old := Endpoint.before_earlier (List.getElem_mem (l := X.path) hj)
  have middle := Endpoint.before_earlier (List.mem_of_mem_drop (List.getElem_mem (l := D.path.drop a) hm))
  have last := Endpoint.before_earlier (List.mem_of_mem_drop (List.getElem_mem (l := J.path.drop (b+a)) hk))
  refine ⟨u.compose v,s' ∘ t',st.compose st',ins.compose ins' old middle last,step.compose step',?_,?_⟩
  · filter_upwards [stage.1.tendsto_atTop.eventually clock,clock'] with x hx hx'
    simp only [Function.comp_apply]
    rw [hx',hx]
  · filter_upwards [stage.1.tendsto_atTop.eventually maps,maps',stage.2.1] with x hx hx' anchor
    have near : Tendsto q.project (𝓝 (J.anchors.point x)) (𝓝 (D.anchors.point (t x))) := by
      rw [← anchor]
      exact q.project_continuous_real.tendsto _
    filter_upwards [hx',near.eventually hx] with z hz hz'
    rw [compose_project,compose_project,Function.comp_apply,Function.comp_apply,hz]
    exact hz'

/-- The identity comparison composed in front changes nothing. -/
theorem identity_compose (q : Retention X D) : (Retention.identity X).compose q = q := rfl

/-- The identity comparison composed behind changes nothing. -/
theorem compose_identity (p : Retention X D) : p.compose (Retention.identity D) = p := rfl

/-- Two visible starts compose, given a front start for the composite.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
theorem RepeatedStart.compose {p : Retention X D} {q : Retention D J} {s t : ℕ → ℕ}
    (first : p.RepeatedStart s) (second : q.RepeatedStart t)
    (primitive : p.SameStage s → q.SameStage t → (p.compose q).FrontStart) :
    (p.compose q).RepeatedStart (s ∘ t) := by
  rcases first with ⟨same,hp,hs⟩ | ⟨stage,pass,steps,formulas,leading,prim⟩
  · subst same
    obtain rfl := eq_of_heq hp
    subst hs
    rw [identity_compose]
    exact second
  rcases second with ⟨same,hq,ht⟩ | ⟨stage',pass',steps',_,_,_⟩
  · subst same
    obtain rfl := eq_of_heq hq
    subst ht
    rw [compose_identity]
    exact .inr ⟨stage,pass,steps,formulas,leading,prim⟩
  have composite := stage.compose stage'
  exact .inr ⟨composite,p.compose_passive q pass pass',steps.compose steps' stage',composite.formulas,
    composite.leading,primitive stage stage'⟩

#print axioms project_continuous_real
#print axioms PairedPaths.quiet_prefix
#print axioms RepeatsSteps.front_selections
#print axioms RepeatsSteps.front_stores
#print axioms RepeatsSteps.count
#print axioms RepeatsSteps.embedded
#print axioms RepeatedStart.starts
#print axioms RepeatsSteps.compose
#print axioms identity_compose
#print axioms compose_identity
#print axioms RepeatedStart.compose

end Hilbert16.CleanRoom.Retention
