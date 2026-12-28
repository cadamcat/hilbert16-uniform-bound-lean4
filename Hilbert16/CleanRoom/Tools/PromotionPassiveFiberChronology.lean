import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberSolve
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberSteps
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberTransport
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPassivePrimitive
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Transport
/-! # Fiber constancy along the actual retained chronology

All previous operations in the matched calculation act on the
same retained coordinates. The old real formulas and retained
scales therefore remain locally constant on their fibers, through
the entire finite recipe. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

/-- Narrowing to admitted products preserves the original local
fiber equalities. -/
theorem LocalFibers.narrow (h : p.LocalFibers)
    {U : Set (Space E.n)} {V : Set (Space E.k)} {U' : Set (Space D.n)} {V' : Set (Space D.k)}
    (oldCut : Stage.cuttable E.slots U V) (newCut : Stage.cuttable D.slots U' V')
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U V)
    (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' V') :
    (p.narrow oldCut newCut oldAnchors newAnchors).LocalFibers := by
  let E' := E.narrowTo U V oldCut oldAnchors
  let D' := D.narrowTo U' V' newCut newAnchors
  let out := p.narrow oldCut newCut oldAnchors newAnchors
  intro W
  filter_upwards [h.pullback (K := D'.field.core) id (fun x hx => (newCut.choose 0).2.2.2 hx)
    (fun _ _ => rfl) (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W] with a ha
  obtain ⟨U,op,hu,inside,fiber⟩ := ha
  refine ⟨U ∩ D'.field.core.realDomain,op.inter D'.field.core.realDomain_open,⟨hu,W.admissible a⟩,inter_subset_right,?_⟩
  constructor
  · intro i x hx y hy same
    exact fiber.1 i x hx.1 y hy.1 same
  · intro i x hx y hy same
    have cut := recutField_restriction U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)
    change (recutField U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)).scale x (p.node i) =
      (recutField U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)).scale y (p.node i)
    rw [cut.scale x hx.2,cut.scale y hy.2]
    exact fiber.2 i x hx.1 y hy.1 same

private def motion : Instruction → Prop
  | .affine .. => True
  | .passive .. => True
  | .restrict .. => True
  | _ => False
private theorem move_motion {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    motion M.instruction := by cases M <;> trivial
private theorem same_motion {i j : Instruction} (h : p.step i j) : motion i ↔ motion j := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The actual matched adjacent steps preserve the local fiber
condition. -/
theorem localFibers_adjacent {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V') (hp : p.Passive) (ins : p.sameInsertion out)
    (left : ActualStep U U' i) (right : ActualStep V V' j) (step : p.step i j)
    (cmp : p.LocalFibers) (count : U.d = V.d) (nextCount : U'.d = V'.d) : out.LocalFibers := by
  have move := same_motion p step
  cases left <;> cases right
  all_goals try (simp only [move_motion] at move)
  all_goals try (simp [motion] at move)
  all_goals try (simp [Retention.step] at step)
  case absorb.absorb =>
    rename_i fE admE okE posE canE fD admD okD posD canD
    subst fD
    have ord : (out.ordinary : Fin U.n → Fin V.n) = p.ordinary := by
      funext i; exact Fin.ext ((ins.2.2.1.1 i).trans (hp.1 i).symm)
    have free : (out.free : Fin U.k ↪o Fin V.k) = p.free := eq_of_heq ins.2.1
    have proj : out.project (𝕜 := ℝ) = p.project := by
      rw [out.project_select,p.project_select]
      change ⇑(select (out.ordinary : Fin U.n → Fin V.n) out.free) = ⇑(select p.ordinary p.free)
      rw [ord,free] <;> rfl
    exact LocalFibers.absorb p cmp fE admE admD okE okD posE posD canE canD out proj (eq_of_heq ins.1) count
  case move.move =>
    rename_i l c M okE pointsE l' c' N okD pointsD
    let ret := p.moved M N okE okD pointsE pointsD out.ordinary out.base
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1) rfl nextCount
    have after : ret.Passive := same ▸ ins.2.2.1
    have action : p.step M.instruction N.instruction := by simpa [Retention.step] using step
    have maps := moved_map p M N okE okD pointsE pointsD out.ordinary out.base hp after action
    rw [same]
    exact LocalFibers.moved p M N okE okD pointsE pointsD out.ordinary out.base cmp maps
  case solve.solve =>
    rename_i TE ME KE lE qE dE GE cE uE YE BE HE idxE regE okE sE strictE alongE
      TD MD KD lD qD dD GD cD uD YD BD HD idxD regD okD sD strictD alongD
    obtain ⟨l,l',q,c,c',r,idx,⟨hl,hq,_,hc,hr,hi⟩,⟨hl',hq',_,hc',hr',hi'⟩,_⟩ := step
    subst q
    subst qD
    have uEq : uD = uE := eq_of_heq (hr'.trans hr.symm)
    subst uD
    have idxEq : idx = idxE := eq_of_heq hi.symm
    subst idx
    have eq : idxD = p.slot ∘ idxE := eq_of_heq hi'
    subst idxD
    exact HE.implicit_local_fibers HD p cmp hp idxE regE regD okE okD sE sD strictE strictD alongE alongD out ins count
  case adjust.adjust =>
    rename_i offE smallE fixedE okE offD smallD fixedD okD
    let ret := p.adjustCoordinates smallE smallD fixedE fixedD okE okD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    exact cmp
  case narrow.narrow =>
    rename_i UE WE cutE ptsE UD WD cutD ptsD
    let ret := p.narrow cutE cutD ptsE ptsD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    exact LocalFibers.narrow p cmp cutE cutD ptsE ptsD
  case select.select =>
    rename_i sE strictE sD strictD
    let ret := p.selectAnchors strictE strictD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    exact cmp

/-- The initial pair is primitive, including a possible first
selection of the refined chart. -/
theorem initial_localFibers {p : Retention E D} {g : Retention E.first D.first}
    {s : ℕ → ℕ} (prim : g.Primitive s) (insertion : p.sameInsertion g)
    {skip : ℕ} (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.LocalFibers := by
  have initial := g.primitive_local_fibers prim.1 prim.2.1 prim.2.2.2.1
  have count := initial_slot_count E D bound selected
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
  · rw [← E.first_eq_atStep,← D.first_eq_atStep] at count ⊢
    intro q keep
    have same : g.sameInsertion q :=
      ⟨keep.1.trans insertion.1.symm,keep.2.1.trans insertion.2.1.symm,keep.2.2.1,keep.2.2.2.trans insertion.2.2.2.symm⟩
    rw [← eq_of_sameInsertion insertion.2.2.1 same count]
    exact initial
  · obtain ⟨t,strict,eq⟩ := D.each_selection 0 .select (selected rfl) rfl
    have point : D.first.selectAnchors t strict = D.atStep 1 := by rw [D.first_eq_atStep]; exact eq
    rw [← E.first_eq_atStep,← point] at count ⊢
    intro q keep
    let g' := g.selectRefined strict
    have old : p.sameInsertion g' := insertion
    have same : g'.sameInsertion q :=
      ⟨keep.1.trans old.1.symm,keep.2.1.trans old.2.1.symm,keep.2.2.1,keep.2.2.2.trans old.2.2.2.symm⟩
    rw [← eq_of_sameInsertion old.2.2.1 same count]
    exact initial

/-- The retained formulas and scales are locally constant on the
retained fibers along every actual regime after the old history. -/
theorem chronological.localFibers {p : Retention E D}
    {s : ℕ → ℕ} (chron : p.chronological s) {g : Retention E.first D.first}
    {u : ℕ → ℕ} (prim : g.Primitive u) (insertion : p.sameInsertion g) : p.LocalFibers := by
  obtain ⟨_,pass,skip,bound,selected,steps⟩ := chron
  have receipt : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨q,t,stage,ins,step,_,_⟩
    exact ⟨q,t,stage,ins,step⟩
  have len : D.path.length = E.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have all : ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skip)),
      p.sameInsertion q → q.LocalFibers := by
    intro a
    induction a with
    | zero => intro _ q ins; exact initial_localFibers prim insertion bound selected q ins
    | succ a ih =>
      intro ha q ins
      obtain ⟨g,s,i,j,stage,keep,step,old,new⟩ := receipt.adjacent (by omega : a < E.path.length)
      have same : g.sameInsertion q := ⟨ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,ins.2.2.2.trans keep.2.2.2.symm⟩
      exact localFibers_adjacent g q keep.2.2.1 same old new step (ih (by omega) g keep)
        (receipt.count_at bound selected a) (receipt.count_at bound selected (a+1))
  have final := all E.path.length le_rfl
  rw [← len,E.atStep_length,D.atStep_length] at final
  exact final p ⟨HEq.rfl,HEq.rfl,pass,rfl⟩

#print axioms LocalFibers.narrow
#print axioms localFibers_adjacent
#print axioms chronological.localFibers

end Hilbert16.CleanRoom.Retention
