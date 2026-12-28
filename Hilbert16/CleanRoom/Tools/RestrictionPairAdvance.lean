import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RestrictionFreeStore
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.SolvedStageReadings
import Hilbert16.CleanRoom.Transport
/-! # Comparison through every pair of actual matched operations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private def motion : Instruction → Prop
  | .affine .. => True
  | .passive .. => True
  | .restrict .. => True
  | _ => False

private theorem move_motion {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    motion M.instruction := by cases M <;> trivial

private theorem same_motion {E D : Endpoint source} (p : Retention E D) {i j : Instruction}
    (h : p.step i j) : motion i ↔ motion j := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

namespace Retention

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

/-- A local property along admitted retained free inputs of any regime. -/
def AlongFree {E D : Endpoint source} (g : Retention E D) (test : Space (D.n+D.k) → Prop) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, g.FreeAdmitted (W.point a) →
    ∀ᶠ x in 𝓝 (W.point a), test x

/-- The projections commute with the actual one-step maps locally
along all regimes admitted in the retained free room. -/
def AdjacentMaps {U V U' V' : Endpoint source} (p : Retention U V) (out : Retention U' V') :
    Prop :=
  ∀ (old : U.Earlier U') (new : V.Earlier V'),
    out.AlongFree (fun x => p.project (V.inputAt V' new x) = U.inputAt U' old (out.project x))

/-- The stronger adjacent-step comparison also records the input maps. -/
def AdjacentComparisonAndMaps (source : RootCertificate P A) : Prop :=
  ∀ {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V'),
    p.Passive → p.sameInsertion out → U.d = V.d → U'.d = V'.d →
    ActualStep U U' i → ActualStep V V' j →
    p.step i j → p.MatchesAlongFree → out.MatchesAlongFree ∧ p.AdjacentMaps out

private theorem inputAt_append {U V : Endpoint source} {i : Instruction}
    {f : Space (V.n+V.k) → Space (U.n+U.k)} {s : ℕ → ℕ}
    (h : U.Earlier V) (path : V.path = Position.append U U.path i f s) :
    U.inputAt V h = f := (Endpoint.at_last_step path).choose_spec.1

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem adjacentComparisonAndMaps : AdjacentComparisonAndMaps source := by
  intro U V U' V' i j p out hp ins count nextCount left right step cmp
  have move := same_motion p step
  cases left <;> cases right
  all_goals try (simp only [move_motion] at move)
  all_goals try (simp [motion] at move)
  all_goals try (simp [Retention.step] at step)
  case absorb.absorb =>
    rename_i fE admE okE posE canE fD admD okD posD canD
    subst fD
    have ord : (out.ordinary : Fin U.n → Fin V.n) = p.ordinary := by
      funext i
      exact Fin.ext ((ins.2.2.1.1 i).trans (hp.1 i).symm)
    have free : (out.free : Fin U.k ↪o Fin V.k) = p.free := eq_of_heq ins.2.1
    have proj : out.project (𝕜 := ℝ) = p.project := by
      rw [out.project_select,p.project_select]
      change ⇑(select (out.ordinary : Fin U.n → Fin V.n) out.free) = ⇑(select p.ordinary p.free)
      rw [ord,free] <;> rfl
    refine ⟨MatchesAlongFree.absorb p cmp fE admE admD okE okD posE posD canE canD out proj
      (eq_of_heq ins.1) count,?_⟩
    intro oldStep newStep
    have readE := inputAt_append (U := U) (V := (U.history.absorb fE admE okE posE canE).endpoint) oldStep (i := .absorb fE) (f := id)
      (s := fun a => a + (Stage.store_tail U.slots U.anchors fE okE U.history.ready canE).choose) rfl
    have readD := inputAt_append (U := V) (V := (V.history.absorb (p.raise fE) admD okD posD canD).endpoint) newStep (i := .absorb (p.raise fE)) (f := id)
      (s := fun a => a + (Stage.store_tail V.slots V.anchors (p.raise fE) okD V.history.ready canD).choose) rfl
    rw [readE,readD]
    intro W
    exact Eventually.of_forall fun _ _ => Eventually.of_forall fun x => (congrFun proj x).symm
  case move.move =>
    rename_i l c M okE pointsE l' c' N okD pointsD
    let ret := p.moved M N okE okD pointsE pointsD out.ordinary out.base
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1) rfl nextCount
    have after : ret.Passive := same ▸ ins.2.2.1
    have action : p.step M.instruction N.instruction := by simpa [Retention.step] using step
    have maps := moved_map p M N okE okD pointsE pointsD out.ordinary out.base hp after action
    rw [same]
    refine ⟨MatchesAlongFree.moved p M N okE okD pointsE pointsD out.ordinary out.base cmp maps,?_⟩
    intro oldStep newStep
    have readE := inputAt_append oldStep (i := M.instruction) (f := M.input U.k) (s := id) rfl
    have readD := inputAt_append newStep (i := N.instruction) (f := N.input V.k) (s := id) rfl
    rw [readE,readD]
    intro W
    exact Eventually.of_forall fun _ _ => Eventually.of_forall maps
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
    have paid := HE.implicit_compare_retained_along HD p cmp hp idxE regE regD okE okD sE sD
      strictE strictD alongE alongD out ins count
    refine ⟨paid.1,?_⟩
    intro oldStep newStep
    have readE := inputAt_append oldStep (i := .solve cE uE idxE)
      (f := ((Stage.solveWithRaws YE BE idxE HE.ready regE).get okE).input) (s := sE)
      (HE.implicit_endpoint_path idxE regE okE sE strictE alongE)
    have readD := inputAt_append newStep (i := .solve cD uE (p.slot ∘ idxE))
      (f := ((Stage.solveWithRaws YD BD (p.slot ∘ idxE) HD.ready regD).get okD).input) (s := sD)
      (HD.implicit_endpoint_path (p.slot ∘ idxE) regD okD sD strictD alongD)
    rw [readE,readD]
    exact paid.2
  case adjust.adjust =>
    rename_i offE smallE fixedE okE offD smallD fixedD okD
    let ret := p.adjustCoordinates smallE smallD fixedE fixedD okE okD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    refine ⟨MatchesAlongFree.adjustCoordinates p cmp smallE smallD fixedE fixedD okE okD,?_⟩
    intro oldStep newStep
    have readE := inputAt_append (U := U) (V := U.adjustCoordinates offE smallE fixedE okE) oldStep (i := .adjust) (f := id) (s := id) rfl
    have readD := inputAt_append (U := V) (V := V.adjustCoordinates offD smallD fixedD okD) newStep (i := .adjust) (f := id) (s := id) rfl
    rw [readE,readD]
    intro W
    exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  case narrow.narrow =>
    rename_i UE WE cutE ptsE UD WD cutD ptsD
    let ret := p.narrow cutE cutD ptsE ptsD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    refine ⟨MatchesAlongFree.narrow p cmp cutE cutD ptsE ptsD,?_⟩
    intro oldStep newStep
    have readE := inputAt_append (U := U) (V := U.narrowTo UE WE cutE ptsE) oldStep (i := .narrow UE WE) (f := id) (s := id) rfl
    have readD := inputAt_append (U := V) (V := V.narrowTo UD WD cutD ptsD) newStep (i := .narrow UD WD) (f := id) (s := id) rfl
    rw [readE,readD]
    intro W
    exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
  case select.select =>
    rename_i sE strictE sD strictD
    let ret := p.selectAnchors strictE strictD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) nextCount
    rw [same]
    refine ⟨MatchesAlongFree.selectAnchors p cmp strictE strictD,?_⟩
    intro oldStep newStep
    have readE := inputAt_append (U := U) (V := U.selectAnchors sE strictE) oldStep (i := .select) (f := id) (s := sE) rfl
    have readD := inputAt_append (U := V) (V := V.selectAnchors sD strictD) newStep (i := .select) (f := id) (s := sD) rfl
    rw [readE,readD]
    intro W
    exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl

theorem adjacentComparison : AdjacentComparison source :=
  fun p out passive insertion count nextCount old new action cmp =>
    (adjacentComparisonAndMaps p out passive insertion count nextCount old new action cmp).1

theorem chronological.matchesAlongFree {E D : Endpoint source} {p : Retention E D}
    {s : ℕ → ℕ} (chron : p.chronological s) {g : Retention E.first D.first}
    {u : ℕ → ℕ} (prim : g.Primitive u) (insertion : p.sameInsertion g) :
    p.MatchesAlongFree :=
  chron.matchesAlongFree_of_adjacent prim insertion adjacentComparison

#print axioms adjacentComparisonAndMaps
#print axioms adjacentComparison
#print axioms chronological.matchesAlongFree

end Retention

end Hilbert16.CleanRoom
