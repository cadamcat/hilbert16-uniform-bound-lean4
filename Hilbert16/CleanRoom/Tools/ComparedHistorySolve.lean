import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ComparedHistoryMove
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.FreshStageSolve
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonAlongSolve
/-! # Replaying a regular square on fresh corresponding fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

variable {U U' V V' : Endpoint source}

/-- Corresponding input maps agree along every common admitted new
regime. The coordinate spaces of each paired stage are the same. -/
def InputMapsAlong (h : U.Earlier V) (g : U'.Earlier V') : Prop :=
  ∃ (e : Space (V'.n+V'.k) = Space (V.n+V.k)) (d : Space (U'.n+U'.k) = Space (U.n+U.k)),
    ∀ W : PacketRegimeWitness V'.field.core, ∀ᶠ a in atTop,
      cast e (W.point a) ∈ V.field.core.realDomain →
        cast d (U'.inputAt V' g (W.point a)) = U.inputAt V h (cast e (W.point a))

variable {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}

theorem ComparedFieldsAt.space_eq (sel : ComparedFieldsAt U U' x t) : Space (U'.n+U'.k) = Space (U.n+U.k) := by
  obtain ⟨Tag',Y,B,H,rfl,_,_,_,_⟩ := sel
  rfl

private theorem heq_map_cast {α β α' β' : Type} (e : α'=α) (d : β'=β)
    {f : α → β} {g : α' → β'} (h : HEq g f) (x : α') : cast d (g x) = f (cast e x) := by
  subst α'; subst β'
  rw [eq_of_heq h]
  rfl

/-- Exact equality of total input maps is stronger than common-regime
agreement and implies it. -/
theorem InputMapsAlong.of_heq {h : U.Earlier V} {g : U'.Earlier V'}
    (e : Space (V'.n+V'.k) = Space (V.n+V.k)) (d : Space (U'.n+U'.k) = Space (U.n+U.k))
    (map : HEq (U'.inputAt V' g) (U.inputAt V h)) : InputMapsAlong h g :=
  ⟨e,d,fun W => Eventually.of_forall fun a _ => heq_map_cast e d map (W.point a)⟩

/-- A corresponding graph step may only have local agreement of its
computed analytic input map. The actual literal equation indices and
selected reference points are still preserved. -/
def ComparedStepAlong (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (W : PacketRegimeWitness V.field.core)
    (W₀ : PacketRegimeWitness U.field.core) (read : W₀.point = U.inputAt V h ∘ W.point) (U' : Endpoint source),
    ComparedFieldsAt U U' W₀.point (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      ComparedFieldsAt V V' (W.point ∘ v) (t ∘ v) ∧
      (∃ prefixSteps : List Instruction, (∀ j ∈ prefixSteps, j = .select) ∧
        V'.instructions = U'.instructions ++ prefixSteps ++ [i]) ∧
      InputMapsAlong h g ∧ U'.indexAt V' g = v

/-- An operation with exact total input agreement also has the
relative input agreement required for subsequent replay. -/
theorem ComparedStepWithSelection.along {U V : Endpoint source} {i : Instruction}
    (step : ComparedStepWithSelection U V i) : ComparedStepAlong U V i := by
  intro h t W W₀ read U' ref
  obtain ⟨V',g,v,hv,output,list,map,tick⟩ := step h t W W₀ read U' ref
  exact ⟨V',g,v,hv,output,list,InputMapsAlong.of_heq output.space_eq ref.space_eq map,tick⟩

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected old completed graph points give the desired inputs
for the independently calculated fresh regular square. The actual
new solved regime lies at these same independent points, and the
branches give equal graph maps along every common admitted regime. -/
theorem compared_solve (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    Endpoint.ComparedStepAlong H.endpoint (H.implicit idx reg ok s hs along).endpoint (.solve c u idx) := by
  intro h t W W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,points,clock,common⟩ := replay
  let E := H.implicit idx reg ok s hs along
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  have pEq : B'.point = J.input ∘ W.point := by
    rw [points,read,H.implicit_inputAt idx reg ok s hs along h]
  have selected : B'.point = W₀.point ∘ id := by rwa [Function.comp_id]
  obtain ⟨reg',ok',v,hv,along'⟩ := H.solve_on_common_regime H' calculus common W₀ strictMono_id selected idx reg
  let J' := (Stage.solveWithRaws Z B' idx H'.ready reg').get ok'
  let E' := H'.implicit idx reg' ok' v hv along'
  let g := H'.implicit_earlier idx reg' ok' v hv along'
  have tick := H'.implicit_indexAt idx reg' ok' v hv along' g
  have compare := H.solve_common_along H' common idx reg reg' ok ok'
  have output : along'.choose.point = W.point ∘ v := by
    rw [along'.choose_spec,pEq]
    funext a
    simp [J,Stage.Solution.input,eraseGraphState,realOrdinaryGraphInput,packetOrdinaryInput,packetFreeInput]
    exact Fin.append_castAdd_natAdd
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (W.point ∘ v) (t ∘ v) := by
    refine ⟨E'.endpoint.Tag,J'.scalar,along'.choose,E',rfl,free,output,?_,compare.1⟩
    exact Endpoint.selected_step_clock h g t v clock tick
  have map : Endpoint.InputMapsAlong h g := by
    refine ⟨rfl,rfl,?_⟩
    intro V₀
    filter_upwards [compare.2 V₀] with a cmp inside
    rw [H'.implicit_inputAt idx reg' ok' v hv along' g,H.implicit_inputAt idx reg ok s hs along h]
    exact (cmp inside).symm
  exact ⟨E'.endpoint,g,v,hv,ref,⟨[],by simp,by simpa using H'.implicit_instructions idx reg' ok' v hv along'⟩,map,tick⟩

#print axioms compared_solve

end StageHistory
end Hilbert16.CleanRoom
