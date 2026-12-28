import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.Transport
/-! # The direct section at admitted, corrected lower references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The nontransverse coordinates of the new ambient references can
come from any admitted regime of the old section, including the
completed pullback of a later hit. The actual calculated section
fields then stay the same. -/
def SectionAtRegime (U V : Endpoint source) (a : ℕ) : Prop :=
  ∀ (early : U.Earlier V) (B' : PacketRegimeWitness U.field.core)
    (H' : StageHistory source U.slots B') (W : PacketRegimeWitness V.field.core) (s : ℕ → ℕ),
    H'.oldFree = U.oldFree → H'.endpoint.index = V.index ∘ s →
    (∀ i (j : Fin (U.n+U.k)), j.val ≠ a → B'.point i j = U.inputAt V early (W.point i) j) →
    ∃ K : Endpoint source, SectionOf H'.endpoint K ∧ V.FieldsAt K W.point s

set_option backward.isDefEq.respectTransparency false in
private theorem section_regime_step {Tag : Type} {M K a d : ℕ}
    {G : FlagSignature M K} {Y : Fin (d+1) → RealPacketField Tag G (a+1) 0}
    {B : PacketRegimeWitness (Y 0).core} (H₀ : StageHistory source Y B)
    (ok : ((Move.section a).calculate Y).isSome)
    (points : RegimeAt ((Move.section a).slots Y ok 0).core ((Move.section a).sample K B.point)) :
    SectionAtRegime H₀.endpoint (H₀.move (Move.section a) ok points).endpoint a := by
  intro early B' HW W s free clock common
  let M := Move.section a
  let J := (H₀.move M ok points).endpoint
  have input : H₀.endpoint.inputAt J early = Move.insert a K := H₀.move_inputAt M ok points early
  change ∀ i (j : Fin ((a+1)+K)), j.val ≠ a → B'.point i j = H₀.endpoint.inputAt J early (W.point i) j at common
  have sampleEq : M.sample K B'.point = W.point := by
    funext i j
    induction j using Fin.addCases with
    | left j =>
      simp only [M,Move.sample,Move.remove,Fin.append_left]
      rw [common i (Fin.castAdd K j.castSucc) (by have lt := j.isLt; simp; omega),input]
      simp [Move.insert]
    | right j =>
      simp only [M,Move.sample,Move.remove,Fin.append_right]
      rw [common i (Fin.natAdd (a+1) j) (by simp; omega),input]
      simp [Move.insert]
  let newPoints : RegimeAt (M.slots Y ok 0).core (M.sample K B'.point) := ⟨W,sampleEq.symm⟩
  let Hnew := HW.move M ok newPoints
  let g := HW.move_earlier M ok newPoints
  have list := HW.move_instructions M ok newPoints
  refine ⟨Hnew.endpoint,SectionOf.of_restrict g list,?_⟩
  apply StageHistory.fieldsAt (H₀.move M ok points) Hnew rfl free W.point s
  · rw [newPoints.choose_spec,sampleEq]
  · rw [g.index_eq,HW.move_indexAt M ok newPoints g,Function.comp_id]
    exact clock

/-- The exact fields of any actual restriction admit the preceding
reference replay whenever its proposed section regime is admitted. -/
theorem each_section_at_regime (E : Endpoint source) :
    E.EachStep (fun U V i => match i with
      | .restrict a => SectionAtRegime U V a
      | _ => True) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl (fun _ => trivial)
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    refine ih.append M.instruction (M.input _) id rfl ?_
    cases M with
    | affine => intro _; trivial
    | passive => intro _; trivial
    | «section» a => exact fun _ => section_regime_step (StageHistory.mk free H) ok points
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl (fun _ => trivial)
  | adjust H _ _ _ _ ih => exact ih.append .adjust id id rfl (fun _ => trivial)
  | narrow H U W _ _ ih => exact ih.append (.narrow U W) id id rfl (fun _ => trivial)
  | subsequence H s _ ih => exact ih.append .select id s rfl (fun _ => trivial)

variable {U V : Endpoint source}

theorem Earlier.section_at_regime (h : U.Earlier V) {a : ℕ}
    (steps : V.instructions = U.instructions ++ [.restrict a]) : SectionAtRegime U V a := by
  obtain ⟨read,prior⟩ := Segment.last_instruction h steps
  have act := V.each_section_at_regime _ _ read
  rw [prior,show V.path.length-1+1 = V.path.length by
    have := Endpoint.one_step_length steps; omega,V.atStep_length] at act
  exact act

#print axioms each_section_at_regime
#print axioms Earlier.section_at_regime

end Hilbert16.CleanRoom.Endpoint
