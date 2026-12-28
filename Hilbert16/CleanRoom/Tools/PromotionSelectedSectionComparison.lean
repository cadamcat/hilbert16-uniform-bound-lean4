import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionSectionComparison
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # The common selection for two calculated zero sections

After the physical flag is tested, choose a single cofinal clock
for projecting its anchors to zero. The older physical parent is
selected on precisely the matched clock, so its original zero
section has the same selected lower fields and anchors. Source:
`05-elimination.tex:233–269,383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {TE TD : Type} {ME MD KE KD l l' dE dD : ℕ}
  {FE : FlagSignature ME KE} {FD : FlagSignature MD KD}
  {YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0}
  {YD : Fin (dD+1) → RealPacketField TD FD (l'+1) 0}
  {BE : PacketRegimeWitness (YE 0).core} {BD : PacketRegimeWitness (YD 0).core}
  (HE : StageHistory source YE BE) (HD : StageHistory source YD BD)
  (p : Retention HE.endpoint HD.endpoint)
  (okE : ((Move.section l).calculate YE).isSome)
  (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The selected refined physical parent and both immediate zero
sections have the same chronological comparison and the literal
selected old lower fields. The lower clock is the induced common
clock, not an independent choice. -/
theorem selected_section_comparison {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention HE.endpoint.first HD.endpoint.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t),
      let u := s ∘ t
      let hu : StrictMono u := chron.1.1.comp ht
      let E := (HE.subsequence u hu).endpoint
      let D := (HD.subsequence t ht).endpoint
      ∃ (J K : Endpoint source) (old : SectionOf E J) (new : SectionOf D K)
        (q : Retention J K) (g : Retention E D),
        q.Starts id ∧ q.chronological id ∧ p.sameInsertion q ∧ p.sameInsertion g ∧ g.Starts id ∧
        (HE.move (Move.section l) okE SE).endpoint.SelectedFields J u ∧
        (∀ i : Fin J.n, (g.ordinary (Fin.cast old.1.symm i.castSucc)).val = (q.ordinary i).val) ∧
        (g.ordinary (Fin.cast old.1.symm (Fin.last J.n))).val = K.n := by
  obtain ⟨okD,t,ht,SD⟩ := (calculus.1 HD.endpoint).2.1 (Move.section l')
  let u := s ∘ t
  have hu : StrictMono u := chron.1.1.comp ht
  let HE' := HE.subsequence u hu
  let HD' := HD.subsequence t ht
  let E := HE'.endpoint
  let D := HD'.endpoint
  let g := p.selectAnchors hu ht
  have gc : g.chronological id := p.chronological_selectAnchors hu ht chron strictMono_id (Eventually.of_forall fun _ => rfl)
  have keep : p.sameInsertion g := ⟨HEq.rfl,HEq.rfl,gc.2.1,rfl⟩
  have primitive' : ∃ (h : Retention E.first D.first) (v : ℕ → ℕ), h.Primitive v ∧ g.sameInsertion h := by
    have firstE : E.first = HE.endpoint.first := (HE.subsequence_earlier u hu).first_eq_RestrictionAncestorFields.symm
    have firstD : D.first = HD.endpoint.first := (HD.subsequence_earlier t ht).first_eq_RestrictionAncestorFields.symm
    rw [firstE,firstD]
    obtain ⟨h,v,hp,ins⟩ := primitive
    exact ⟨h,v,hp,ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,ins.2.2.2.trans keep.2.2.2.symm⟩
  have gs : g.Starts id := Or.inr ⟨gc.general,gc.1.formulas,gc.1.leading,Retention.firstCompared_of_primitive primitive'⟩
  have SE' : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE HE'.endpoint.anchors.point) := by
    refine ⟨reindex SE.choose u hu,?_⟩
    funext a
    exact congrFun SE.choose_spec (u a)
  let HJ := HE'.move (Move.section l) okE SE'
  let HK := HD'.move (Move.section l') okD SD
  let J := HJ.endpoint
  let K := HK.endpoint
  obtain ⟨q,qs,qc,ins,ordinary,last⟩ := section_comparison HE' HD' g okE okD SE' SD gc primitive'
  let old : SectionOf E J := SectionOf.of_restriction (HE'.move_earlier (Move.section l) okE SE')
    (HE'.move_instructions (Move.section l) okE SE')
  let new : SectionOf D K := SectionOf.of_restriction (HD'.move_earlier (Move.section l') okD SD)
    (HD'.move_instructions (Move.section l') okD SD)
  have fields : (HE.move (Move.section l) okE SE).endpoint.SelectedFields J u := by
    apply StageHistory.selectedFields (HE.move (Move.section l) okE SE) HJ rfl rfl u
    · change SE'.choose.point = SE.choose.point ∘ u
      rw [SE'.choose_spec,SE.choose_spec]
      rfl
    · let earlier := HE'.move_earlier (Move.section l) okE SE'
      let before := HE.subsequence_earlier u hu
      let orig := HE.move_earlier (Move.section l) okE SE
      rw [earlier.index_eq, HE'.move_indexAt (Move.section l) okE SE' earlier, Function.comp_id,
        before.index_eq, HE.subsequence_indexAt u hu before,orig.index_eq,HE.move_indexAt (Move.section l) okE SE orig,Function.comp_id]
  refine ⟨t,ht,J,K,old,new,q,g,qs,qc,⟨ins.1.trans keep.1,ins.2.1.trans keep.2.1,ins.2.2.1,ins.2.2.2.trans keep.2.2.2⟩,keep,gs,fields,?_,?_⟩
  · intro i
    exact congrArg Fin.val (ordinary i)
  · exact congrArg Fin.val last

#print axioms selected_section_comparison

end Hilbert16.CleanRoom.Retention
