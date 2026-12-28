import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The lower start of a zero section

When the chart of a retested block is a zero section, the start of the
block is reached from its stage one step before by a zero section: the
retest replays every operation of the chart once, after its front
selections, and a replayed zero section is a zero section.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:302–318,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The start of a retested block whose chart ends with a zero section is
reached by a zero section from its stage one step before. -/
theorem Segment.RetestsStagesPlain.last_section {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStagesPlain) {U W' : Endpoint source} {a : ℕ}
    (sec : Z.instructions = U.instructions ++ [.restrict a]) (hW' : W'.Earlier I)
    (len : W'.path.length + (Z.path.length - U.path.length) = I.path.length) :
    ∃ l, ActualStep W' I (.restrict l) := by
  have lenZ : Z.path.length = U.path.length + 1 := by
    have h := congrArg List.length sec
    simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at h
    exact h
  have lenI : W'.path.length + 1 = I.path.length := by omega
  have last : ∃ l, I.instructions[W'.path.length]? = some (.restrict l) := by
    rcases stages with ⟨rfl,_,_⟩ | ⟨skip,_,whole,_,_⟩
    · refine ⟨a,?_⟩
      have hU : W'.path.length = U.instructions.length := by
        simp only [Endpoint.instructions,List.length_map]
        omega
      rw [sec,hU,List.getElem?_append_right le_rfl]
      simp
    · have hlen := whole.length_eq
      simp only [List.length_drop] at hlen
      have hiZ : U.path.length < Z.path.length := by omega
      have hiI : U.path.length < (I.path.drop skip).length := by simp only [List.length_drop]; omega
      obtain ⟨_,_,_,_,gstep,_⟩ := whole.get hiZ hiI
      have oldIns : (Z.path.get ⟨U.path.length,hiZ⟩).instruction = .restrict a := by
        have e : Z.instructions[U.path.length]? = some (.restrict a) := by
          rw [sec,show U.path.length = U.instructions.length by simp [Endpoint.instructions],
            List.getElem?_append_right le_rfl]
          simp
        rw [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem hiZ] at e
        simpa using e
      rw [oldIns] at gstep
      obtain ⟨l,hl⟩ := Retention.step_restriction _ gstep
      refine ⟨l,?_⟩
      have pos : W'.path.length = skip + U.path.length := by omega
      have hiI' : skip + U.path.length < I.path.length := by omega
      rw [Endpoint.instructions,List.getElem?_map,pos,List.getElem?_eq_getElem hiI',Option.map_some,← hl]
      congr 2
      simp [List.get_eq_getElem,List.getElem_drop]
  obtain ⟨l,hl⟩ := last
  refine ⟨l,?_⟩
  have step := I.each_actual W'.path.length (.restrict l) hl
  rwa [hW'.atStep_length,show W'.path.length + 1 = I.path.length from lenI,I.atStep_length] at step

#print axioms Segment.RetestsStagesPlain.last_section

end Hilbert16.CleanRoom
