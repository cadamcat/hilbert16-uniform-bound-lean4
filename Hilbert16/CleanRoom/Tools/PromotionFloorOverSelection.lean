import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.Tools.PromotionSelectedFlag
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! # The lower numerical plan over its original selected chart

The selected calculated lower chart has the actual original
numerical flag on its exact selected clock. A numerical expansion
on that chart gives the same expansion over the original lower
chart, with the clocks composed and all added row data unchanged.
Source: `05-elimination.tex:636–649,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- Read exactly the same numerical floor over its original lower
chart, including every retained embedding and the new flag itself. -/
theorem over_selected_fields_receipt (selected : I.SelectedFields J s) (hs : StrictMono s)
    (R : FloorPlan J)
    {test : Fin R.extension.scaleCount → (Space (R.extension.ordinaryCount-J.n) → ℝ) → Prop}
    (rows : Rows R.extension test) :
    ∃ Q : FloorPlan I, Q.extension.scaleCount = R.extension.scaleCount ∧
      Q.extension.freeCount = R.extension.freeCount ∧ Q.extension.ordinaryCount = R.extension.ordinaryCount ∧
      Q.extension.subsequence = s ∘ R.extension.subsequence ∧
      HEq Q.extension.signature R.extension.signature ∧ HEq Q.extension.flag R.extension.flag ∧
      HEq Q.extension.oldNode R.extension.oldNode ∧ HEq Q.free R.free ∧
      HEq Q.extension.retainedOrdinary R.extension.retainedOrdinary ∧
      HEq Q.exponent R.exponent ∧ HEq Q.remainder R.remainder ∧ Q.value = R.value ∧
      (∀ a, HEq (Q.extension.flag.sequence.scale a) (R.extension.flag.sequence.scale a)) ∧
      (∀ a, HEq (Q.extension.flag.ordinary a) (R.extension.flag.ordinary a)) ∧
      Rows Q.extension (fun i g => ∃ j f, i.val = j.val ∧ HEq g f ∧ test j f) := by
  have flag := selected.numeric_flag hs
  obtain ⟨B,H,rfl,free,points,time⟩ := selected
  have exactFlag : packetOrdinaryFlag I.field.core B =
      Hilbert16.FlagSequences.restrictFlag (packetOrdinaryFlag I.field.core I.anchors) s hs := eq_of_heq flag
  let E := R.extension
  have scales (a : ℕ) (i : Fin I.m) : B.flag.scale a i = I.anchors.flag.scale (s a) i :=
    congrArg (fun G => G.sequence.scale a i) exactFlag
  have background (a : ℕ) (i : Fin I.m) : B.flag.background a i = I.anchors.flag.background (s a) i :=
    congrArg (fun G => G.sequence.background a i) exactFlag
  have ordinary (a : ℕ) (i : Fin I.n) : B.point a (Fin.castAdd I.k i) = I.anchors.point (s a) (Fin.castAdd I.k i) :=
    congrFun (congrFun points a) (Fin.castAdd I.k i)
  let S : FlagSaturation (packetOrdinaryFlag I.field.core I.anchors) := {
    scaleCount := E.scaleCount
    freeCount := E.freeCount
    ordinaryCount := E.ordinaryCount
    signature := E.signature
    flag := E.flag
    subsequence := s ∘ E.subsequence
    strictMono := hs.comp E.strictMono
    oldNode := E.oldNode
    old_scale := fun a i => (E.old_scale a i).trans (scales (E.subsequence a) i)
    old_dependent := E.old_dependent
    old_background := fun a i dep => (E.old_background a i dep).trans (background (E.subsequence a) i)
    old_coefficient := E.old_coefficient
    no_new_old_terms := E.no_new_old_terms
    saturated := E.saturated
    retainedOrdinary := E.retainedOrdinary
    retained_values := fun a i => (E.retained_values a i).trans (ordinary (E.subsequence a) i) }
  let Q : FloorPlan I := ⟨S,R.free,R.preserves,R.ordinary,R.retained,R.centered,R.exponent,R.strict,R.remainder⟩
  refine ⟨Q,rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,?_,fun a => HEq.rfl,fun a => HEq.rfl,?_⟩
  · funext a
    cases h : R.remainder <;> simp [Q,S,E,FloorPlan.value,FloorPlan.unit,h]
  · intro i fresh dep
    obtain ⟨f,an,values,ok⟩ := rows i fresh dep
    exact ⟨f,an,values,i,f,rfl,HEq.rfl,ok⟩

/-- The numerical plan has the same row chart over its original selected reference. -/
theorem over_selected_fields (selected : I.SelectedFields J s) (hs : StrictMono s)
    (R : FloorPlan J) (rows : Rows R.extension (fun _ _ => True)) :
    ∃ Q : FloorPlan I, Q.extension.subsequence = s ∘ R.extension.subsequence ∧
      HEq Q.extension.signature R.extension.signature ∧ HEq Q.extension.flag R.extension.flag ∧
      HEq Q.extension.oldNode R.extension.oldNode ∧ HEq Q.free R.free ∧
      HEq Q.extension.retainedOrdinary R.extension.retainedOrdinary ∧
      HEq Q.exponent R.exponent ∧ HEq Q.remainder R.remainder ∧ Q.value = R.value ∧
      Rows Q.extension (fun _ _ => True) := by
  obtain ⟨Q,_,_,_,clock,sig,flag,node,free,ordinary,exponent,remainder,value,_,_,test⟩ :=
    over_selected_fields_receipt selected hs R rows
  exact ⟨Q,clock,sig,flag,node,free,ordinary,exponent,remainder,value,test.forget⟩

#print axioms over_selected_fields_receipt
#print axioms over_selected_fields

end Hilbert16.CleanRoom.FloorPlan
