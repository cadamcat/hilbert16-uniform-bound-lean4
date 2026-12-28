import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.PromotionSectionRowFlag
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A logarithmic floor on the selected lower numerical flag

The lower width is read at the actual selected section inputs.
Restricting the numerical chart to the common row room preserves
that exact value, the retained inputs and the inserted exponent.
Source: `05-elimination.tex:593–605,636–649,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (p : Retention I J)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected matched lower chart determines a numerical floor
with the same added rows, exponent and exact selected width. -/
theorem selected_log_floor_receipt {s : ℕ → ℕ} (same : p.SameStage s) (pass : p.Passive)
    (f : Fin J.m → Space (J.n-I.n) → ℝ)
    (an : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → AnalyticAt ℝ (f i) 0)
    (actual : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → ∀ W : PacketRegimeWitness J.field.core,
      ∀ᶠ a in atTop, J.field.core.realBackgroundFunction (W.point a) i =
        f i (fun j => W.point a (Fin.castAdd J.k (Fin.castLE (Nat.sub_le J.n I.n) j))))
    (w : StageWidth J) (c : Option (ℝ × Space J.n))
    (unit : w.unit = match c with | none => .const 1 | some (a,v) => .logUnit a v) :
    ∃ (R : FloorPlan I) (t : ℕ → ℕ), R.extension.scaleCount = J.m ∧ R.extension.freeCount = J.k ∧ R.extension.ordinaryCount = J.n ∧
      StrictMono t ∧ R.extension.subsequence = s ∘ t ∧
      HEq R.extension.signature J.F ∧ HEq R.extension.oldNode p.node ∧ HEq R.free p.free ∧
      HEq R.extension.retainedOrdinary p.ordinary ∧ HEq R.exponent w.exponent ∧ HEq R.remainder c ∧
      (∀ a, HEq (R.extension.flag.sequence.scale a) (J.anchors.flag.scale (t a))) ∧
      (∀ a, HEq (R.extension.flag.ordinary a) (packetOrdinaryInput (J.anchors.point (t a)))) ∧
      (∀ a, R.value a = w.current J (J.anchors.point (t a))) ∧
      FloorPlan.Rows R.extension (fun i g => ∃ j : Fin J.m, i.val = j.val ∧ j ∉ range p.node ∧ j ∉ range J.F.freeNode ∧ HEq g (f j)) := by
  obtain ⟨t,ht,scales,ord,V,op,sub,inside,ordinary,rows⟩ := p.selected_row_flag same pass f an actual
  let S := p.selectedRowFlag s t same.1 ht scales ord V op sub inside
  let R : FloorPlan I := ⟨S,p.free,p.freeNode,ordinary,pass.1,pass.2,w.exponent,w.strict,c⟩
  refine ⟨R,t,rfl,rfl,rfl,ht,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,fun _ => HEq.rfl,fun _ => HEq.rfl,?_,?_⟩
  · intro a
    rw [Width.current_product,unit]
    have scale : J.field.scale (J.anchors.point (t a)) = J.anchors.flag.scale (t a) := by
      funext i
      have hx : J.anchors.point (t a) ∈ J.field.core.realDomain := J.anchors.admissible (t a)
      rw [RealPacketField.scale,dif_pos hx]
      exact (J.anchors.flag_scale (t a) i).symm
    simp only [RealPacketField.monomial,exponentCoordinates_ofCoordinates,scale]
    change R.unit a * Real.exp (-(∑ i, w.exponent i * J.anchors.flag.scale (t a) i)) = _
    congr 1
    cases c with
    | none => rfl
    | some cv =>
      rcases cv with ⟨d,v⟩
      simp only [R,FloorPlan.unit,StageHistory.value,PacketFormula.value,FloorPlan.logUnit_value]
      rfl
  · intro i fresh dep
    obtain ⟨g,an',read,eq⟩ := rows i fresh dep
    exact ⟨g,an',read,i,rfl,fresh,dep,eq ▸ HEq.rfl⟩

/-- The selected matched lower chart determines the exact numerical floor. -/
theorem selected_log_floor {s : ℕ → ℕ} (same : p.SameStage s) (pass : p.Passive)
    (f : Fin J.m → Space (J.n-I.n) → ℝ)
    (an : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → AnalyticAt ℝ (f i) 0)
    (actual : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → ∀ W : PacketRegimeWitness J.field.core,
      ∀ᶠ a in atTop, J.field.core.realBackgroundFunction (W.point a) i =
        f i (fun j => W.point a (Fin.castAdd J.k (Fin.castLE (Nat.sub_le J.n I.n) j))))
    (w : StageWidth J) (c : Option (ℝ × Space J.n))
    (unit : w.unit = match c with | none => .const 1 | some (a,v) => .logUnit a v) :
    ∃ (R : FloorPlan I) (t : ℕ → ℕ), StrictMono t ∧ R.extension.subsequence = s ∘ t ∧
      HEq R.extension.signature J.F ∧ HEq R.extension.oldNode p.node ∧ HEq R.free p.free ∧
      HEq R.extension.retainedOrdinary p.ordinary ∧ HEq R.exponent w.exponent ∧ HEq R.remainder c ∧
      (∀ a, HEq (R.extension.flag.sequence.scale a) (J.anchors.flag.scale (t a))) ∧
      (∀ a, HEq (R.extension.flag.ordinary a) (packetOrdinaryInput (J.anchors.point (t a)))) ∧
      (∀ a, R.value a = w.current J (J.anchors.point (t a))) ∧
      FloorPlan.Rows R.extension (fun i g => ∃ j : Fin J.m, i.val = j.val ∧ HEq g (f j)) := by
  obtain ⟨R,t,_,_,_,ht,clock,signature,node,free,ordinary,exp,remainder,scales,ord,value,rows⟩ :=
    p.selected_log_floor_receipt same pass f an actual w c unit
  refine ⟨R,t,ht,clock,signature,node,free,ordinary,exp,remainder,scales,ord,value,?_⟩
  intro i fresh dep
  obtain ⟨g,an,values,j,eq,_,_,heq⟩ := rows i fresh dep
  exact ⟨g,an,values,j,eq,heq⟩

#print axioms selected_log_floor_receipt
#print axioms selected_log_floor

end Hilbert16.CleanRoom.Retention
