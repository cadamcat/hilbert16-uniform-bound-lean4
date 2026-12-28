import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionNumericalRowTube
import Hilbert16.CleanRoom.Tools.PromotionSectionSaturation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The selected numerical flag of the lower section with its rows

The numerical chart may be restricted to the common open
neighborhoods where the passive added row formulas are exact.
All scales and ordinary coordinates are preserved at the selected
anchors. Source: `02-flags.tex:120–158`, `05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (p : Retention I J)

/-- Narrow only the open numerical chart, preserving the actual
selected flag and every retention. -/
def selectedRowFlag (s t : ℕ → ℕ) (hs : StrictMono s) (ht : StrictMono t)
    (scales : ∀ a i, J.anchors.flag.scale (t a) (p.node i) = I.anchors.flag.scale (s (t a)) i)
    (ordinary : ∀ a i, J.anchors.point (t a) (Fin.castAdd J.k (p.ordinary i)) = I.anchors.point (s (t a)) (Fin.castAdd I.k i))
    (V : Set (Space (J.n+J.m))) (op : IsOpen V) (sub : V ⊆ (packetOrdinaryFlag J.field.core J.anchors).chart)
    (inside : ∀ a, Fin.append ((packetOrdinaryFlag J.field.core J.anchors).ordinary (t a)) (J.anchors.flag.scale (t a)) ∈ V) :
    FlagSaturation (packetOrdinaryFlag I.field.core I.anchors) :=
  let S := p.selectedSaturation s t hs ht scales ordinary
  { S with flag := { S.flag with
      chart := V
      chart_open := op
      selected_inside := inside
      background_analytic := fun i x hx => S.flag.background_analytic i x (sub hx) } }

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Choose the lower numerical saturation with the prescribed added
row functions on an open chart. Its clock remains the selected
cofinal clock of the actual matched section. -/
theorem selected_row_flag {s : ℕ → ℕ} (same : p.SameStage s) (pass : p.Passive)
    (f : Fin J.m → Space (J.n-I.n) → ℝ)
    (an : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → AnalyticAt ℝ (f i) 0)
    (actual : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode → ∀ W : PacketRegimeWitness J.field.core,
      ∀ᶠ a in atTop, J.field.core.realBackgroundFunction (W.point a) i =
        f i (fun j => W.point a (Fin.castAdd J.k (Fin.castLE (Nat.sub_le J.n I.n) j)))) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t)
      (scales : ∀ a i, J.anchors.flag.scale (t a) (p.node i) = I.anchors.flag.scale (s (t a)) i)
      (ordinary : ∀ a i, J.anchors.point (t a) (Fin.castAdd J.k (p.ordinary i)) = I.anchors.point (s (t a)) (Fin.castAdd I.k i))
      (V : Set (Space (J.n+J.m))) (op : IsOpen V) (sub : V ⊆ (packetOrdinaryFlag J.field.core J.anchors).chart)
      (inside : ∀ a, Fin.append ((packetOrdinaryFlag J.field.core J.anchors).ordinary (t a)) (J.anchors.flag.scale (t a)) ∈ V),
      let S := p.selectedRowFlag s t same.1 ht scales ordinary V op sub inside
      S.OrdinaryAddedBackgrounds ∧ FloorPlan.Rows S (fun i g => g = f i) := by
  obtain ⟨v,hv,scale,ord⟩ := p.exactReference_of_sameStage same
  let test (x : Space (J.n+J.k)) := ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode →
    J.field.core.realBackgroundFunction x i = f i (fun j => x (Fin.castAdd J.k (Fin.castLE (Nat.sub_le J.n I.n) j)))
  have all (W : PacketRegimeWitness J.field.core) : ∀ᶠ a in atTop, test (W.point a) := by
    apply eventually_all.mpr
    intro i
    by_cases h : i ∉ range p.node ∧ i ∉ range J.F.freeNode
    · exact (actual i h.1 h.2 W).mono fun _ eq _ _ => eq
    · exact Eventually.of_forall fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)
  let W := reindexPacketRegime J.field.core J.anchors v hv
  obtain ⟨u,hu,V,op,inside,sub,pay⟩ := numerical_flag_on_test W all
  let t := v ∘ u
  have ht : StrictMono t := hv.comp hu
  have scales (a : ℕ) (i : Fin I.m) := scale (u a) i
  have ordinary (a : ℕ) (i : Fin I.n) := ord (u a) i
  let S := p.selectedRowFlag s t same.1 ht scales ordinary V op sub inside
  have zero : FloorPlan.additions S J.b = 0 := by
    funext j
    change J.b (Fin.castLE (Nat.sub_le J.n I.n) j) = 0
    apply pass.2
    intro h
    obtain ⟨i,eq⟩ := h
    have read := pass.1 i
    rw [eq] at read
    change j.val = J.n-I.n+i.val at read
    have lt : j.val < J.n-I.n := j.isLt
    omega
  have values (i : Fin J.m) (fresh : i ∉ range p.node) (dep : i ∉ range J.F.freeNode)
      (z : Space (J.n+J.m)) (hz : z ∈ V) : S.flag.backgroundValue i z =
      f i (FloorPlan.additions S (packetOrdinaryInput (n := J.n) (k := J.m) z)) := by
    have eq := pay z hz i fresh dep
    change S.flag.backgroundValue i z = _ at eq
    convert eq using 1
    congr 1
    funext j
    simp [FloorPlan.additions,packetFlagProjection,Hilbert16.FlagSequences.coordinatePullback,packetOrdinaryInput]
  have anal (i : Fin J.m) (fresh : i ∉ range p.node) (dep : i ∉ range J.F.freeNode) :
      AnalyticAt ℝ (f i ∘ FloorPlan.additions S) J.b := by
    apply AnalyticAt.comp _ ((FloorPlan.additions S).analyticAt _)
    rw [zero]
    exact an i fresh dep
  have common : ∀ᶠ x in 𝓝 J.b, ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode →
      AnalyticAt ℝ (f i ∘ FloorPlan.additions S) x := by
    apply eventually_all.mpr
    intro i
    by_cases h : i ∉ range p.node ∧ i ∉ range J.F.freeNode
    · exact (anal i h.1 h.2).eventually_analyticAt.mono fun _ eq _ _ => eq
    · exact Eventually.of_forall fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)
  obtain ⟨O,ho,openO,base⟩ := mem_nhds_iff.mp common
  refine ⟨t,ht,scales,ordinary,V,op,sub,inside,?_,?_⟩
  · refine ⟨O,openO,base,fun i fresh dep => ⟨f i ∘ FloorPlan.additions S,fun x hx => ho hx i fresh dep,?_⟩⟩
    intro z hz _
    exact values i fresh dep z hz
  · intro i fresh dep
    refine ⟨f i,an i fresh dep,Eventually.of_forall fun x z hz => ?_,rfl⟩
    have eq := values i fresh dep (Fin.append x z) hz
    have read : packetOrdinaryInput (n := J.n) (k := J.m) (Fin.append x z) = x := funext fun j => Fin.append_left _ _ j
    rwa [read] at eq

#print axioms selected_row_flag

end Hilbert16.CleanRoom.Retention
