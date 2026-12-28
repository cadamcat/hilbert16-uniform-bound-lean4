import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
/-! # The conditioning profile under the same executed width substitutions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

def PrefixData.asThickness (D : PrefixData I) (C : Segment X I E) : PrefixData I :=
  { D with shape := C.asThickness.shape }

theorem PrefixData.asThickness_agrees (D : PrefixData I) (agree : D.agrees C) :
    (D.asThickness C).agrees C.asThickness := by
  obtain ⟨_,eqs,sites,rooms,charges⟩ := agree
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro a
    simp only [Segment.equations,Segment.asThickness_interval]
    exact eqs a
  · intro a
    simp only [Segment.sites,Segment.asThickness_interval]
    exact sites a
  · intro a site mem
    change site ∈ C.asThickness.sites a at mem
    simp only [Segment.sites,Segment.asThickness_interval] at mem
    exact rooms a site mem
  · intro γ mem
    change γ ∈ Factors.inventory I.F I.instructions (C.changes.map Change.asThickness) at mem
    rw [Change.asThickness_inventory] at mem
    exact charges γ mem

set_option backward.isDefEq.respectTransparency false in
/-- Each completed-prefix layout is the same real layout on its
width-one grouping. In particular every generator and local trial
estimate is reconstructed on the same independent coordinates. -/
theorem Segment.completed_asThickness {D : PrefixData I} {ρ : ℕ → ℝ} {order j : ℕ}
    (old : C.Completed j ρ order D) :
    C.asThickness.Completed j ρ order (D.asThickness C) := by
  unfold Segment.Completed at old ⊢
  dsimp only at old ⊢
  rw [Segment.asThickness_stage,Segment.asThickness_structuralIndex]
  obtain ⟨B,tail,ret,clock,changes,hit,e,r,L,assemble,records,extra,forward⟩ := old
  refine ⟨B.asThickness,tail,ret,clock,?_,hit,e,r,L.asThickness,assemble,records,extra,forward⟩
  change B.changes.map Change.asThickness = (C.changes.map Change.asThickness).take j
  rw [← List.map_take,changes]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original ordinary and power profiles pay the regrouped
width substitutions. The only modified structural entry is their
width-one grouping. -/
theorem PrefixInvariant.asThickness {D : PrefixData I} {ρ : ℕ → ℝ} {order : ℕ}
    (old : PrefixInvariant C D ρ order)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    PrefixInvariant C.asThickness (D.asThickness C) ρ order := by
  obtain ⟨agree,none,initial,done,tests⟩ := old
  have gen : C.GeneratorsAt E ρ D := by
    simpa only [C.stage_last] using (done C.changes.length le_rfl).2
  refine PrefixInvariant.of_completed unit (D.asThickness_agrees agree)
    (C.asThickness_noRestriction none) initial gen ?_
  intro j hj
  have le : j ≤ C.changes.length := by simpa [Segment.asThickness] using hj
  exact Segment.completed_asThickness (done j le).1

theorem Layout.asThickness_controlled {L : Layout C e r} {D : PrefixData I} {ρ : ℕ → ℝ}
    {order : ℕ} {accuracy : Option ℕ} (controlled : L.Controlled D ρ order accuracy)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) :
    L.asThickness.Controlled (D.asThickness C) ρ order accuracy := by
  obtain ⟨hit,inv,records,extra,bounds⟩ := controlled
  have length : (D.asThickness C).shape.length = D.shape.length := by
    change C.asThickness.shape.length=D.shape.length
    rw [← inv.1.1]
    exact Change.asThickness_shape_length _
  have hit' : C.asThickness.Hits :=
    ⟨hit.slots,hit.analytic,hit.inside,hit.current,hit.explicit,hit.values,hit.strict,hit.exact_hit⟩
  refine ⟨hit',inv.asThickness unit,?_,?_,?_⟩
  · rw [length]
    change List.ofFn L.records = D.recordOrder D.shape.length
    exact records
  · rw [length]
    change List.ofFn L.exogenous = D.exogenousOrder D.shape.length
    exact extra
  · rw [length]
    change L.Bounds (C.hitScale ρ) order (D.powers D.shape.length) accuracy
    exact bounds

#print axioms PrefixData.asThickness_agrees
#print axioms Segment.completed_asThickness
#print axioms PrefixInvariant.asThickness
#print axioms Layout.asThickness_controlled

end Hilbert16.CleanRoom
