import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticDemand
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PlannedLetters
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Simultaneous growth requests for the positive Taylor letters -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.PacketCalculus Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (Q : Fin s → PacketRequest M N K c)

open Classical in
/-- Each child used on a fringe also receives the label
request for its own band. The numerical controls are kept.
Source: `04-calculus.tex:95–109,245–285,288–313,632–652`. -/
def growthLabels (u : TransitionRequest M) : Finset (Bool × PacketLabel M) :=
  Finset.univ.biUnion fun i => (H.growthChildren ok adm laws Q u i).image
    (fun a => (u.sign,PacketLabel.child u.band 0 a))

open Classical in
def growthUses (u : TransitionRequest M) : List (PacketDomainUse M) :=
  (H.growthLabels ok adm laws Q u).toList.map
    (fun p => ⟨p.1,p.2,none,u.band,.fringe⟩)

open Classical in
def growthRequest (R : PacketRequest M N K c) (r : ℕ) :=
  let I := (H.analyticDemand ok adm laws R r).working
  { I with
    labels := I.labels ∪ R.transitions.toFinset.biUnion (H.growthLabels ok adm laws Q)
    domainUses := I.domainUses ++ R.transitions.flatMap (H.growthUses ok adm laws Q) }

theorem growthRequest_extends (R : PacketRequest M N K c) (r : ℕ) :
    (H.analyticDemand ok adm laws R r).working.GrowthExtension
      (H.growthRequest ok adm laws Q R r) := by
  classical
  exact ⟨⟨Finset.subset_union_left,Subset.rfl,Subset.rfl,fun _ h => List.mem_append_left _ h,
    le_rfl,fun _ => le_rfl,fun _ h => h,Subset.rfl,le_rfl,le_rfl,
    le_rfl,Subset.rfl,Subset.rfl,fun _ h => h⟩,rfl,Subset.rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem growthRequest_charge {R : PacketRequest M N K c} (r : ℕ)
    (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (i : Fin s) (a : ℝ) (ha : a ∈ H.growthChildren ok adm laws Q u i) :
    (u.sign,PacketLabel.child u.band 0 a) ∈ (H.growthRequest ok adm laws Q R r).labels := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨u,List.mem_toFinset.mpr hu,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩⟩)

theorem growthRequest_fringe {R : PacketRequest M N K c} (r : ℕ)
    (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (i : Fin s) (a : ℝ) (ha : a ∈ H.growthChildren ok adm laws Q u i) :
    (⟨u.sign,PacketLabel.child u.band 0 a,none,u.band,.fringe⟩ : PacketDomainUse M) ∈
      (H.growthRequest ok adm laws Q R r).domainUses := by
  classical
  have item : (u.sign,PacketLabel.child u.band 0 a) ∈ H.growthLabels ok adm laws Q u :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr
    ⟨_,Finset.mem_toList.mpr item,rfl⟩⟩)

#print axioms growthRequest_fringe
#print axioms growthRequest_extends
#print axioms growthRequest_charge

end Hilbert16.CleanRoom.RawStack
