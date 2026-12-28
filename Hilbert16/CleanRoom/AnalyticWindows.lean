import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticAdmission
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # The finite windows needed by the actual analytic transitions -/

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

open Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R R' : PacketRequest M N K c}

open Hilbert16.CleanRoom.Refinement

def parentLabel (u : TransitionRequest M) : Bool × PacketLabel M :=
  (u.sign,⟨u.band.castSucc,u.prefixValues⟩)

open Classical in
/-- Each transition asks for its own parent label and for the
actual children of its truncated window on its owning fringe.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–109,280–313`. -/
def analyticWindows (R : PacketRequest M N K c) : PacketPlan R where
  working := { R with
    labels := R.labels ∪ (R.transitions.map parentLabel).toFinset
    domainUses := R.domainUses ++ R.transitions.flatMap (H.fringeUses ok adm laws) }
  refines := ⟨Finset.subset_union_left,Subset.rfl,Subset.rfl,fun _ h => List.mem_append_left _ h,
    le_rfl,fun _ => le_rfl,fun _ h => h,Subset.rfl,le_rfl,le_rfl,
    le_rfl,Subset.rfl,Subset.rfl,fun _ h => h⟩

theorem window_parent (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe) :
    Paid t u.sign ⟨u.band.castSucc,u.prefixValues⟩ z := by
  classical
  exact .inl ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨u,hu,rfl⟩)),u.band,rfl,BandRoom.fringe_subset_belowSide _ fringe⟩

theorem window_child (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (v : ℝ) (hv : v ∈ (sourcePrefixTruncation (H.analyticTree ok adm laws)
      u.sign u.band u.prefixValues u.budget).terms) :
    Paid t u.sign (PacketLabel.child u.band u.prefixValues v) z := by
  let use : PacketDomainUse M :=
    ⟨u.sign,PacketLabel.child u.band u.prefixValues v,none,u.band,.fringe⟩
  have item : use ∈ H.fringeUses ok adm laws u :=
    List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩
  exact .inr ⟨use,List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,item⟩),rfl,rfl,rfl,
    .inr (.inl ⟨rfl,rfl⟩),fringe⟩

theorem window_zero (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (zero : u.prefixValues = 0) :
    Paid t u.sign ⟨u.band.castSucc,0⟩ z ∧ Paid t u.sign ⟨u.band.succ,0⟩ z := by
  have raw := H.window_parent ok adm laws u hu t fringe
  have tail := H.window_child ok adm laws u hu t fringe 0
    (((sourcePrefixTruncation _ _ _ _ _).exact_terms 0).mpr
      ⟨H.analyticTree_zero ok adm laws _ _ _,show 0 < max 0 u.budget + 1 from
        by linarith [le_max_left (0 : ℝ) u.budget]⟩)
  rw [zero] at raw tail
  have eq : PacketLabel.child u.band 0 0 = (⟨u.band.succ,0⟩ : PacketLabel M) := by
    refine congrArg (fun y : Space (u.band.val+1) => (⟨u.band.succ,y⟩ : PacketLabel M)) ?_
    funext i
    induction i using Fin.lastCases <;> simp
  rw [eq] at tail
  exact ⟨raw,tail⟩

#print axioms analyticWindows
#print axioms window_child
#print axioms window_zero

end Hilbert16.CleanRoom.RawStack
