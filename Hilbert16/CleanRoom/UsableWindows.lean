import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefix
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticWindows
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.UsableRead
import Hilbert16.LocalElimination.TestLaws
/-! # Usable preimages and the owning transition window -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))

section

variable (sign : Bool) (α : PacketLabel M)

/-- Preimages of uses keep their exact sign, owner and region.
An owning fringe is never enlarged to a full band by this
operation. Source: `04-calculus.tex:95–109,128–134,623–652`. -/
theorem inputLabels_usable {R : PacketRequest M N K c}
    (t : PacketTest G N c (H.inputPlan ok adm laws R).working)
    {z : ℂ} (exposed : UsableRead (t.weaken (H.inputPlan ok adm laws R).refines) sign α z)
    (β : PacketLabel M) (label : β ∈ H.inputLabels ok adm laws sign α) :
    UsableRead t sign β z := by
  classical
  have weak := (H.inputPlan ok adm laws R).refines
  have depth := H.inputLabels_same ok adm laws sign α label
  rcases exposed with ⟨requested,j,atBand,inside⟩ | ⟨u,request,main,rfl,rfl,own,inside⟩
  · refine .inl ⟨?_,j,depth.trans atBand,⟨t.weaken_domain_subset weak inside.1,inside.2⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(sign,α),requested,Finset.mem_image.mpr ⟨β,label,rfl⟩⟩)
  · refine .inr ⟨{ u with label := β },?_,main,rfl,rfl,?_,?_⟩
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨u,request,?_⟩
      rw [main]
      exact List.mem_map.mpr ⟨β,Finset.mem_toList.mpr label,rfl⟩
    · simpa only [owned,depth] using own
    · cases part : u.region <;> simp only [usableRegion,part] at inside ⊢
      · exact ⟨t.weaken_domain_subset weak inside.1,inside.2⟩
      · exact t.weaken_collar_subset weak inside
      · exact t.weaken_fringe_subset weak inside

end

variable {R : PacketRequest M N K c}

theorem usable_parent (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe) :
    UsableRead t u.sign ⟨u.band.castSucc,u.prefixValues⟩ z := by
  classical
  exact .inl ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨u,hu,rfl⟩)),u.band,rfl,fringe.1,fringe.2.2⟩

theorem usable_child (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (v : ℝ) (hv : v ∈ (sourcePrefixTruncation (H.analyticTree ok adm laws)
      u.sign u.band u.prefixValues u.budget).terms) :
    UsableRead t u.sign (PacketLabel.child u.band u.prefixValues v) z := by
  let use : PacketDomainUse M :=
    ⟨u.sign,PacketLabel.child u.band u.prefixValues v,none,u.band,.fringe⟩
  have item : use ∈ H.fringeUses ok adm laws u :=
    List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩
  exact .inr ⟨use,List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,item⟩),rfl,rfl,rfl,
    .inr (.inl ⟨rfl,rfl⟩),fringe⟩

theorem usable_zero (u : TransitionRequest M) (hu : u ∈ R.transitions)
    (t : PacketTest G N c (H.analyticWindows ok adm laws R).working)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (zero : u.prefixValues = 0) :
    UsableRead t u.sign ⟨u.band.castSucc,0⟩ z ∧ UsableRead t u.sign ⟨u.band.succ,0⟩ z := by
  have raw := H.usable_parent ok adm laws u hu t fringe
  have tail := H.usable_child ok adm laws u hu t fringe 0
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

#print axioms inputLabels_usable
#print axioms usable_parent
#print axioms usable_child
#print axioms usable_zero

end Hilbert16.CleanRoom.RawStack
