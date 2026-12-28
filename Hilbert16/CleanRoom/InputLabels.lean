import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputSelection
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # Original analytic input labels on each requested region -/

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

open Hilbert16.AnalyticOperations Hilbert16.CleanRoom.Refinement

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (sign : Bool) (α : PacketLabel M)

def inputLabels (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i)) (sign : Bool)
    (α : PacketLabel M) :=
  completedRawInputLabels (H.analyticTuple ok adm laws) sign α

theorem inputLabels_same {β : PacketLabel M} (h : β ∈ H.inputLabels ok adm laws sign α) :
    β.1 = α.1 := by
  classical
  unfold inputLabels completedRawInputLabels at h
  split at h
  · contradiction
  rcases Finset.mem_insert.mp h with rfl | letter
  · rfl
  obtain ⟨w,_,mem⟩ := Finset.mem_biUnion.mp letter
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  rfl

theorem inputLabels_base (short : α.1.val ≠ M) :
    (⟨α.1,0⟩ : PacketLabel M) ∈ H.inputLabels ok adm laws sign α := by
  classical
  simp only [inputLabels,completedRawInputLabels,ite_eq_right short]
  exact Finset.mem_insert_self _ _

theorem inputLabels_factor (short : α.1.val ≠ M) (w : H.letters ok adm laws sign α)
    (j : Fin w.1.val.length) :
    (⟨α.1,exponentCoordinates α.1.val (w.1.val.get j)⟩ : PacketLabel M) ∈
      H.inputLabels ok adm laws sign α := by
  classical
  simp only [inputLabels,completedRawInputLabels,ite_eq_right short]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨w,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)

def inputPlan (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
    (R : PacketRequest M N K c) :=
  completedRawSourcePlan (H.analyticTuple ok adm laws) R

/-- Preimages of uses keep their exact sign, owner and region.
An owning fringe is never enlarged to a full band by this
operation. Source: `04-calculus.tex:95–109,128–134,623–652`. -/
theorem inputLabels_paid {R : PacketRequest M N K c}
    (t : PacketTest G N c (H.inputPlan ok adm laws R).working)
    {z : ℂ} (exposed : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign α z)
    (β : PacketLabel M) (label : β ∈ H.inputLabels ok adm laws sign α) :
    Paid t sign β z := by
  classical
  have weak := (H.inputPlan ok adm laws R).refines
  have depth := H.inputLabels_same ok adm laws sign α label
  rcases exposed with ⟨requested,j,atBand,inside⟩ | ⟨u,request,main,rfl,rfl,own,inside⟩
  · refine .inl ⟨?_,j,depth.trans atBand,t.ownerRegion_weaken_subset weak sign j .band inside⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(sign,α),requested,Finset.mem_image.mpr ⟨β,label,rfl⟩⟩)
  · refine .inr ⟨{ u with label := β },?_,main,rfl,rfl,?_,?_⟩
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨u,request,?_⟩
      rw [main]
      exact List.mem_map.mpr ⟨β,Finset.mem_toList.mpr label,rfl⟩
    · simpa only [owned,depth] using own
    · exact t.ownerRegion_weaken_subset weak u.sign u.owner u.region inside

#print axioms inputLabels_same
#print axioms inputLabels_factor
#print axioms inputLabels_paid

end Hilbert16.CleanRoom.RawStack
