import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionNumericalRowGerm
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionPrimitiveRowReceipt
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed new rows on the actual physical member

The lower numerical realization's primitive row models are
tested at the actual selected member's first chart. They remain
passive through the physical parent and identify the same
numeric row germs as the original calibrated physical flag.
Source: `04-calculus.tex:1121–1133,05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G D J G' D' U : Endpoint source}
  {B : Segment X I V} {δ : NumericalWidth} {v : ℕ → ℕ}

private theorem range_cast {a a' b b' : ℕ} {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'}
    (dom : a' = a) (cod : b' = b) (same : HEq g f) (i : Fin b') :
    i ∈ range g ↔ Fin.cast cod i ∈ range f := by
  subst a'
  subst b'
  rw [eq_of_heq same,Fin.cast_eq_self]

private theorem free_range_cast {m k m' k' : ℕ} {F : FlagSignature m k} {G : FlagSignature m' k'}
    (hm : m' = m) (hk : k' = k) (same : HEq G F) (i : Fin m') :
    i ∈ range G.freeNode ↔ Fin.cast hm i ∈ range F.freeNode := by
  subst m'
  subst k'
  rw [eq_of_heq same,Fin.cast_eq_self]

/-- Selection and ordinary reanchoring preserve the already
passive block of a physical parent. -/
theorem KeepsFirst.reanchored_parent {e : ℕ}
    (steps : G'.instructions = U.instructions ++ [.select,.select,.adjust])
    (keep : ∀ q ∈ U.path, KeepsFirst e q.instruction) :
    ∀ q ∈ G'.path, KeepsFirst e q.instruction := by
  intro q hq
  have instr : q.instruction ∈ G'.instructions := List.mem_map.mpr ⟨q,hq,rfl⟩
  rw [steps] at instr
  rcases List.mem_append.mp instr with old | new
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp old
    rw [← eq]
    exact keep r hr
  · simp at new
    rcases new with h | h <;> rw [h] <;> trivial

namespace FloorPlan

variable (S : PhysicalLowerPlan (G := G) B δ v)

private theorem endRow_cast {e e' i : ℕ} {f : Space e → ℝ} {g : Space e' → ℝ}
    (size : e = e') (eq : HEq f g) (row : EndRow G' e f i) :
    EndRow G' e' g i := by
  subst e'
  rwa [← eq_of_heq eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The primitive-row receipt of the actual measured
lower member pays precisely the ambient physical numeric row
models, using analytic uniqueness on the common selected flag. -/
theorem final_row_models (oldSec : SectionOf G D) (oldFields : I.SelectedFields D v)
    (newSec : SectionOf G' D')
    (primitive : S.lower.PrimitiveRowsAtStart J) (first : G'.first = J.first)
    (keep : ∀ q ∈ G'.path, KeepsFirst (S.lower.extension.ordinaryCount-I.n) q.instruction) :
    S.physical.ReferenceRowModels G' := by
  have oldDim : I.n = D.n := by obtain ⟨_,_,rfl,_,_,_⟩ := oldFields; rfl
  have oldDimM : I.m = G.m := by
    have d : I.m = D.m := by obtain ⟨_,_,rfl,_,_,_⟩ := oldFields; rfl
    exact d.trans oldSec.2.2.2.1.current.choose
  have size : S.lower.extension.ordinaryCount-I.n = S.physical.extension.ordinaryCount-G.n := by
    have a := S.ordinaryCount
    have b := oldSec.1
    omega
  intro i fresh dep
  let j := Fin.cast S.scaleCount.symm i
  have cast : Fin.cast S.scaleCount j = i := by apply Fin.ext; rfl
  have freshJ : j ∉ range S.lower.extension.oldNode := by
    intro h
    apply fresh
    have r := (range_cast oldDimM S.scaleCount S.node j).mp h
    rwa [cast] at r
  have depJ : j ∉ range S.lower.extension.signature.freeNode := by
    intro h
    apply dep
    have r := (free_range_cast S.scaleCount S.freeCount S.signature j).mp h
    rwa [cast] at r
  obtain ⟨f,an,values,k,eq,g,ag,same,physical⟩ := S.row j freshJ depJ
  have sameIndex : k = i := Fin.ext eq.symm
  subst k
  obtain ⟨f₀,a₀,values₀,row⟩ := S.lower.primitive_rows_on_parent primitive first keep j freshJ depJ
  have germ := S.lower.numerical_row_germ_unique j a₀ an values₀ values
  have active := row.congr_germ newSec.zero_parent_base germ
  have index : j.val = i.val := rfl
  exact ⟨g,ag,physical, endRow_cast size same (index ▸ active)⟩

#print axioms final_row_models

end FloorPlan
end Hilbert16.CleanRoom
