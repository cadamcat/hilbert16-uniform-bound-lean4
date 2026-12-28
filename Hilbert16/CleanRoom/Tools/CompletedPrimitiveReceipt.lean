import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.AddedRowGerm
import Hilbert16.CleanRoom.Tools.CompletedFloorPlan
import Hilbert16.CleanRoom.Tools.CompletedFloorScales
import Hilbert16.CleanRoom.Tools.CorrectedAtSelection
import Hilbert16.CleanRoom.Tools.FullReferenceReceipt
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.ReferenceUnitBounds
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The permitted completed ordinary flag

Keep the original primitive test and its corrected inputs when the
ordinary block is completed on the same reference sequence. The
added rows agree as germs on their independent added variables.
A fixed power of the pure monomial retains the primitive free room.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X V : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected primitive receipt remains permitted at the completed
chart before a further ordinary change. -/
theorem CompletedPlanData.permitted {R : FloorPlan X} {Q : FloorPlan V} {v u : ℕ → ℕ}
    (data : CompletedPlanData R Q v u) (B : Segment X X V) (plain : B.Plain) (hits : B.Hits)
    (dim : V.n = X.n) (hv : StrictMono v) (receipt : R.FullReferenceReceipt B v)
    (lim : Tendsto R.value atTop (𝓝 0)) : Q.Permitted (Segment.identity V) [] := by
  have matched : ∀ a, R.extension.subsequence a = X.indexAt V B.earlier (v a) := by
    obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,t,ht,points,corr,room⟩ := receipt
    exact fun a => (points a).2.1
  have widths := data.pure_values B plain hits dim matched
  have same : X.frame = V.frame := by rw [← X.first_frame,← V.first_frame,B.earlier.same_first]
  rcases X with ⟨TagX,mX,kX,nX,dX,FX,bX,YX,BX,HX⟩
  rcases V with ⟨TagV,mV,kV,nV,dV,FV,bV,YV,BV,HV⟩
  change (⟨mX,kX,FX⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨mV,kV,FV⟩ at same
  have hm := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.1) same
  have hk := congrArg (fun e : Σ (m : ℕ) (k : ℕ), FlagSignature m k => e.2.1) same
  have hF : HEq FX FV := by cases same; rfl
  change mX = mV at hm
  change kX = kV at hk
  change nV = nX at dim
  subst mV
  subst kV
  subst nV
  obtain rfl := eq_of_heq hF
  let X := HX.endpoint
  let V := HV.endpoint
  change Segment X X V at B
  change FloorPlan X at R
  change FloorPlan V at Q
  obtain ⟨hu,scaleCount,freeCount,ordinaryCount,signature,node,free,exponent,pure,clock,ordinary,freeValues,rowEq⟩ := data
  rcases Q with ⟨⟨⟨⟨M,K,N,G,flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩,
    freeW,preserveW,ordinaryW,retainW,centerW,exponentW,strictW,remainderW⟩
  change M = R.extension.scaleCount at scaleCount
  change K = R.extension.freeCount at freeCount
  change N = R.extension.ordinaryCount at ordinaryCount
  subst M
  subst K
  subst N
  change HEq G R.extension.signature at signature
  obtain rfl := eq_of_heq signature
  change HEq embed R.extension.oldNode at node
  change HEq freeW R.free at free
  obtain rfl := eq_of_heq node
  obtain rfl := eq_of_heq free
  let W : FlagSaturation (EliminationCharts.packetOrdinaryFlag V.field.core V.anchors) :=
    ⟨⟨⟨R.extension.scaleCount,R.extension.freeCount,R.extension.ordinaryCount,R.extension.signature,
      flag,sub,strict,R.extension.oldNode,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩
  let Q : FloorPlan V := ⟨W,R.free,preserveW,ordinaryW,retainW,centerW,exponentW,strictW,remainderW⟩
  change Q.Permitted (Segment.identity V) []
  obtain ⟨U,L,d,c,Z,D,H,g,s,size,prim,gnode,gfree,rows,t,ht,points,corr,room⟩ := receipt
  change L-V.first.n = R.extension.ordinaryCount-X.n at size
  have firstLE : V.first.n ≤ L := by
    have card := Fintype.card_le_of_injective g.ordinary g.ordinary.injective
    rw [Fintype.card_fin,Fintype.card_fin] at card
    exact card
  have size' : L-V.first.n = Q.extension.ordinaryCount-V.n := size
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castLE (size ▸ Nat.sub_le L V.first.n) : Fin (R.extension.ordinaryCount-X.n) → Fin L)
  have prefixZero : π c = 0 := by
    funext j
    change c (Fin.castLE _ j) = 0
    apply prim.2.2.1.2
    rintro ⟨i,eq⟩
    have shift := prim.2.2.1.1 i
    change (g.ordinary i).val = (L-V.first.n)+i.val at shift
    change g.ordinary i = Fin.castLE _ j at eq
    rw [eq,Fin.val_castLE] at shift
    have bound : j.val < R.extension.ordinaryCount-X.n := j.isLt
    omega
  have newRows : Q.primitiveRows (Z 0).core (size' ▸ Nat.sub_le L V.first.n) := by
    intro i fresh dep
    obtain ⟨f,an,left,g',anG,germ,real,formal⟩ := rows i fresh dep
    obtain ⟨f',an',right,read⟩ := rowEq i fresh dep
    have eq := R.added_row_germ_unique i an an' left right
    have lift : Tendsto π (𝓝 c) (𝓝 (0 : Space (R.extension.ordinaryCount-X.n))) := by
      rw [← prefixZero]
      exact π.continuous.continuousAt
    have same := lift.eventually eq
    refine ⟨f',an',?_,g',anG,?_,real,formal⟩
    · exact read i rfl
    · exact germ.trans same
  have hk' : V.first.k = kX := V.first_k
  have ranges : range g.free = range R.free := heq_range hk' gfree
  change sub = v ∘ u at clock
  have refs (a : ℕ) : (fun j => flag.sequence.scale a (R.extension.signature.freeNode j)) =
      (fun j => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j)) := by
    funext j
    by_cases mem : j ∈ range R.free
    · obtain ⟨i,rfl⟩ := mem
      have left := Q.old_free a i
      change flag.sequence.scale a (R.extension.signature.freeNode (R.free i)) =
        V.field.freeInput (V.anchors.point (sub a)) i at left
      rw [clock,Function.comp_apply] at left
      have right := R.old_free (u a) i
      have read := hits.explicit (V.anchors.point (v (u a))) (V.anchors.admissible _) i
      have oldClock : B.index (v (u a)) = R.extension.subsequence (u a) :=
        (congrFun plain.index _).trans (matched (u a)).symm
      have exactAnchor : B.input (V.anchors.point (v (u a))) = X.anchors.point (R.extension.subsequence (u a)) :=
        (hits.exact_hit _).trans (congrArg X.anchors.point oldClock)
      have freeId : B.oldFree i = i := by rw [plain.oldFree]; rfl
      rw [exactAnchor,freeId] at read
      exact left.trans (read.symm.trans right.symm)
    · exact freeValues a j j rfl mem
  have newRoom : Q.addedRoom (Z 0).core.freeDomain id := by
    obtain ⟨pw,C,hpw,hC,oldRoom⟩ := room
    refine ⟨2*pw,C,by omega,hC,?_⟩
    filter_upwards [hu.tendsto_atTop.eventually oldRoom,widths,
      hu.tendsto_atTop.eventually (R.pureValue_comparable lim).2] with a old width cmp
    dsimp only at old ⊢
    simp only [id_eq] at old ⊢
    intro x close fixed
    apply old x
    · rw [← refs]
      apply close.trans_le
      change C * Q.value a ^ (2*pw) ≤ C * R.value (u a) ^ pw
      rw [show Q.value a = R.pureValue (u a) from width,pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) cmp.2 _) hC.le
    · intro j
      exact (fixed j).trans (congrFun (refs a) (R.free j))
  refine ⟨U,L,d,c,Z,D,H,g,s,size',prim,gnode,gfree,newRows,id,v ∘ u,t ∘ u,strictMono_id,
    hv.comp hu,ht.comp hu,by simp,?_,corr.select hu,newRoom⟩
  intro a
  refine ⟨?_,?_,(points (u a)).2.2.1,?_,?_⟩
  · change V.index (sub a) = V.index (v (u a))
    rw [clock]
    rfl
  · change sub a = V.indexAt V (Segment.identity V).earlier ((v ∘ u) a)
    rw [V.indexAt_self_RetestFreeCorrectionCase,clock]
    rfl
  · intro j fresh l same
    have small : j.val < R.extension.ordinaryCount-X.n := by
      by_contra! hlarge
      have hj := j.isLt
      change j.val < L at hj
      have hi : j.val - (R.extension.ordinaryCount-X.n) < V.first.n := by omega
      let i : Fin V.first.n := ⟨j.val-(R.extension.ordinaryCount-X.n),hi⟩
      apply fresh
      refine ⟨i,Fin.ext ?_⟩
      have shift := prim.2.2.1.1 i
      change (g.ordinary i).val = (L-V.first.n) + i.val at shift
      change (g.ordinary i).val = j.val
      change (g.ordinary i).val = (L-V.first.n) + (j.val-(R.extension.ordinaryCount-X.n)) at shift
      omega
    have read := (points (u a)).2.2.2.1 j fresh l same
    exact read.trans (ordinary a l l rfl (same ▸ small)).symm
  · intro j fresh
    exact ((points (u a)).2.2.2.2 j fresh).trans (congrFun (refs a) j).symm

#print axioms CompletedPlanData.permitted

end Hilbert16.CleanRoom.FloorPlan
