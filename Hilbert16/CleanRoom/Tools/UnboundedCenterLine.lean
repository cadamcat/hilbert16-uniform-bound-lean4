import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.Tools.UnboundedCenterGap
/-! # The common lower inputs of physical and center points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

private theorem selected_follows (tail : List Instruction) (selects : ∀ i ∈ tail, i = .select)
    (j : InputPlace) : Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    have eq := selects i List.mem_cons_self
    subst i
    exact ⟨j,rfl,ih (fun i hi => selects i (List.mem_cons_of_mem _ hi))⟩

/-- All independent inputs other than the distinguished directional
coordinate agree exactly at a center point and its original physical
anchor. The original slot and its normalizing factor are read on the
same clock. -/
theorem projected.center_line {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) :
    Reached source fun Y => ∃ (z : Fin Y.n) (prior : Y.Earlier Z)
      (nz : ¬ (X.slots i).core.tree.array.IsZero),
      axis X i p Y z ∧
      (∀ a, Y.samples (Fin.last Y.d) (Y.indexAt Z prior a) =
        X.samples i (s a) / X.leadingSize i nz (s a)) ∧
      (∀ a, w a = derivativeValues Y z p (Y.indexAt Z prior a)) ∧
      (∀ a, (Z.slots j).value (Z.anchors.point a) = Y.history.value
        ((PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1))
        (Y.inputAt Z prior (Z.anchors.point a))) ∧
      (∀ a (q : Fin (Y.n+Y.k)), q ≠ Fin.castAdd Y.k z →
        Y.inputAt Z prior (Z.anchors.point a) q =
          Y.anchors.point (Y.indexAt Z prior a) q) ∧
      ∀ a, ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
        (Y.slots (Fin.last Y.d)).value (Y.inputAt Z prior (Z.anchors.point a)) = 0 := by
  obtain ⟨_,_,clock,_,_,_,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axisH,center,dim,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let prior := (start.trans step).trans pick
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  obtain ⟨rest,eq,selects⟩ := tail
  have full : Z.instructions =
      Y.instructions ++ ([.absorb f] ++ Replacement.regular b u 0 g ++ [.restrict a] ++ rest) := by
    rw [eq,sectionSteps,steps]
    simp only [f,g,List.append_assoc]
    rfl
  have suff : Z.instructions.drop Y.instructions.length =
      [.absorb f] ++ Replacement.regular b u 0 g ++ [.restrict a] ++ rest := by
    rw [full,List.drop_append_of_le_length le_rfl]
    simp
  have retained := Z.retained_suffixes Y prior
  have retainedAnchors := Z.retained_anchor_suffixes Y prior
  rw [suff] at retained retainedAnchors
  have noAdjust : ∀ i ∈ [.absorb f] ++ Replacement.regular b u 0 g ++ [.restrict a] ++ rest,
      i ≠ .adjust := by
    intro instr hi bad
    subst instr
    simp [Replacement.regular,Replacement.withFresh] at hi
    exact Instruction.noConfusion (selects .adjust hi)
  obtain ⟨h₁,_,maps⟩ := retained
  obtain ⟨h₂,anchors⟩ := retainedAnchors noAdjust
  obtain ⟨nz,physical⟩ := axisH.normalized_samples
  have idx : ∀ a, X.indexAt Y axisH.1 (Y.indexAt Z prior a) = s a := by
    intro a
    apply X.history.strict.injective
    have e₁ := congrFun (Endpoint.ancestor_clock axisH.1).2 (Y.indexAt Z prior a)
    have e₂ := congrFun (Endpoint.ancestor_clock prior).2 a
    exact e₁.trans (e₂.trans (clock a))
  have stored : Z.instructions[Y.instructions.length]? = some (.absorb f) := by
    rw [full,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  apply HY.endpoint.reached
  refine ⟨z,prior,nz,axisH,?_,?_,?_,?_,?_⟩
  · intro a
    rw [physical,idx]
  · intro a
    rw [read,Endpoint.indexAt_trans (start.trans step) pick,Endpoint.indexAt_trans start step]
    rfl
  · intro a
    exact prior.stored f stored j (slot'.trans slot) _ (Z.anchors.admissible a)
  · intro q v ne
    let place := InputPlace.ofIndex v
    have ret : place.retained a := by
      unfold place
      induction v using Fin.addCases with
      | left v =>
        rw [InputPlace.ofIndex_left]
        change v.val < a
        have different : v ≠ z := fun e => ne (congrArg (Fin.castAdd Y.k) e)
        have zlast := axisH.2.2.2.1
        have vl := v.isLt
        by_contra! h
        exact different (Fin.ext (by omega))
      | right v => simp [InputPlace.ofIndex_right,InputPlace.retained]
    have follow : Follows Instruction.keeps
        ([.absorb f] ++ Replacement.regular b u 0 g ++ [.restrict a] ++ rest) place place := by
      rw [follows_append]
      refine ⟨place,?_,selected_follows rest selects place⟩
      rw [follows_append]
      refine ⟨place,?_,(follows_single _ _ _ _).mpr ⟨ret,rfl⟩⟩
      rw [follows_append]
      exact ⟨place,(follows_single _ _ _ _).mpr rfl,Replacement.withFresh_keeps b u 0 g _ ret⟩
    have valid := InputPlace.valid_index v
    have lhs := (maps place place follow valid).2 (Z.anchors.point q)
    have rhs := (anchors place place follow valid).2 q
    exact ((InputPlace.read_index _ v).symm.trans lhs).trans
      (rhs.symm.trans (InputPlace.read_index _ v))
  · intro a
    exact center_gap b u dimY axisH.2.2.2.1 start step pick steps sectionSteps
      _ (Z.anchors.admissible a)

#print axioms projected.center_line

end Hilbert16.CleanRoom.InductionCases
