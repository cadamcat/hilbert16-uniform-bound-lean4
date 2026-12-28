import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalReferenceSelection
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # The physical reference of the selected derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

private theorem reached_exists {goal : Endpoint source → Prop} (h : Reached source goal) :
    ∃ U, goal U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,data⟩ := h
  exact ⟨_,data⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected projection has its physical reference in the very
same regular ambient chart which precedes the zero section. -/
theorem projected.physical_reference_receipts_with_regular {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun Y => Reached source fun W => Reached source fun J =>
      ∃ (z : Fin Y.n) (a : ℕ) (dim : W.n = a+1)
        (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z),
        ∃ (axisH : axis X i p Y z) (B : Segment Y Y W), SectionOf W J ∧
          B.Plain ∧ (∀ c ∈ B.changes, c.Structural) ∧
          (∀ q, X.indexAt Y axisH.1 (Y.indexAt W start (W.indexAt Z (step.trans pick) q)) = s q) ∧
          (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧
            ∀ c ∈ tail, c = .select) ∧
        ∃ x : ℕ → Space (W.n+W.k),
          Tracks W.anchors.point W.b x (W.indexAt Z (step.trans pick)) ∧
          (∀ q, x q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w q) ∧
          (∀ q j, j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) →
            x q j = W.inputAt Z (step.trans pick) (Z.anchors.point q) j) ∧
          (∀ᶠ q in atTop, x q ∈ W.field.core.realDomain ∧
            Y.inputAt W start (x q) =
              Y.anchors.point (Y.indexAt Z ((start.trans step).trans pick) q) ∧
            X.inputAt Y axisH.1 (Y.inputAt W start (x q)) = X.anchors.point (s q) ) ∧
          ∃ (b : Space a) (u : Space 1), Y.n = a+1 ∧
            W.instructions = Y.instructions ++
              [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
              Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
                (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) := by
  obtain ⟨Y',z',prior',_,axis',_,_,_,retained,_⟩ := reached_exists h.center_line
  obtain ⟨_,hs,clock,_,_,small,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axisH,center,dimJ,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let prior := (start.trans step).trans pick
  have length : Y'.path.length = Y.path.length := by
    obtain ⟨_,_,_,_,_,_,_,s'⟩ := axis'
    obtain ⟨_,_,_,_,_,_,_,s⟩ := axisH
    have eq₁ : Y'.path.length = X.path.length+2 := by
      simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil]
        using congrArg List.length s'
    have eq₂ : Y.path.length = X.path.length+2 := by
      change HY.endpoint.path.length = X.path.length+2
      simpa only [Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil]
        using congrArg List.length s
    exact eq₁.trans eq₂.symm
  have sameY : Y' = Y :=
    prior'.atStep_length.symm.trans ((congrArg Z.atStep length).trans prior.atStep_length)
  subst Y'
  have sameZ : z' = z := Fin.ext (by
    have a := axis'.2.2.2.1
    have b := axisH.2.2.2.1
    change z'.val+1 = Y.n at a
    change z.val+1 = Y.n at b
    omega)
  subst z'
  obtain ⟨dim,_,_,_,zero⟩ := W.restrict_inputAt step sectionSteps
  let later := step.trans pick
  have zeroW (q : ℕ) : W.inputAt Z later (Z.anchors.point q)
      (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = 0 := by
    rw [Endpoint.inputAt_trans step pick,Function.comp_apply]
    exact zero _ _ (by simp)
  have oldValue (q : ℕ) : w q = derivativeValues Y z p (Y.indexAt Z (start.trans later) q) := by
    rw [read,Endpoint.indexAt_trans start later,Endpoint.indexAt_trans step pick]
    rfl
  obtain ⟨x,track,physical,unchanged,exactHits⟩ := physical_regular_reference b u axisH.2.2.1 hp
    dimY axisH.2.2.2.1 dim start later steps w small oldValue zeroW retained
  let B : Segment Y Y W :=
    { retention := Retention.identity Y
      clock := id
      initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩
      earlier := start
      sameFlag := (Endpoint.Earlier.current start).choose.symm
      sameFree := (Endpoint.Earlier.oldFree start).choose
      changes := [.store ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1)),
        .regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
          (PacketFormula.base (Fin.last Y.d).castSucc :
            PacketFormula (Y.d+2) (a+1) Y.m Y.k))]
      expands := by rw [steps]; simp [Change.instructions,List.append_assoc]; rfl }
  have tick (q : ℕ) : X.indexAt Y axisH.1 (Y.indexAt Z prior q) = s q := by
    apply X.history.strict.injective
    have e₁ := congrFun (Endpoint.ancestor_clock axisH.1).2 (Y.indexAt Z prior q)
    have e₂ := congrFun (Endpoint.ancestor_clock prior).2 q
    exact e₁.trans (e₂.trans (clock q))
  apply HY.endpoint.reached
  apply HW.endpoint.reached
  apply HJ.endpoint.reached
  refine ⟨z,a,dim,start,step,pick,axisH,B,SectionOf.of_restrict step sectionSteps,⟨rfl,rfl⟩,?_,?_,tail,x,track,physical,unchanged,?_,⟨b,u,dimY,steps⟩⟩
  · intro c hc
    change c ∈ [.store _, .regular b u 0 _] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  · intro q
    have eq := congrFun (Endpoint.indexAt_trans start later) q
    exact (congrArg (X.indexAt Y axisH.1) eq).symm.trans (tick q)
  obtain ⟨B₀,plain,hits,_,_,_⟩ := axis_segment axisH
  filter_upwards [exactHits] with q hq
  refine ⟨hq.1,hq.2,?_⟩
  have original := hits.exact_hit (Y.indexAt Z prior q)
  rw [plain.input,plain.index] at original
  change X.inputAt Y axisH.1 (Y.anchors.point (Y.indexAt Z prior q)) =
    X.anchors.point (X.indexAt Y axisH.1 (Y.indexAt Z prior q)) at original
  rw [hq.2,original,tick q]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected projection has its physical reference in the very
same regular ambient chart which precedes the zero section. -/
theorem projected.physical_reference_receipts {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun Y => Reached source fun W => Reached source fun J =>
      ∃ (z : Fin Y.n) (a : ℕ) (dim : W.n = a+1)
        (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z),
        ∃ (axisH : axis X i p Y z) (B : Segment Y Y W), SectionOf W J ∧
          B.Plain ∧ (∀ c ∈ B.changes, c.Structural) ∧
          (∀ q, X.indexAt Y axisH.1 (Y.indexAt W start (W.indexAt Z (step.trans pick) q)) = s q) ∧
          (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧
            ∀ c ∈ tail, c = .select) ∧
        ∃ x : ℕ → Space (W.n+W.k),
          Tracks W.anchors.point W.b x (W.indexAt Z (step.trans pick)) ∧
          (∀ q, x q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w q) ∧
          (∀ q j, j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) →
            x q j = W.inputAt Z (step.trans pick) (Z.anchors.point q) j) ∧
          ∀ᶠ q in atTop, x q ∈ W.field.core.realDomain ∧
            Y.inputAt W start (x q) =
              Y.anchors.point (Y.indexAt Z ((start.trans step).trans pick) q) ∧
            X.inputAt Y axisH.1 (Y.inputAt W start (x q)) = X.anchors.point (s q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits,_⟩ :=
    h.physical_reference_receipts_with_regular hp
  apply HY.endpoint.reached
  apply HW.endpoint.reached
  apply HJ.endpoint.reached
  exact ⟨z,a,dim,start,step,pick,axisH,B,sect,Bp,Bst,tick,tail,x,track,physical,unchanged,exactHits⟩

theorem projected.physical_references {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (hp : 0 < p) :
    Reached source fun Y => Reached source fun W => Reached source fun J =>
      ∃ (z : Fin Y.n) (a : ℕ) (dim : W.n = a+1)
        (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z),
        ∃ (axisH : axis X i p Y z), SectionOf W J ∧
        ∃ x : ℕ → Space (W.n+W.k),
          Tracks W.anchors.point W.b x (W.indexAt Z (step.trans pick)) ∧
          (∀ q, x q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w q) ∧
          (∀ q j, j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) →
            x q j = W.inputAt Z (step.trans pick) (Z.anchors.point q) j) ∧
          ∀ᶠ q in atTop, x q ∈ W.field.core.realDomain ∧
            Y.inputAt W start (x q) =
              Y.anchors.point (Y.indexAt Z ((start.trans step).trans pick) q) ∧
            X.inputAt Y axisH.1 (Y.inputAt W start (x q)) = X.anchors.point (s q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,HY,_,_,_,_,_,_,_,_,_,HW,_,_,_,_,_,_,_,_,_,HJ,
    z,a,dim,start,step,pick,axisH,B,sect,_,_,_,_,x,track,physical,unchanged,exactHits⟩ :=
    h.physical_reference_receipts hp
  apply HY.endpoint.reached
  apply HW.endpoint.reached
  apply HJ.endpoint.reached
  exact ⟨z,a,dim,start,step,pick,axisH,sect,x,track,physical,unchanged,exactHits⟩

#print axioms projected.physical_reference_receipts_with_regular
#print axioms projected.physical_reference_receipts
#print axioms projected.physical_references

end Hilbert16.CleanRoom.InductionCases
