import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedBoundaryExponent
import Hilbert16.CleanRoom.Tools.RetestedBoundaryWidth
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RetestedInitialTestsOnCut
import Hilbert16.CleanRoom.Tools.RetestedPromotionSensitivities
import Hilbert16.CleanRoom.Tools.RetestedRecordBoundaries
import Hilbert16.CleanRoom.Tools.RetestedResidualChain
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.CleanRoom.Tools.RetestedThicknessAtBoundary
import Hilbert16.FlagSequences.ExponentTransport
/-! # The initial reference tests of a paired promotion

The actual first store identifies the retained exponent, direct and
feedback inputs, and the original chain through the neutral prefix.
Source: `05-elimination.tex:103–175,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K}

set_option backward.isDefEq.respectTransparency false in
/-- The initial chain and the two logarithmic sensitivities are the
transported reference tests. For a bounded residual the background
condition is tested on the actual promotion stage. -/
theorem Retention.StageReceipts.retested_promotion_reference {skip : ℕ} (receipt : p.StageReceipts skip)
    (B : Segment X I E) (C : Segment X J K) (offset : J.path.length = I.path.length + skip)
    (ordinary : K.n = E.n) (q : Retention I J) (insertion : p.sameInsertion q)
    (start : C.retention = B.retention.compose q)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes)
    (calculus : Packages.FormulaPacketClosure source)
    {i d l d' l' : ℕ} {a : Space l} {a' : Space l'}
    {v : Promotion l I.m I.k} {v' : Promotion l' J.m J.k}
    {c : Option (PacketFormula d (l+1) I.m I.k)} {c' : Option (PacketFormula d' (l'+1) J.m J.k)}
    (old : B.changes[i]? = some (.promotion d a v c))
    (new : C.changes[i]? = some (.promotion d' a' v' c'))
    (placed : v.retains v' q.free)
    (residual : RetestedResidual q.free (.promotion d a v c) (.promotion d' a' v' c'))
    (ok : B.validChange i (.promotion d a v c))
    (background : ∀ (g : Retention (B.stage i) (C.stage i)) (s : ℕ → ℕ),
      g.SameStage s → p.sameInsertion g → ∀ j, v.residual = .bounded j →
      ∀ k ∉ range (B.stage i).F.freeNode, ∀ ξ : Fin ((B.stage i).n+(B.stage i).k),
        noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
          (fun x => (B.stage i).field.core.realBackgroundFunction x k) →
        noBackgroundEdge (C.stage i).anchors.point (C.stage i).field.core.realDomain (g.position ξ)
          (fun x => (C.stage i).field.core.realBackgroundFunction x (g.node k))) :
    C.ReferenceAdmission i (.promotion d' a' v' c') := by
  intro w' ξ' z' width' direct' feedback' _ first'
  have first := (B.retested_record_boundary C pairs i).2.trans first'
  obtain ⟨correction,w,ξ,z,width,direct,feedback,_,oldTests,_,_,_⟩ := ok
  obtain ⟨chain,sensitivity⟩ := oldTests first
  refine ⟨?_,receipt.retested_promotion_sensitivity B C offset ordinary q insertion pairs calculus
    old new residual w width correction direct feedback sensitivity w' width' direct' feedback'⟩
  have head := B.head_at_own_width old (v.width.corrected c) rfl w width
  obtain ⟨g,s,same,keep,literal⟩ := receipt.matched_boundary_width B C offset pairs old new _ _ head rfl
  have node := keep.1.trans insertion.1.symm
  have exponent := matched_promotion_exponent B C i q g node old new w width literal
  have free := keep.2.1.trans insertion.2.1.symm
  obtain ⟨_,nU,_,kU⟩ := B.width_store_dimensions old (v.width.corrected c) rfl
  obtain ⟨_,nV,_,kV⟩ := C.width_store_dimensions new (v'.width.corrected c') rfl
  have count := keep.2.2.2
  rw [ordinary,Nat.sub_self] at count
  have lower : (B.stage i).n ≤ (C.stage i).n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  have arity : (C.stage i).n = (B.stage i).n := by omega
  have positions (j : Fin ((B.stage i).n)) : (g.ordinary j).val = j.val := by
    simpa only [count,Nat.zero_add] using keep.2.2.1.1 j
  obtain ⟨x,_,hx,_,hx',_⟩ := g.retained_promotion_slots arity positions v v' nU nV kU kV
    (f := q.free) free (by
      cases hv : v.residual <;> cases hv' : v'.residual <;>
        simpa only [RetestedResidual,hv,hv'] using residual)
  have dx : x = ξ := eq_of_heq (hx.trans direct.symm)
  have dx' : g.position ξ = ξ' :=
    eq_of_heq ((heq_of_eq (congrArg g.position dx.symm)).trans (hx'.trans direct'.symm))
  have widthEq : g.raiseWidth w = w' := eq_of_heq (literal.trans width'.symm)
  have oldFrame := (B.earlier_stage i).frame
  have newFrame := (C.earlier_stage i).frame
  have absent : ∀ j, v.residual = .bounded j →
      ∀ k, Factors.used I.F v.exponent k →
        let u := Fin.cast (congrArg (fun t : Σ m k : ℕ, FlagSignature m k => t.1) oldFrame) k
        noBackgroundEdge (B.stage i).anchors.point (B.stage i).field.core.realDomain ξ
          (fun x => (B.stage i).field.core.realBackgroundFunction x u) →
        noBackgroundEdge (C.stage i).anchors.point (C.stage i).field.core.realDomain (g.position ξ)
          (fun x => (C.stage i).field.core.realBackgroundFunction x (g.node u)) := by
    intro j bounded k used
    apply background g s same keep j bounded _ _ ξ
    exact dependent_on_frame oldFrame used.1
  have rebuilt := g.reindexed_residual_chain_on_frames q oldFrame newFrame node free placed exponent
    same B.retention w ξ chain (fun _ => absent)
  rwa [← start,widthEq,dx'] at rebuilt

#print axioms Retention.StageReceipts.retested_promotion_reference

end Hilbert16.CleanRoom
