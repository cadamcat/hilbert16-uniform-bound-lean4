import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Transport
/-! # The ordinary affine map of the normalized directional ancestor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y : Endpoint source}
  {i : Fin (X.d+1)} {p : ℕ} {z : Fin Y.n}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual directional normalization stores one scalar and
then performs the affine change. Its ordinary inverse map is the
fixed affine coordinate map of that instruction. -/
theorem axis.ordinary_affine_read (ax : axis X i p Y z) :
    ∃ (c : Space X.n) (L : Space X.n ≃L[ℝ] Space X.n),
      ∀ x : Space (Y.n+Y.k),
        X.field.ordinaryInput (X.inputAt Y ax.1 x) =
          affineOrdinaryMap X.b c L (fun j => x (Fin.castAdd Y.k (Fin.cast ax.2.1.symm j))) := by
  obtain ⟨prior,dim,norm,last,nz,c,L,steps⟩ := ax
  let off := X.instructions.length
  have pos₀ : Y.atStep off = X := by
    simpa only [off,Endpoint.instructions,List.length_map] using prior.atStep_length
  have len : Y.path.length=off+2 := by
    have read := congrArg List.length steps
    simpa only [List.length_append,List.length_cons,List.length_nil,Endpoint.instructions,List.length_map,off] using read
  have pos₂ : Y.atStep (off+2) = Y := by rw [← len,Y.atStep_length]
  have first : Y.instructions[off]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have second : Y.instructions[off+1]? = some (.affine X.b c L) := by
    rw [steps,List.getElem?_append_right (by dsimp [off]; omega : X.instructions.length ≤ off+1)]
    rw [show off+1-X.instructions.length=1 by simp [off]]
    rfl
  have h₁ := Y.each_store _ _ first
  rw [pos₀] at h₁
  obtain ⟨adm,ok,pos,can,pos₁⟩ := h₁ (X.division i nz) rfl
  let H := X.history.absorb (X.division i nz) adm ok pos can
  let Q := H.endpoint
  have earlier : X.Earlier Q := (X.history.storeSegment _ adm ok pos can).earlier
  have next := Y.each_affine _ _ second
  rw [← show Q=Y.atStep (off+1) from pos₁,show off+1+1=off+2 by omega,pos₂] at next
  obtain ⟨c',L',canMove,points,eq,result⟩ := next X.n X.b c L rfl
  let G := H.move (.affine X.b c' L') canMove points
  have result' : G.endpoint=Y := result
  have later : Q.Earlier G.endpoint := H.move_earlier _ canMove points
  have readMove : Q.inputAt G.endpoint later = (Move.affine X.b c' L').input X.k :=
    H.move_inputAt _ canMove points _
  have ordinary : ∀ x : Space (G.endpoint.n+G.endpoint.k),
      X.field.ordinaryInput (X.inputAt G.endpoint (earlier.trans later) x) =
        affineOrdinaryMap X.b c' L' (fun j => x (Fin.castAdd G.endpoint.k j)) := by
    intro x
    have storeMap : X.inputAt Q earlier = id := X.history.absorb_inputAt _ adm ok pos can earlier
    rw [Endpoint.inputAt_trans earlier later,storeMap,Function.comp_apply,id_eq,readMove]
    funext j
    exact affinePacketInput_ordinary _ _ _ _ _
  refine ⟨c',L',?_⟩
  subst Y
  exact ordinary

#print axioms axis.ordinary_affine_read

end Hilbert16.CleanRoom.InductionCases
