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
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.LinearReduction
/-! # The affine input of the normalized direction

Storage of the normalized field leaves the inputs unchanged. The
following affine instruction gives exactly the inverse ordinary
map, before the regular derivative replacement.
Source: `05-elimination.tex:691–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y : Endpoint source} {i : Fin (X.d+1)}

set_option backward.isDefEq.respectTransparency false in
/-- The actual map of the normalization and its affine step is
exactly the indicated affine map on the independent inputs. -/
theorem axis_affine_input (prior : X.Earlier Y)
    (nz : ¬ (X.slots i).core.tree.array.IsZero) (c : Space X.n) (L : Space X.n ≃L[ℝ] Space X.n)
    (steps : Y.instructions = X.instructions ++ [.absorb (X.division i nz),.affine X.b c L]) :
    HEq (X.inputAt Y prior) (affinePacketInput X.k X.b c L) := by
  let j := X.path.length
  have pos₀ : Y.atStep j = X := prior.atStep_length
  have len : Y.path.length = j+2 := by
    simpa only [j,Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil]
      using congrArg List.length steps
  have pos₂ : Y.atStep (j+2) = Y := by rw [← len,Y.atStep_length]
  have first : Y.instructions[j]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    rw [show j-X.instructions.length = 0 by simp [j,Endpoint.instructions]]
    rfl
  have second : Y.instructions[j+1]? = some (.affine X.b c L) := by
    rw [steps,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    rw [show j+1-X.instructions.length = 1 by simp [j,Endpoint.instructions]]
    rfl
  have store := Y.each_store j _ first
  rw [pos₀] at store
  obtain ⟨adm,ok,pos,can,after⟩ := store _ rfl
  let H := X.history.absorb (X.division i nz) adm ok pos can
  have atH : H.endpoint = Y.atStep (j+1) := after
  have move := Y.each_affine (j+1) _ second
  rw [← atH,show j+1+1 = j+2 by omega,pos₂] at move
  obtain ⟨c',L',ok',points,instr,atY⟩ := move X.n X.b c L rfl
  obtain ⟨_,_,hc,hL⟩ := Instruction.affine.inj instr
  have cEq : c = c' := eq_of_heq hc
  have lEq : L = L' := eq_of_heq hL
  subst c
  subst L
  subst Y
  let h₁ : X.Earlier H.endpoint := (X.history.storeSegment (X.division i nz) adm ok pos can).earlier
  let M := Move.affine H.endpoint.b c' L'
  let h₂ := H.move_earlier M ok' points
  change HEq (X.inputAt (H.move M ok' points).endpoint (h₁.trans h₂)) (affinePacketInput X.k X.b c' L')
  apply heq_of_eq
  have firstMap : X.inputAt H.endpoint h₁ = id := X.history.absorb_inputAt (X.division i nz) adm ok pos can h₁
  have nextMap : H.endpoint.inputAt (H.move M ok' points).endpoint h₂ = affinePacketInput X.k X.b c' L' :=
    H.move_inputAt M ok' points h₂
  calc
    _ = X.inputAt H.endpoint h₁ ∘ H.endpoint.inputAt (H.move M ok' points).endpoint h₂ := Endpoint.inputAt_trans h₁ h₂
    _ = id ∘ affinePacketInput X.k X.b c' L' := congrArg₂ (· ∘ ·) firstMap nextMap
    _ = _ := rfl

/-- The finite-dimensional reindexing realizes a heterogeneous
identity of maps as an ordinary identity of their values. -/
private theorem affine_read_cast {N M K : ℕ} (h : N = M)
    {f : Space N → Space K} {g : Space M → Space K}
    (eq : HEq f g) (x : Space N) : f x = g (spaceCongr h x) := by
  subst M
  obtain rfl := eq_of_heq eq
  rfl

/-- The affine inverse of the actual normalization has a fixed
linear derivative throughout the entire ordinary and free space. -/
theorem axis_affine_back {r : ℕ} {z : Fin Y.n} (axisH : axis X i r Y z) :
    ∃ (back : Space (X.n+X.k) → Space (Y.n+Y.k))
      (D : Space (X.n+X.k) →L[ℝ] Space (Y.n+Y.k)),
      Function.LeftInverse back (X.inputAt Y axisH.1) ∧ ∀ x, HasFDerivAt back D x := by
  obtain ⟨prior,dim,_,_,nz,c,L,steps⟩ := axisH
  obtain ⟨free,_⟩ := Endpoint.inputAt_free prior
  let eq : Y.n+Y.k = X.n+X.k := congrArg₂ (· + ·) dim free.symm
  let e := spaceCongr eq
  let linear := ordinaryBlockLinear X.k L.symm.toContinuousLinearMap
  let back := e.symm ∘ affinePacketInput X.k c X.b L.symm
  let D := e.symm.toContinuousLinearMap.comp linear
  refine ⟨back,D,?_,?_⟩
  · intro x
    change e.symm (affinePacketInput X.k c X.b L.symm (X.inputAt Y prior x)) = x
    rw [affine_read_cast eq (axis_affine_input prior nz c L steps) x]
    have inv : affinePacketInput X.k c X.b L.symm (affinePacketInput X.k X.b c L (e x)) = e x := by
      simpa only [ContinuousLinearEquiv.symm_symm] using affinePacketInput_inverse (k := X.k) c X.b L.symm (e x)
    exact (congrArg e.symm inv).trans (e.symm_apply_apply x)
  · intro x
    have affine : HasFDerivAt (affinePacketInput X.k c X.b L.symm) linear x := by
      change HasFDerivAt (fun y => Fin.append (c-L.symm X.b) 0 + linear y) linear x
      exact linear.hasFDerivAt.const_add _
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x affine

#print axioms axis_affine_back

#print axioms axis_affine_input

end Hilbert16.CleanRoom.InductionCases
