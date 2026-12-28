import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.StructuralList
/-! # The next-to-top derivative stored after the center sum

The even sum is stored before the regular derivative replacement.
This store keeps the old scalar as exactly the same function of the
independent inputs, including its directional derivatives.
Source: `05-elimination.tex:710–743`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y Z : Endpoint source} {r l a : ℕ} {z : Fin Y.n}

/-- Read the two actual consecutive stores of the center sum and
the derivative at the same independent inputs of the earlier chart. -/
theorem projected_derivative_store (h : Y.Earlier Z) (dim : Y.n = a+1) (last : z.val = a)
    (sumRead : Z.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))))
    (derivativeRead : Z.instructions[Y.instructions.length+1]? = some (.absorb
      ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))))
    (j : Fin (Z.d+1)) (index : j.val = Y.d+2)
    (x : Space (Z.n+Z.k)) (hx : x ∈ Z.field.core.realDomain) :
    (Z.slots j).value x = ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (Y.inputAt Z h x) := by
  rcases Y with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change N = a+1 at dim
  subst N
  obtain rfl : z = Fin.last a := Fin.ext (by simpa using last)
  let E := H.endpoint
  change E.Earlier Z at h
  let sum : PacketFormula (d+1) (a+1) M K := (PacketFormula.base (Fin.last d) : PacketFormula (d+1) (a+1) M K).centerSum (Fin.last a) r l (r-1)
  change Z.instructions[E.instructions.length]? = some (.absorb sum) at sumRead
  have first := Z.each_store _ _ sumRead
  rw [show E.instructions.length = E.path.length from List.length_map _,h.atStep_length] at first
  obtain ⟨adm,ok,pos,can,eq⟩ := first sum rfl
  let H₁ := H.absorb sum adm ok pos can
  let U := H₁.endpoint
  have same : U = Z.atStep (E.instructions.length+1) := by
    rw [show E.instructions.length = E.path.length from List.length_map _]
    exact eq
  have earlier : U.Earlier Z := same.symm ▸ Z.atStep_earlier _
  have before : E.Earlier U := (H.storeSegment sum adm ok pos can).earlier
  have len : U.instructions.length = E.instructions.length+1 := by
    rw [H.absorb_instructions sum adm ok pos can,List.length_append,List.length_singleton]
  let f : PacketFormula (d+2) (a+1) M K := (PacketFormula.deriv (Fin.last a))^[r-1] (.base (Fin.last d).castSucc)
  have nextRead : Z.instructions[U.instructions.length]? = some (.absorb f) := by rw [len]; exact derivativeRead
  have value := earlier.stored f nextRead j index x hx
  have baseEq := Stage.store_value_castSucc Y B sum ok can (Fin.last d)
  change (Z.slots j).value x = _ at value
  rw [value]
  have input := congrFun (Endpoint.inputAt_trans before earlier) x
  rw [H.absorb_inputAt sum adm ok pos can before] at input
  change E.inputAt Z h x = U.inputAt Z earlier x at input
  change f.eval (fun j => (H₁.endpoint.slots j).value) H₁.endpoint.field.scale (U.inputAt Z earlier x) =
    ambientJet (List.replicate (r-1) (Fin.castAdd K (Fin.last a))) (Y (Fin.last d)).value (E.inputAt Z h x)
  rw [input]
  let vals : Fin (d+2) → Space ((a+1)+K) → ℝ := fun j => (H₁.endpoint.slots j).value
  let scales : Space ((a+1)+K) → Space M := H₁.endpoint.field.scale
  change f.eval vals scales (U.inputAt Z earlier x) = _
  have eval := congrFun (PacketFormula.eval_iterate_deriv (.base (Fin.last d).castSucc) (Fin.last a)
    vals scales (r-1)) (U.inputAt Z earlier x)
  change f.eval vals scales (U.inputAt Z earlier x) =
    ambientJet (List.replicate (r-1) (Fin.castAdd K (Fin.last a))) (vals (Fin.last d).castSucc) (U.inputAt Z earlier x) at eval
  exact eval.trans (congrArg (fun g => ambientJet (List.replicate (r-1) (Fin.castAdd K (Fin.last a))) g (U.inputAt Z earlier x)) baseEq)

#print axioms projected_derivative_store

end Hilbert16.CleanRoom.Endpoint
