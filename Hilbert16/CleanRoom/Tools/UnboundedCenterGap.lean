import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoredOpening
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.Tools.UnboundedEquationRead
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.LocalElimination.TestLaws
/-! # The next-to-top derivative vanishes on the actual center section -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The selected regular equation and the last restriction impose
the exact zero of the stored derivative at every final input. -/
theorem center_gap {Y W J Z : Endpoint source} {p l a : ℕ} {z : Fin Y.n}
    (b : Space a) (u : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n)
    (start : Y.Earlier W) (step : W.Earlier J) (pick : J.Earlier Z)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (sectionSteps : J.instructions = W.instructions ++ [.restrict a])
    (x : Space (Z.n+Z.k)) (hx : x ∈ Z.field.core.realDomain) :
    ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
      (Y.inputAt Z ((start.trans step).trans pick) x) = 0 := by
  rcases Y with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change N = a+1 at dimY
  subst N
  obtain rfl : z = Fin.last a := Fin.ext (by change z.val+1 = a+1 at last; simp; omega)
  let Y₀ := H.endpoint
  let f : PacketFormula (d+1) (a+1) M K :=
    (PacketFormula.base (Fin.last d)).centerSum (Fin.last a) p l (p-1)
  let g : PacketFormula (d+2) (a+1) M K :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last d).castSucc)
  let e : PacketFormula (d+3) (a+2) M K := Replacement.regularEquation (d+2) a M K
  let prior := (start.trans step).trans pick
  let off := Y₀.instructions.length
  have full : W.instructions = Y₀.instructions ++
      [.absorb f,.absorb g,.passive (0 : Space 1),
        .affine (Fin.append (Fin.append b u) (0 : Space 1))
          (Fin.append (Fin.append b (0 : Space 1)) u) (Replacement.swap a),
        .absorb e,.solve (Fin.append b (0 : Space 1)) u (fun _ => Fin.last (d+3))] := by
    simpa [f,g,e,Replacement.regular,Replacement.withFresh,Y₀,StageHistory.endpoint,List.append_assoc] using steps
  have wlen : W.path.length = off+6 := by
    have eq := congrArg List.length full
    simpa [Endpoint.instructions,off] using eq
  have zlen : off+6 ≤ Z.path.length := by
    have le := ((step.trans pick).instructions_eq)
    have len := congrArg List.length le
    simp [Endpoint.instructions,List.length_take,wlen] at len
    omega
  have Wpos : Z.atStep (off+6) = W := by rw [← wlen,(step.trans pick).atStep_length]
  have Ypos : Z.atStep off = Y₀ := by simpa [off,Y₀,Endpoint.instructions,StageHistory.endpoint] using prior.atStep_length
  have readW {i : ℕ} {ins : Instruction} (read : W.instructions[i]? = some ins) :
      Z.instructions[i]? = some ins := by
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    have pref :=  (step.trans pick).instructions_eq
    rw [← pref,List.getElem?_take_of_lt (by simpa [Endpoint.instructions] using lt)] at read
    exact read
  have store₀ : Z.instructions[off]? = some (.absorb f) := readW (by rw [full,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl)
  have store₁ : Z.instructions[off+1]? = some (.absorb g) := readW (by
    rw [full,List.getElem?_append_right (by dsimp [off]; omega : Y₀.instructions.length ≤ off+1)]
    simp [off])
  have store₂ : Z.instructions[off+4]? = some (.absorb e) := readW (by
    rw [full,List.getElem?_append_right (by dsimp [off]; omega : Y₀.instructions.length ≤ off+4)]
    simp [off])
  have solve : Z.instructions[off+5]? = some (.solve (Fin.append b (0 : Space 1)) u (fun _ => Fin.last (d+3))) :=
    readW (by
      rw [full,List.getElem?_append_right (by dsimp [off]; omega : Y₀.instructions.length ≤ off+5)]
      simp [off])
  have s₀ := Z.each_store _ _ store₀
  rw [Ypos] at s₀
  obtain ⟨adm,ok,pos,can,next⟩ := s₀ f rfl
  let H₁ := H.absorb f adm ok pos can
  let V := H₁.endpoint
  have Vpos : V = Z.atStep (off+1) := next
  have hV : V.Earlier Z := Vpos.symm ▸ Z.atStep_earlier (off+1)
  have Vlen : V.path.length = off+1 := by rw [Vpos,Z.atStep_path_length (by omega)]
  let Q := Z.atStep (off+4)
  let R := Z.atStep (off+5)
  have hQ : Q.Earlier Z := Z.atStep_earlier _
  have hR : R.Earlier Z := Z.atStep_earlier _
  have qlen : Q.path.length = off+4 := Z.atStep_path_length (by omega)
  have rlen : R.path.length = off+5 := Z.atStep_path_length (by omega)
  have wr := Z.each_write _ _ store₂ (d+3) rfl
  have rd : R.d = d+3 := wr.2.1.trans wr.1.symm
  have zd : d+3 ≤ Z.d := by rw [← rd]; exact hR.d_le
  let j : Fin (Z.d+1) := ⟨d+3,by omega⟩
  have eqzero := hR.last_equation_zero (q := 1) (d := d+3) (by omega)
    (by simpa only [Endpoint.instructions,List.length_map,rlen] using solve) j rfl x hx
  have eqread := hQ.regular_equation_read (d := d+2) (a := a) (M := M) (K := K)
    (by simpa only [e,Endpoint.instructions,List.length_map,qlen] using store₂) j rfl x hx
  have QW : Q.Earlier W := by
    rw [← Wpos]
    exact Z.atStep_mono (by omega) zlen
  have tail : W.instructions.drop Q.instructions.length =
      [.absorb e,.solve (Fin.append b (0 : Space 1)) u (fun _ => Fin.last (d+3))] := by
    rw [full,show Q.instructions.length = off+4 by simpa [Endpoint.instructions] using qlen]
    rw [List.drop_append]
    have empty : Y₀.instructions.drop (off+4) = [] :=
      List.drop_eq_nil_of_le (by dsimp [off]; omega)
    rw [empty,List.nil_append]
    simp [off]
  have kept := W.retained_suffixes Q QW
  rw [tail] at kept
  obtain ⟨qq,fit,read⟩ := kept
  have qdim : Q.n = a+2 := by
    simp only [Follows,Instruction.fits] at fit
    obtain ⟨_,rfl,_,⟨sz,_⟩,rfl⟩ := fit
    exact sz
  have row := read (.ordinary a) (.ordinary a)
    ⟨_,rfl,_,⟨by change a < a+1; omega,rfl⟩,rfl⟩
    (by change a < Q.n; omega)
  have coordZero : (InputPlace.ordinary a).read (Q.inputAt Z hQ x) = 0 := by
    change (InputPlace.ordinary a).read (Q.inputAt Z ((qq.trans step).trans pick) x) = 0
    rw [Endpoint.inputAt_trans (qq.trans step) pick,Endpoint.inputAt_trans qq step,
      Function.comp_apply,Function.comp_apply,row.2]
    obtain ⟨wn,_,_,_,zero⟩ := W.restrict_inputAt step sectionSteps
    have lt : a < W.n := by omega
    simp only [InputPlace.read,dite_eq_left lt]
    exact zero _ _ (by simp)
  have operandZero : (Z.slots ⟨d+2,by omega⟩).value x = 0 := by
    rw [eqzero,coordZero] at eqread
    linarith
  have storeD : Z.instructions[V.instructions.length]? = some (.absorb g) := by
    simpa only [Endpoint.instructions,List.length_map,Vlen] using store₁
  have derivative := hV.stored g storeD ⟨d+2,by omega⟩ rfl x hx
  rw [operandZero] at derivative
  let hYV := (H.storeSegment f adm ok pos can).earlier
  have map : Y₀.inputAt Z prior x = V.inputAt Z hV x := by
    change Y₀.inputAt Z (hYV.trans hV) x = V.inputAt Z hV x
    rw [Endpoint.inputAt_trans hYV hV,Function.comp_apply,H.absorb_inputAt f adm ok pos can hYV]
    rfl
  have val : (V.slots (Fin.last d).castSucc).value = (Y₀.slots (Fin.last d)).value := by
    change (Stage.store Y B f ok can (Fin.last d).castSucc).value = (Y (Fin.last d)).value
    simp only [Stage.store,Stage.cut,Stage.stored,Fin.snoc_castSucc]
    rfl
  have readJet : V.history.value g (V.inputAt Z hV x) =
      ambientJet (List.replicate (p-1) (Fin.castAdd K (Fin.last a)))
        (Y₀.slots (Fin.last d)).value (V.inputAt Z hV x) := by
    unfold g
    simp only [StageHistory.value,PacketFormula.value,PacketFormula.eval_iterate_deriv,PacketFormula.eval,val]
    rfl
  change ambientJet (List.replicate (p-1) (Fin.castAdd K (Fin.last a)))
    (Y₀.slots (Fin.last d)).value (Y₀.inputAt Z prior x) = 0
  rw [map,← readJet,← derivative]

#print axioms center_gap

end Hilbert16.CleanRoom.InductionCases
