import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSwap
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Transport
import Hilbert16.FlagSequences.ExponentTransport
/-! # The regular equation and interchange under passive insertion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {e M K : ℕ}

private theorem shifted_base {n : ℕ} (σ : Fin n ↪ Fin (e+n))
    (x : Space n) (y : Space (e+n)) (shift : ∀ i, (σ i).val = e+i.val)
    (base : ∀ i, y (σ i) = x i) (extra : ∀ i, i ∉ range σ → y i = 0) :
    y = Fin.append (0 : Space e) x := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    apply extra
    rintro ⟨l,hl⟩
    have eq := congrArg Fin.val hl
    simp only [Fin.val_castAdd,shift] at eq
    omega
  | right i =>
    rw [Fin.append_right]
    have eq : σ i = Fin.natAdd e i := Fin.ext (shift i)
    rw [← eq,base]

private theorem append_one_assoc {n : ℕ} (a : Space e) (b : Space n) (c : Space 1) :
    Fin.append (Fin.append a b) c = Fin.append a (Fin.append b c) := by
  simpa only [Fin.cast_refl,Function.comp_id] using Fin.append_assoc a b c

/-- The matched interchange has the same two final coordinates and
fixes the first passive block. -/
theorem LiftedInstruction.regular_affine {n : ℕ} (b : Space n) (z w : Space 1)
    {j : Instruction} (h : LiftedInstruction source e M K
      (.affine (Fin.append (Fin.append b z) w)
        (Fin.append (Fin.append b w) z) (Replacement.swap n)) j) :
    let b' := Fin.append (0 : Space e) b
    j = .affine (Fin.append (Fin.append b' z) w)
      (Fin.append (Fin.append b' w) z) (Replacement.swap (e+n)) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,_⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨_,bad,_⟩ | ⟨c,L,c',L',old,new,ret⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hn,hb,hc,hL⟩ := Instruction.affine.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change n+2 = NU at hn
  change NU ≤ NV at le
  change NV-NU = e at size
  have hN : NV = (e+n)+2 := by omega
  subst NU
  subst NV
  have eq : Fin.append (Fin.append b z) w = bU := eq_of_heq hb
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (Fin.append (Fin.append (0 : Space e) b) z) w := by
    have read : bV = Fin.append (0 : Space e) bU :=
      shifted_base p.ordinary bU bV shift p.base pass.2
    rw [read,← eq,← append_one_assoc (0 : Space e) (Fin.append b z) w,
      ← append_one_assoc (0 : Space e) b z]
  have ceq : Fin.append (Fin.append b w) z = c := eq_of_heq hc
  have Leq : Replacement.swap n = L := eq_of_heq hL
  let oldBase : Space (n+1+1) := Fin.append (m := n+1) (n := 1) (Fin.append b z) w
  let oldTarget : Space (n+1+1) := Fin.append (m := n+1) (n := 1) (Fin.append b w) z
  let newBase : Space (e+n+1+1) :=
    Fin.append (m := e+n+1) (n := 1)
      (Fin.append (m := e+n) (n := 1) (Fin.append (0 : Space e) b) z) w
  have eq₀ : oldBase = bU := eq
  have eq₁ : oldTarget = c := ceq
  have eq₂ : newBase = bV := base.symm
  have ret' : RetainedAffine p.ordinary oldBase oldTarget
      (Replacement.swap n) newBase c' L' := by
    change RetainedAffine p.ordinary bU c L bV c' L' at ret
    simpa only [eq₀,eq₁,Leq,eq₂] using ret
  obtain ⟨hc',hL'⟩ := RetainedAffine.exchange
    (b' := Fin.append (0 : Space e) b) shift (by omega) ret'
  change j = .affine bV c' L' at new
  rw [base,hc',hL'] at new
  exact new

/-- The raised regular equation still compares the fresh coordinate
with the preceding stored slot. -/
theorem LiftedInstruction.regular_equation {d n m k : ℕ} {j : Instruction}
    (h : LiftedInstruction source e M K (.absorb (Replacement.regularEquation d n m k)) j) :
    j = .absorb (Replacement.regularEquation d (e+n) M K) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d+1 = dU+1 at hd
  change n+2 = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  have ord : NV = (e+n)+2 := by omega
  have count : dU = d := by omega
  subst NU MU KU MV KV NV dU
  have count' : d = dV := names
  subst dV
  have feq := eq_of_heq hf
  subst f
  have slot : p.slot (Fin.last d) = Fin.last d := p.slot_eq_cast rfl _
  have fresh : p.ordinary (Replacement.fresh n) = Replacement.fresh (e+n) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Replacement.fresh,Fin.coe_castSucc,Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,Replacement.regularEquation,PacketFormula.diff,PacketFormula.map,slot,fresh]

private def Instruction.baseReceipt (i : Instruction) (n : ℕ) (b : Space n) : Prop :=
  match i with
  | .solve c r _ => HEq b (Fin.append c r)
  | _ => True

private theorem Move.baseReceipt {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction.baseReceipt n b := by
  cases M <;> trivial

private theorem ActualStep.baseReceipt {U V : Endpoint source} {i : Instruction} (h : ActualStep U V i) :
    i.baseReceipt U.n U.b := by
  cases h
  case move => exact Move.baseReceipt _
  all_goals first | trivial | rfl

/-- The selected equation and the origin of its last-coordinate solve
are retained exactly. -/
theorem LiftedInstruction.last_solve {d n : ℕ} (b : Space n) (z : Space 1)
    {j : Instruction} (h : LiftedInstruction source e M K
      (.solve b z (fun _ => Fin.last (d+1))) j) :
    j = .solve (Fin.append (0 : Space e) b) z
      (fun _ => Fin.last (d+1)) := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,actual,actual',names⟩ := h
  have oldBase := actual.baseReceipt
  have newBase := actual'.baseReceipt
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨l,l',q,c,c',r,idx,hu,hv,old,new,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hl,hq,hd,hc,hr,hi⟩ := Instruction.solve.inj old
  subst l q
  have re := eq_of_heq hr
  subst r
  have ce := eq_of_heq hc
  subst c
  rw [new] at newBase
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change NU = n+1 at hu
  change NV = l'+1 at hv
  change NV-NU = e at size
  change NU ≤ NV at le
  have lEq : l' = e+n := by omega
  change d+1 = dU at hd
  subst l' NU NV dU
  have count' : d+1 = dV := names
  subst dV
  have idxeq := eq_of_heq hi
  subst idx
  change HEq bU (Fin.append b z) at oldBase
  change HEq bV (Fin.append c' z) at newBase
  have shift : ∀ i, (p.ordinary i).val = e+i.val := by
    intro i
    simpa only [size] using pass.1 i
  have base : bV = Fin.append (0 : Space e) bU :=
    shifted_base p.ordinary bU bV shift p.base pass.2
  have oldEq : bU = Fin.append b z := eq_of_heq oldBase
  have newEq : bV = Fin.append c' z := eq_of_heq newBase
  have full : Fin.append c' z = Fin.append (Fin.append (0 : Space e) b) z := by
    rw [← newEq,base,oldEq,← append_one_assoc (0 : Space e) b z]
  have eq : c' = Fin.append (0 : Space e) b := by
    funext i
    have read := congrFun full (Fin.castAdd 1 i)
    simpa only [Fin.append_left] using read
  rw [new]
  change Instruction.solve c' z (p.slot ∘ (fun _ => Fin.last (d+1))) = _
  have slot : p.slot (Fin.last (d+1)) = Fin.last (d+1) := p.slot_eq_cast rfl _
  rw [eq]
  simp only [Function.comp_def, slot]

/-- The selected equation and the origin of its regular solve
are retained exactly. -/
theorem LiftedInstruction.regular_solve {d n : ℕ} (b : Space n) (z w : Space 1)
    {j : Instruction} (h : LiftedInstruction source e M K
      (.solve (Fin.append b w) z (fun _ => Fin.last (d+1))) j) :
    j = .solve (Fin.append (Fin.append (0 : Space e) b) w) z
      (fun _ => Fin.last (d+1)) := by
  have eq := h.last_solve (Fin.append b w) z
  rw [← append_one_assoc] at eq
  exact eq

#print axioms LiftedInstruction.regular_affine
#print axioms LiftedInstruction.regular_equation
#print axioms LiftedInstruction.last_solve
#print axioms LiftedInstruction.regular_solve

end Hilbert16.CleanRoom
