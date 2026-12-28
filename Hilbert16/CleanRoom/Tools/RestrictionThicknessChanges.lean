import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionRegularChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
/-! # The whole thickness change after retesting

The width is stored before the fresh ordinary coordinate is introduced.
The retest retains the order of the stores and the same solved equation.
Source: `05-elimination.tex:233–245,256–262,792–816,917–926`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {e M K : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The actual first store of a retested thickness change still
stores a width, with its strict exponent and its raised unit. -/
theorem LiftedInstruction.width_operand {d n m k : ℕ} {w : Width d n m k} {j : Instruction}
    (h : LiftedInstruction source e M K (.absorb w.formula) j) :
    ∃ w' : Width d (e+n) M K, j = .absorb w'.formula := by
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,names⟩ := h
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d = dU+1 at hd
  change n = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  have ord : NV = e+n := by omega
  subst NU MU KU MV KV NV d
  have count : dU = dV := names
  subst dV
  obtain rfl : w.formula = f := eq_of_heq hf
  exact ⟨p.raiseWidth w,new.trans (congrArg Instruction.absorb (p.raise_width_formula w))⟩

/-- The retested stores, passive insertion, interchange and solve
form one thickness change over the enlarged coordinates. -/
theorem Change.replay_thickness {d n m k : ℕ} (b : Space n) (u : Space 1)
    (floor : ThicknessFloor d n m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (Replacement.thickness b u floor) js) :
    ∃ w : ThicknessFloor d (e+n) M K,
      let c := Change.thickness (Fin.append (0 : Space e) b) u w
      c.instructions = js ∧
      ∀ a < e, ∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a) := by
  unfold Replacement.thickness Replacement.withFresh at matched
  obtain ⟨j₁,t₁,a₁,tail₁,rfl⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨j₂,t₂,a₂,tail₂,rfl⟩ := List.forall₂_cons_left_iff.mp tail₁
  obtain ⟨j₃,t₃,a₃,tail₃,rfl⟩ := List.forall₂_cons_left_iff.mp tail₂
  obtain ⟨j₄,t₄,a₄,tail₄,rfl⟩ := List.forall₂_cons_left_iff.mp tail₃
  obtain ⟨j₅,t₅,a₅,tail₅,rfl⟩ := List.forall₂_cons_left_iff.mp tail₄
  obtain rfl := List.forall₂_nil_left_iff.mp tail₅
  obtain ⟨w,read⟩ := a₁.width_operand
  let b' := Fin.append (0 : Space e) b
  let new : ThicknessFloor d (e+n) M K := ⟨w,floor.power,floor.positive⟩
  refine ⟨new,?_,?_⟩
  · rw [read,a₂.passive,a₃.regular_affine,a₄.width_equation,a₅.regular_solve]
    rfl
  · intro a ha sh hsh
    obtain rfl : sh = .thickness b' u new.width.exponent new.power := Option.some.inj hsh.symm
    exact ⟨by change a < e+n; omega,rfl⟩

#print axioms LiftedInstruction.width_operand
#print axioms Change.replay_thickness

end Hilbert16.CleanRoom
