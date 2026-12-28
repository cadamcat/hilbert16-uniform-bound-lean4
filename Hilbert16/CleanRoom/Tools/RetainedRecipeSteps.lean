import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedRecipeComposition
/-! # Compose the paired operations of a retained recipe

A second retest keeps the same formula, implicit unknown positions
and retained free projection as the composite of the two retests.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {q : Retention D J}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The actual instruction pair after successive retests is an
instruction pair for the composite retention. -/
theorem step.compose {i j l : Instruction} (old : p.step i j) (new : q.step j l) :
    (p.compose q).step i l := by
  rcases old with ⟨f,hi,hj⟩ | ⟨c,L,c',L',hi,hj,affine⟩ | ⟨s,r,hi,hj⟩ |
    ⟨a,b,hn,hm,hi,hj,axis⟩ | ⟨a,b,s,c,c',r,idx,hn,hm,hi,hj,unknown⟩ |
    ⟨U,W,U',W',hi,hj,ordinary,free⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  all_goals rw [hj] at new
  · rcases new with ⟨g,hl,hr⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    have same : p.raise f = g := eq_of_heq (Instruction.absorb.inj hl).2.2.2.2
    exact Or.inl ⟨f,hi,by rw [p.raise_compose q,same]; exact hr⟩
  · rcases new with ⟨_,bad,_⟩ | ⟨u,M,u',M',hl,hr,next⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    obtain ⟨_,_,center,linear⟩ := Instruction.affine.inj hl
    obtain rfl : c' = u := eq_of_heq center
    obtain rfl : L' = M := eq_of_heq linear
    exact Or.inr (Or.inl ⟨c,L,u',M',hi,hr,affine.compose next⟩)
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨u,z,hl,hr⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    exact Or.inr (Or.inr (Or.inl ⟨s,r,hi,hr.trans hl.symm⟩))
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨u,v,hn',hm',hl,hr,next⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    obtain rfl := Instruction.restrict.inj hl
    have fixed : p.ordinary (Fin.cast hn.symm (Fin.last a)) = Fin.cast hn'.symm (Fin.last b) := Fin.ext axis
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a,v,hn,hm',hi,hr,?_⟩)))
    change (q.ordinary (p.ordinary _)).val = _
    rwa [fixed]
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨u,v,t,z,z',r',idx',hn',hm',hl,hr,next⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    obtain ⟨rfl,rfl,_,_,eqR,eqIdx⟩ := Instruction.solve.inj hl
    obtain rfl : r = r' := eq_of_heq eqR
    obtain rfl : p.slot ∘ idx = idx' := eq_of_heq eqIdx
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a,v,s,c,z',r,idx,hn,hm',hi,?_,?_⟩))))
    · have instr : q.slot ∘ (p.slot ∘ idx) = (p.compose q).slot ∘ idx :=
        funext fun a => (p.compose_slot q (idx a)).symm
      rwa [instr] at hr
    · intro a
      change q.ordinary (p.ordinary _) = _
      rw [unknown a]
      exact next a
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨V,Z,V',Z',hl,hr,ord',free'⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    obtain ⟨_,_,eqOrd,eqFree⟩ := Instruction.narrow.inj hl
    obtain rfl : U' = V := eq_of_heq eqOrd
    obtain rfl : W' = Z := eq_of_heq eqFree
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨U,W,V',Z',hi,hr,ordinary.comp ord',free.comp free'⟩)))))
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨_,hr⟩ | ⟨bad,_⟩ <;> try cases bad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi,hr⟩))))))
  · rcases new with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,_,_,bad,_,_⟩ |
      ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ | ⟨_,_,_,_,bad,_,_,_⟩ | ⟨bad,_⟩ | ⟨_,hr⟩ <;> try cases bad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi,hr⟩))))))

#print axioms step.compose

end Hilbert16.CleanRoom.Retention
