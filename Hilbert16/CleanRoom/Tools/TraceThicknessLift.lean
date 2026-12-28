import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A thickness replayed operation by operation

The five operations of a thickness replayed through a running comparison
form the thickness of the replaying chart at its next new names: the stored
width is the width read through the comparison, whose exponent keeps its
positive order, the equation is the width equation of the same power, and
the passive block of the comparison is prepended to the base point.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,345–352,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A power of a formula read through index maps is the power of the formula read through them. -/
theorem PacketFormula.map_pow' {count n m k count' n' m' k' : ℕ} (τ : Fin count → Fin count')
    (σ : Fin n → Fin n') (τF : Fin k → Fin k') (ρ : Space m → Space m') (f : PacketFormula count n m k) :
    ∀ j : ℕ, (f.pow j).map τ σ τF ρ = (f.map τ σ τF ρ).pow j
  | 0 => rfl
  | j + 1 => by
    change PacketFormula.mul ((f.pow j).map τ σ τF ρ) (f.map τ σ τF ρ) = _
    rw [PacketFormula.map_pow' τ σ τF ρ f j]
    rfl

private theorem append_one_assoc' {e n : ℕ} (a : Space e) (b : Space n) (c : Space 1) :
    Fin.append (Fin.append a b) c = Fin.append a (Fin.append b c) := by
  simpa only [Fin.cast_refl,Function.comp_id] using Fin.append_assoc a b c

private theorem width_of_heq {d n m k d' n' m' k' : ℕ} (w : Width d n m k) (f : PacketFormula d' n' m' k')
    (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k') (h : HEq w.formula f) :
    ∃ w' : Width d' n' m' k', f = w'.formula ∧ HEq w'.exponent w.exponent := by
  subst hd hn hm hk
  exact ⟨w, (eq_of_heq h).symm, HEq.rfl⟩

private theorem width_retype {d n m k n' : ℕ} (w : Width d n m k) (hn : n = n') :
    ∃ w' : Width d n' m k, Instruction.absorb w.formula = Instruction.absorb w'.formula ∧
      w'.exponent = w.exponent := by
  subst hn
  exact ⟨w, rfl, rfl⟩

/-- The extension of an exponent keeps its positive order. -/
theorem exponent_extend_pos {m M : ℕ} (q : Fin m ↪o Fin M) {ν : Space m}
    (pos : 0 < exponentOfCoordinates m ν) : 0 < exponentOfCoordinates M (extendScaleCoefficient q ν) := by
  have order : raiseExponentAdd q (exponentOfCoordinates m ν) =
      exponentOfCoordinates M (extendScaleCoefficient q ν) := by
    change raiseExponent q _ = _
    rw [raiseExponent,exponentCoordinates_ofCoordinates]
  rw [← order,← map_zero (raiseExponentAdd q)]
  exact (raiseExponent_strictMono q) pos

/-- The width read through a comparison: the unit read through its maps, the
exponent extended to the new scales. -/
def Width.raise {d n m k d' n' m' k' : ℕ} (w : Width d n m k) (τ : Fin d → Fin d') (σ : Fin n → Fin n')
    (τF : Fin k → Fin k') (q : Fin m ↪o Fin m') : Width d' n' m' k' where
  exponent := extendScaleCoefficient q w.exponent
  strict := exponent_extend_pos q w.strict
  unit := w.unit.map τ σ τF (extendScaleCoefficient q)

theorem Width.raise_formula {d n m k d' n' m' k' : ℕ} (w : Width d n m k) (τ : Fin d → Fin d')
    (σ : Fin n → Fin n') (τF : Fin k → Fin k') (q : Fin m ↪o Fin m') :
    w.formula.map τ σ τF (extendScaleCoefficient q) = (w.raise τ σ τF q).formula := rfl

namespace Retention

set_option backward.isDefEq.respectTransparency false in
/-- The replayed width equation is the width equation of the replaying chart
at the next new names, of the same power. -/
theorem step_thickness_equation_named {U V : Endpoint source} (p : Retention U V) (pass : p.Passive)
    {e M K d' : ℕ} (size : V.n - U.n = e) (hm : V.m = M) (hk : V.k = K) (hd' : V.d = d')
    {d n m k power : ℕ} (name : p.NameAt d d') {j : Instruction}
    (step : p.step (.absorb (Replacement.widthEquation d n m k power)) j) :
    j = .absorb (Replacement.widthEquation d' (e+n) M K power) := by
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
  change dV = d' at hd'
  have ord : NV = (e+n)+2 := by omega
  have count : dU = d := by omega
  subst NU MU KU MV KV NV dU dV
  have feq := eq_of_heq hf
  subst f
  have slot : p.slot (Fin.last d) = Fin.last d' := Fin.ext (by rw [Fin.val_last]; exact name _ (Fin.val_last d))
  have fresh : p.ordinary (Replacement.fresh n) = Replacement.fresh (e+n) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Replacement.fresh,Fin.val_castSucc,Fin.val_last]
    omega
  have last : p.ordinary (Fin.last (n+1)) = Fin.last (e+n+1) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,Replacement.widthEquation,PacketFormula.diff,PacketFormula.map,PacketFormula.map_pow',
    slot,fresh,last]

end Retention

/-- The five replayed operations of a thickness form the thickness of the
replaying chart at its next new names, with the width read through the
comparison and the same power. -/
theorem Change.replay_traced_thickness {d n m' k' : ℕ} (b : Space n) (u : Space 1)
    (R : ThicknessFloor d n m' k') {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {js : List Instruction} (tr : p.Trace r (Replacement.thickness b u R) js) :
    ∃ (b' : Space (D.n - E.n + n)) (R' : ThicknessFloor (D.d+1) (D.n - E.n + n) D.m D.k),
      (Change.thickness b' u R' : Change D.m D.k).instructions = js ∧ R'.power = R.power ∧
      b' = Fin.append (0 : Space (D.n - E.n)) b ∧ m' = E.m ∧ k' = E.k ∧
      ∃ γ₀ : Space E.m, HEq γ₀ R.width.exponent ∧ R'.width.exponent = extendScaleCoefficient p.node γ₀ := by
  unfold Replacement.thickness Replacement.withFresh at tr
  obtain ⟨E₁,D₁,p₁,j₁,js₁,rfl,act₁,pass₀,rec₁,tr₁⟩ := tr.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₂,D₂,p₂,j₂,js₂,rfl,act₂,pass₁,rec₂,tr₂⟩ := tr₁.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₃,D₃,p₃,j₃,js₃,rfl,act₃,pass₂,rec₃,tr₃⟩ := tr₂.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₄,D₄,p₄,j₄,js₄,rfl,act₄,pass₃,rec₄,tr₄⟩ := tr₃.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨j₅,rfl,act₅,pass₄,rec₅⟩ := tr₄.single_inv (fun _ h => by cases h)
  -- the operand is the width read through the comparison
  obtain ⟨f₀,old₁,new₁⟩ : ∃ f₀ : PacketFormula (E.d+1) E.n E.m E.k,
      Instruction.absorb R.width.formula = .absorb f₀ ∧ j₁ = .absorb (p.raise f₀) := by
    rcases rec₁.1 with h | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · exact h
    all_goals cases bad
  obtain ⟨hd,hn,hm,hk,hf⟩ := Instruction.absorb.inj old₁
  obtain ⟨w₀,hw₀,hexp⟩ := width_of_heq R.width f₀ hd hn hm hk hf
  subst hw₀
  have leN : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  let e := D.n - E.n
  obtain ⟨W, read, Wexp⟩ := width_retype (w₀.raise p.slot p.ordinary p.free p.node) (show D.n = (e+n)+1 by omega)
  -- counts along the five operations
  have dE₁ : E₁.d = E.d+1 := act₁.names_absorb rfl
  have dD₁ : D₁.d = D.d+1 := rec₁.2.1.names_absorb new₁
  have passive₂ : j₂ = .passive u := by
    rcases rec₂.1 with ⟨_,bad,_⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨q,r',old,new⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    exact new.trans old.symm
  have dE₂ : E₂.d = E₁.d := act₂.names_other (fun _ _ _ _ _ h => by cases h)
  have dD₂ : D₂.d = D₁.d := rec₂.2.1.names_other (fun _ _ _ _ _ h => by rw [passive₂] at h; cases h)
  have size₁ : D₁.n - E₁.n = e := rec₁.2.2.1.2.2.2.symm
  have size₂ : D₂.n - E₂.n = e := rec₂.2.2.1.2.2.2.symm.trans size₁
  have size₃ : D₃.n - E₃.n = e := rec₃.2.2.1.2.2.2.symm.trans size₂
  have size₄ : D₄.n - E₄.n = e := rec₄.2.2.1.2.2.2.symm.trans size₃
  have affine₃ := p₂.step_regular_affine_named rec₂.2.2.2.1 size₂ b 0 u rec₃.1
  have dE₃ : E₃.d = E₂.d := act₃.names_other (fun _ _ _ _ _ h => by cases h)
  have dD₃ : D₃.d = D₂.d := rec₃.2.1.names_other (fun _ _ _ _ _ h => by rw [affine₃] at h; cases h)
  have mD₃ : D₃.m = D.m :=
    rec₃.2.1.counts.1.trans (rec₂.2.1.counts.1.trans rec₁.2.1.counts.1)
  have kD₃ : D₃.k = D.k :=
    rec₃.2.1.counts.2.trans (rec₂.2.1.counts.2.trans rec₁.2.1.counts.2)
  -- the operand name
  have name₁ : p₁.NameAt (E.d+1) (D.d+1) := rec₁.nameAt_new
  have name₂ : p₂.NameAt (E.d+1) (D.d+1) := rec₂.nameAt (by omega) name₁
  have name₃ : p₃.NameAt (E.d+1) (D.d+1) := rec₃.nameAt (by omega) name₂
  have dEq : d = E.d+1 := hd
  subst dEq
  have equation₄ := p₃.step_thickness_equation_named rec₃.2.2.2.1 size₃ mD₃ kD₃ (by omega) name₃ rec₄.1
  have dE₄ : E₄.d = E₃.d+1 := act₄.names_absorb rfl
  have dD₄ : D₄.d = D₃.d+1 := rec₄.2.1.names_absorb equation₄
  have name₄ : p₄.NameAt (E₃.d+1) (D₃.d+1) := rec₄.nameAt_new
  have name₄' : p₄.NameAt (E.d+1+1) (D.d+1+1) := by
    intro x hx
    rw [name₄ x (by omega)]
    omega
  have solve₅ := p₄.step_last_solve_named rec₄.2.2.2.1 size₄ (by omega) name₄' (Fin.append b u) 0 rec₅.1 act₅
    rec₅.2.1
  rw [← append_one_assoc'] at solve₅
  let b' := Fin.append (0 : Space e) b
  refine ⟨b', ⟨W, R.power, R.positive⟩, ?_, rfl, rfl, hm, hk, w₀.exponent, hexp, Wexp⟩
  have raised : p.raise w₀.formula = (w₀.raise p.slot p.ordinary p.free p.node).formula := rfl
  rw [raised, read] at new₁
  rw [new₁,passive₂,affine₃,equation₄,solve₅]
  rfl

#print axioms PacketFormula.map_pow'
#print axioms exponent_extend_pos
#print axioms Retention.step_thickness_equation_named
#print axioms Change.replay_traced_thickness

end Hilbert16.CleanRoom
