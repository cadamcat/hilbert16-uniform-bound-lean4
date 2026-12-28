import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.TraceChangeLift
import Hilbert16.CleanRoom.Tools.TraceThicknessLift
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A promotion replayed operation by operation

The three operations of a promotion replayed through a running comparison form
the promotion of the replaying chart at its next new names: the stored width is
the width read through the comparison, whose affine logarithm is the old one
extended by zero to the added ordinary inputs and whose exponent is the old one
on the larger flag; the signed equation reads the same last coordinate; and the
passive block of the comparison is prepended to the base point. The replayed
promotion retains the old one, its residual shifted past the added block or
carried by the free embedding.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,138–155,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The signed transverse equation of a promotion. -/
def promotionEquation (d n m k : ℕ) (ε : Bool) : PacketFormula (d+1) (n+1) m k :=
  .diff (.ordinary (Fin.last n)) (.mul (.const (lateralSign ε)) (.base (Fin.last d)))

/-- A residual shifted past an added block of ordinary inputs, or carried by a
free embedding. -/
def Residual.shift (e : ℕ) {n k K : ℕ} (f : Fin k → Fin K) : Residual n k → Residual (e+n) K
  | .bounded i => .bounded ⟨e + i.val, by omega⟩
  | .free i => .free (f i)

private theorem promotion_of_heq {d n N m k : ℕ} (hn : n+1 = N) (Q : Promotion n m k)
    (v : Option (PacketFormula d (n+1) m k)) (f₀ : PacketFormula d N m k)
    (h : HEq ((Q.width : Width d (n+1) m k).corrected v).formula f₀) :
    ∃ (a : Space N) (u : Option (PacketFormula d N m k)),
      f₀ = ((⟨Q.exponent, Q.strict, .logUnit Q.constant a⟩ : Width d N m k).corrected u).formula ∧
      (∀ i, a (Fin.cast hn i) = Q.remainder i) ∧ u.isSome = v.isSome := by
  subst hn
  exact ⟨Q.remainder, v, (eq_of_heq h).symm, fun i => rfl, rfl⟩

private theorem raise_promotion_width {d d' N N' m M k K : ℕ} (τ : Fin d → Fin d') (σ : Fin N ↪ Fin N')
    (mono : StrictMono σ) (τF : Fin k → Fin K) (node : Fin m ↪o Fin M) (ν : Space m)
    (strict : 0 < exponentOfCoordinates m ν) (c : ℝ) (a : Space N) (u : Option (PacketFormula d N m k)) :
    ((⟨ν, strict, .logUnit c a⟩ : Width d N m k).corrected u).formula.map τ σ τF (extendScaleCoefficient node) =
      ((⟨extendScaleCoefficient node ν, exponent_extend_pos node strict,
          .logUnit c (PacketFormula.pad σ a)⟩ : Width d' N' M K).corrected
        (u.map fun f => f.map τ σ τF (extendScaleCoefficient node))).formula := by
  cases u with
  | none =>
    change PacketFormula.mul ((PacketFormula.logUnit c a : PacketFormula d N m k).map τ σ τF
      (extendScaleCoefficient node)) (.monomial (extendScaleCoefficient node ν)) = _
    rw [PacketFormula.logUnit_map τ σ mono τF (extendScaleCoefficient node) c a]
    rfl
  | some f =>
    change PacketFormula.mul (PacketFormula.mul ((PacketFormula.logUnit c a : PacketFormula d N m k).map τ σ τF
      (extendScaleCoefficient node)) (f.map τ σ τF (extendScaleCoefficient node)))
        (.monomial (extendScaleCoefficient node ν)) = _
    rw [PacketFormula.logUnit_map τ σ mono τF (extendScaleCoefficient node) c a]
    rfl

private theorem retype_promotion {d' N e n M K : ℕ} (hN : N = (e+n)+1) (ν : Space M)
    (strict : 0 < exponentOfCoordinates M ν) (sign : Bool) (c : ℝ) (a : Space N) (residual : Residual (e+n) K)
    (u : Option (PacketFormula d' N M K)) :
    ∃ (q : Promotion (e+n) M K) (v' : Option (PacketFormula d' ((e+n)+1) M K)),
      Instruction.absorb ((⟨ν, strict, .logUnit c a⟩ : Width d' N M K).corrected u).formula =
        Instruction.absorb ((q.width : Width d' ((e+n)+1) M K).corrected v').formula ∧
      q.exponent = ν ∧ q.sign = sign ∧ q.constant = c ∧ (∀ j, q.remainder j = a (Fin.cast hN.symm j)) ∧
      q.residual = residual ∧ v'.isSome = u.isSome := by
  subst hN
  exact ⟨⟨ν, strict, sign, a, c, residual⟩, u, rfl, rfl, rfl, rfl, fun j => rfl, rfl, rfl⟩

namespace Retention

set_option backward.isDefEq.respectTransparency false in
/-- The replayed signed equation of a promotion reads the last coordinate of the
replaying chart and its next new name. -/
theorem step_promotion_equation_named {U V : Endpoint source} (p : Retention U V) (pass : p.Passive)
    {e M K d' : ℕ} (size : V.n - U.n = e) (hm : V.m = M) (hk : V.k = K) (hd' : V.d = d')
    {d n m k : ℕ} (ε : Bool) (name : p.NameAt d d') {j : Instruction}
    (step : p.step (.absorb (promotionEquation d n m k ε)) j) :
    j = .absorb (promotionEquation d' (e+n) M K ε) := by
  have le : U.n ≤ V.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  rcases step with ⟨f,old,new⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
  obtain ⟨hd,hn,hM,hK,hf⟩ := Instruction.absorb.inj old
  rcases U with ⟨TU,MU,KU,NU,dU,GU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,GV,bV,YV,BV,HV⟩
  change d+1 = dU+1 at hd
  change n+1 = NU at hn
  change m = MU at hM
  change k = KU at hK
  change MV = M at hm
  change KV = K at hk
  change NU ≤ NV at le
  change NV-NU = e at size
  change dV = d' at hd'
  have ord : NV = (e+n)+1 := by omega
  have count : dU = d := by omega
  subst NU MU KU MV KV NV dU dV
  have feq := eq_of_heq hf
  subst f
  have slot : p.slot (Fin.last d) = Fin.last d' := Fin.ext (by rw [Fin.val_last]; exact name _ (Fin.val_last d))
  have last : p.ordinary (Fin.last n) = Fin.last (e+n) := by
    apply Fin.ext
    rw [pass.1]
    simp only [Fin.val_last]
    omega
  rw [new]
  simp [Retention.raise,promotionEquation,PacketFormula.diff,PacketFormula.map,slot,last]

end Retention

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three replayed operations of a promotion form the promotion of the
replaying chart at its next new names, with the width read through the
comparison, the same signed equation and the passive block prepended to the base
point. It retains the old promotion along the free embedding of the comparison,
and its exponent is the old one on the larger flag. -/
theorem Change.replay_traced_promotion {d n m' k' : ℕ} (b : Space n) (Q : Promotion n m' k')
    (v : Option (PacketFormula d (n+1) m' k')) {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {js : List Instruction} (tr : p.Trace r (Replacement.promotion d b Q v) js) :
    ∃ (q : Promotion (D.n - E.n + n) D.m D.k) (v' : Option (PacketFormula (D.d+1) (D.n - E.n + n + 1) D.m D.k)),
      (Change.promotion (D.d+1) (Fin.append (0 : Space (D.n - E.n)) b) q v' : Change D.m D.k).instructions = js ∧
      v'.isSome = v.isSome ∧ m' = E.m ∧ k' = E.k ∧
      ∃ Q₀ : Promotion n E.m E.k, HEq Q₀ Q ∧ Q₀.retains q p.free ∧
        q.exponent = extendScaleCoefficient p.node Q₀.exponent := by
  unfold Replacement.promotion at tr
  obtain ⟨E₁,D₁,p₁,j₁,js₁,rfl,act₁,pass₀,rec₁,tr₁⟩ := tr.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨E₂,D₂,p₂,j₂,js₂,rfl,act₂,pass₁,rec₂,tr₂⟩ := tr₁.cons_inv_TraceChangeLift (fun _ h => by cases h)
  obtain ⟨j₃,rfl,act₃,pass₂,rec₃⟩ := tr₂.single_inv (fun _ h => by cases h)
  -- the operand is the width read through the comparison
  obtain ⟨f₀,old₁,new₁⟩ : ∃ f₀ : PacketFormula (E.d+1) E.n E.m E.k,
      Instruction.absorb ((Q.width : Width d (n+1) m' k').corrected v).formula = .absorb f₀ ∧
        j₁ = .absorb (p.raise f₀) := by
    rcases rec₁.1 with h | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
    · exact h
    all_goals cases bad
  obtain ⟨hd,hn,hm,hk,hf⟩ := Instruction.absorb.inj old₁
  subst hd hm hk
  have leN : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  obtain ⟨a,u,hf₀,ha,hu⟩ := promotion_of_heq hn Q v f₀ hf
  subst hf₀
  have mono : StrictMono p.ordinary := by
    intro i j h
    change (p.ordinary i).val < (p.ordinary j).val
    rw [pass₀.1, pass₀.1]
    exact Nat.add_lt_add_left h _
  have raised := raise_promotion_width (d' := D.d+1) (N' := D.n) (M := D.m) (K := D.k) p.slot p.ordinary mono
    p.free p.node Q.exponent Q.strict Q.constant a u
  let e := D.n - E.n
  obtain ⟨q,v',read,qexp,qsign,qconst,qrem,qres,qv⟩ :=
    retype_promotion (show D.n = (e+n)+1 by omega) (extendScaleCoefficient p.node Q.exponent)
      (exponent_extend_pos p.node Q.strict) Q.sign Q.constant (PacketFormula.pad p.ordinary a)
      (Residual.shift e p.free Q.residual) (u.map fun f => f.map p.slot p.ordinary p.free (extendScaleCoefficient p.node))
  have first : j₁ = .absorb ((q.width : Width (D.d+1) ((e+n)+1) D.m D.k).corrected v').formula := by
    rw [new₁]
    change Instruction.absorb (PacketFormula.map p.slot p.ordinary p.free (extendScaleCoefficient p.node)
      ((⟨Q.exponent, Q.strict, .logUnit Q.constant a⟩ : Width (E.d+1) E.n E.m E.k).corrected u).formula) = _
    rw [raised]
    exact read
  -- the signed equation
  have dD₁ : D₁.d = D.d+1 := rec₁.2.1.names_absorb new₁
  have mD₁ : D₁.m = D.m := rec₁.2.1.counts.1
  have kD₁ : D₁.k = D.k := rec₁.2.1.counts.2
  have size₁ : D₁.n - E₁.n = e := rec₁.2.2.1.2.2.2.symm
  have name₁ : p₁.NameAt (E.d+1) (D.d+1) := rec₁.nameAt_new
  have equation₂ := p₁.step_promotion_equation_named rec₁.2.2.2.1 size₁ mD₁ kD₁ dD₁ Q.sign name₁ rec₂.1
  -- the solve of the last name
  have dE₁ : E₁.d = E.d+1 := act₁.names_absorb rfl
  have dD₂ : D₂.d = D₁.d+1 := rec₂.2.1.names_absorb equation₂
  have name₂ : p₂.NameAt (E₁.d+1) (D₁.d+1) := rec₂.nameAt_new
  have name₂' : p₂.NameAt (E.d+1+1) (D.d+1+1) := by
    intro x hx
    rw [name₂ x (by omega)]
    omega
  have size₂ : D₂.n - E₂.n = e := rec₂.2.2.1.2.2.2.symm.trans size₁
  have solve₃ := p₂.step_last_solve_named rec₂.2.2.2.1 size₂ (by omega) name₂' b 0 rec₃.1 act₃ rec₃.2.1
  refine ⟨q,v',?_,?_,rfl,rfl,Q,HEq.rfl,?_,qexp⟩
  · rw [first,equation₂,solve₃]
    change Replacement.promotion (D.d+1) (Fin.append (0 : Space (D.n - E.n)) b) q v' = _
    simp only [Replacement.promotion,promotionEquation,qsign]
    rfl
  · rw [qv, Option.isSome_map, hu]
  · have hσ (i : Fin (n+1)) : e + i.val < D.n - E.n + n + 1 := by omega
    let σ : Fin (n+1) ↪ Fin (D.n - E.n + n + 1) :=
      ⟨fun i => ⟨e + i.val, hσ i⟩, fun i j h => Fin.ext (by
        have := congrArg Fin.val h
        simp only at this
        omega)⟩
    have castσ (i : Fin (n+1)) :
        Fin.cast (show D.n = (e+n)+1 by omega).symm (σ i) = p.ordinary (Fin.cast hn i) := by
      apply Fin.ext
      rw [pass₀.1]
      simp [σ, e]
    refine ⟨qsign.symm, qconst.symm, σ, fun i => ?_, fun i => ?_, fun j hj => ?_, ?_⟩
    · change e + i.val = (D.n - E.n + n - n) + i.val
      omega
    · rw [qrem, castσ, PacketFormula.pad_apply, ha]
    · rw [qrem]
      apply PacketFormula.pad_zero
      rintro ⟨x, hx⟩
      apply hj
      refine ⟨Fin.cast hn.symm x, Fin.ext ?_⟩
      have hv := congrArg Fin.val hx
      rw [pass₀.1] at hv
      simp only [Fin.val_cast] at hv
      simp only [σ]
      change e + x.val = j.val
      omega
    · rw [qres]
      cases hQ : Q.residual with
      | bounded i =>
        simp only [Residual.shift]
        exact Fin.ext (by simp [σ])
      | free i =>
        simp only [Residual.shift]

#print axioms Change.replay_traced_promotion

end Hilbert16.CleanRoom
