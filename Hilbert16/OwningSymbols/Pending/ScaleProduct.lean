import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.TailScaleIndependence
/-!
# The dependent-power form of a current scale

Source: 04-calculus.tex:315–336.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On a current room the dependent scale is the background exponential times the
later-rate monomial `exp(∑_{q>l} a_lq exp(L_q))`.
Source: 04-calculus.tex:315–336. -/
private theorem scaleValue_background_monomial
    (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m)
    (hdep : l ∉ Set.range F.freeNode) (R : CurrentRoom C sign p)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain) :
    R.scaleValue l x =
      Complex.exp ((C.background sign p l).value (R.background l) x) *
        R.monomialValue (laterShiftExponent F l 1) x := by
  classical
  set γ : Space m := laterShiftExponent F l 1
  set L : Fin m → ℂ := fun i =>
    (C.logarithm sign p i).value (R.logarithm i) x
  set B : ℂ := (C.background sign p l).value (R.background l) x
  have hflag : L l = (∑ q, (F.coefficient l q : ℂ) * Complex.exp (L q)) + B :=
    (R.flag_equations x hx).2 l hdep
  have hγ (i : Fin m) :
      (γ i : ℂ) = if l < i then -((F.coefficient l i : ℂ)) else 0 := by
    dsimp only [γ]
    by_cases hi : l < i
    · rw [laterShiftExponent_later F l i 1 hi, ite_eq_left hi, Nat.cast_one, one_mul,
        Complex.ofReal_neg]
    · rw [laterShiftExponent_early F l i 1 ((not_lt).mp hi), ite_eq_right hi]
      simp
  have hsum :
      (∑ i, (γ i : ℂ) * Complex.exp (L i)) =
        -∑ i ∈ Finset.univ.filter (fun i => l < i),
          (F.coefficient l i : ℂ) * Complex.exp (L i) := by
    have hcongr :
        (∑ i, (γ i : ℂ) * Complex.exp (L i)) =
          ∑ i, if l < i then -((F.coefficient l i : ℂ) * Complex.exp (L i)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hγ i]
      by_cases hi : l < i
      · simp [hi, neg_mul]
      · simp [hi]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_neg_distrib]
  change Complex.exp (L l) = Complex.exp B * R.monomialValue γ x
  rw [hflag, triangular_sum l (fun q => Complex.exp (L q)), Complex.exp_add, mul_comm]
  congr 1
  rw [CurrentRoom.monomialValue]
  apply congrArg Complex.exp
  dsimp only [L] at hsum ⊢
  have hneg := congrArg Neg.neg hsum
  simp only [neg_neg] at hneg
  exact hneg.symm

private theorem scaleProduct_germ
    (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m)
    (hdep : l ∉ Set.range F.freeNode) :
    LiftedGermEquiv
      (liftedMul (liftedExp (C.background sign p l))
        (bandMonomial C sign p (laterShiftExponent F l 1)))
      (bandScale C sign p l) := by
  classical
  refine ⟨?_, ?_⟩
  · intro room x hx
    let srep : AddRep (liftedExp (C.background sign p l))
        (bandMonomial C sign p (laterShiftExponent F l 1)) := {
      lift := room.lift
      repF := room.background l
      repG := room
      coherentF := room.background_lift l
      coherentG := rfl }
    refine ⟨⟨srep, ?_, rfl⟩, ?_⟩
    · change x ∈ (C.background sign p l).domain (room.background l) ∩ room.domain
      exact ⟨((room.mem_domain x).mp hx).2 l, hx⟩
    · refine eventuallyEq_of_mem (room.domain_open.mem_nhds hx) ?_
      intro y hy
      change Complex.exp ((C.background sign p l).value (room.background l) y) *
          room.monomialValue (laterShiftExponent F l 1) y = room.scaleValue l y
      exact (scaleValue_background_monomial C sign p l hdep room y hy).symm
  · intro s x hx
    let room : CurrentRoom C sign p := s.repG
    have hroom : room.lift = s.lift := s.coherentG
    have hxF : x ∈ (C.background sign p l).domain s.repF := hx.1
    have hxG : x ∈ room.domain := hx.2
    have hxB : x ∈ (C.background sign p l).domain (room.background l) :=
      ((room.mem_domain x).mp hxG).2 l
    refine ⟨⟨room, hxG, hroom⟩, ?_⟩
    let W : Set (ComplexSpace (n + k)) :=
      room.domain ∩ (C.background sign p l).domain s.repF ∩
        (C.background sign p l).domain (room.background l)
    have hW : IsOpen W :=
      ((room.domain_open).inter ((C.background sign p l).domain_open _)).inter
        ((C.background sign p l).domain_open _)
    have hxW : x ∈ W := ⟨⟨hxG, hxF⟩, hxB⟩
    have htag : (C.background sign p l).tag s.repF =
        (C.background sign p l).tag (room.background l) := by
      have hF : (C.background sign p l).tag s.repF = s.lift := s.coherentF
      rw [hF, room.background_lift l, hroom]
    refine eventuallyEq_of_mem (hW.mem_nhds hxW) ?_
    intro y hy
    have hyG : y ∈ room.domain := hy.1.1
    have hyF : y ∈ (C.background sign p l).domain s.repF := hy.1.2
    have hyB : y ∈ (C.background sign p l).domain (room.background l) := hy.2
    have hbg :=
      (C.background sign p l).overlap s.repF (room.background l) htag ⟨hyF, hyB⟩
    change Complex.exp ((C.background sign p l).value s.repF y) *
        room.monomialValue (laterShiftExponent F l 1) y = room.scaleValue l y
    rw [hbg, scaleValue_background_monomial C sign p l hdep room y hyG]

/-- A current scale is the exponential of its logarithm atom.
Source: 04-calculus.tex:315–336. -/
private theorem bandScale_local_formula
    (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m) :
    ∃ f : PacketFormula C, LocalPacketFormula C (bandScale C sign p l) f := by
  refine ⟨.exp (.atom (.logarithm sign p l)), ?_⟩
  refine ⟨?_⟩
  intro room x hx
  let v : PacketAtom C → ComplexSpace (n + k) → ℂ
    | .logarithm s j i =>
        if s = sign ∧ j = p ∧ i = l then
          (C.logarithm sign p l).value (room.logarithm l)
        else 0
    | _ => 0
  refine ⟨room.domain, v, room.domain_open, hx, subset_rfl, ?_, ?_, ?_⟩
  · intro a ha
    have ha' : a = .logarithm sign p l := by
      simpa [PacketFormula.atoms, List.mem_singleton] using ha
    subst ha'
    refine ⟨room.logarithm l, room.logarithm_lift l, ?_, ?_⟩
    · intro y hy
      exact ((room.mem_domain y).mp hy).1 l
    · intro y _
      simp [v, PacketAtom.function]
  · intro y _
    simp [PacketFormula.RegularAt]
  · intro y _
    simp [bandScale, PacketFormula.eval, CurrentRoom.scaleValue, v]

/-- Discarded free coordinates do not move a dependent scale when no free node
lies strictly between the node and the band.
Source: 04-calculus.tex:315–336. -/
private theorem bandScale_independent_near
    (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m)
    (hdep : l ∉ Set.range F.freeNode) (hnear : p.val ≤ l.val + 1) :
    (bandScale C sign p l).IndependentBefore (fun j => (F.freeNode j).val) p.val := by
  classical
  intro room x y hx hy hord hfree
  by_cases hle : p ≤ l
  · exact room.tail_scales_independent x y hx hy hord hfree l hle
  · have hp : p.val = l.val + 1 := by
      have hnot : ¬ p.val ≤ l.val := (Fin.le_iff_val_le_val).not.mp hle
      omega
    apply congrArg Complex.exp
    rw [(room.flag_equations x hx).2 l hdep, (room.flag_equations y hy).2 l hdep,
      triangular_sum, triangular_sum]
    have hB := C.background_independent sign p l (room.background l) x y
      (((room.mem_domain x).mp hx).2 l) (((room.mem_domain y).mp hy).2 l) hord hfree
    rw [hB]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have hql : l < q := (Finset.mem_filter.mp hq).2
    have hpq : p ≤ q := by
      rw [Fin.le_iff_val_le_val]
      have hlt : l.val < q.val := (Fin.lt_def).mp hql
      omega
    exact congrArg (fun z : ℂ => (F.coefficient l q : ℂ) * z)
      (room.tail_scales_independent x y hx hy hord hfree q hpq)

/- Proof sketch. Germs: an `AddRep` of the product is a background representative and a
current room at one lift; near a common point the current room of the product's lift (or
the pair `⟨room.background l, room⟩` conversely) gives the scale, and by the flag identity
`CurrentRoom.flag_equations` (with `F.triangular`, so only `q > l` occur and
`laterShiftExponent F l 1 q = -a_lq`) `exp(L_l) = exp(b_l) · exp(∑_{q>l} a_lq exp(L_q))`
(`CurrentRoom.monomialValue`); the background and logarithm values of two representatives
at one lift agree near the point (`overlap`). Independence: as `bandMonomial_independent`
(the logarithms of a current room are independent of the later free coordinates).
Formula: `PacketFormula.exp (atom logarithm l)`, as in `bandMonomial_local_formula`. -/
/-- A dependent current scale is the background exponential times the monomial of its
later rates, `Z_l = e^{b_l} ∏_{q>l} W_q^{-a_lq}`, and is a local formula; it is independent
of the discarded free coordinates when the band is at most one above the node (a free node
strictly between the node and the band moves it).
Source: 04-calculus.tex:315–336. -/
theorem scaleProduct_spec (C : PacketCore Tag F n b) (sign : Bool) (p l : Fin m)
    (hdep : l ∉ Set.range F.freeNode) (hl : p.val ≤ l.val + 1) :
    LiftedGermEquiv
        (liftedMul (liftedExp (C.background sign p l))
          (bandMonomial C sign p (laterShiftExponent F l 1)))
        (bandScale C sign p l) ∧
      (bandScale C sign p l).IndependentBefore (fun l => (F.freeNode l).val) p.val ∧
      ∃ f : PacketFormula C, LocalPacketFormula C (bandScale C sign p l) f :=
  ⟨scaleProduct_germ C sign p l hdep,
    bandScale_independent_near C sign p l hdep hl,
    bandScale_local_formula C sign p l⟩

end Hilbert16.OwningSymbols
