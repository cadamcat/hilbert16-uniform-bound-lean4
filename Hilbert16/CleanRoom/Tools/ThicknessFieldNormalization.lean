import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryNormalization
import Hilbert16.CleanRoom.Tools.SingleThicknessFieldRoom
import Hilbert16.CleanRoom.WidthScale
/-! # The uniform thickness field bound after correction

An ordinary estimate at a prescribed power of the regular width
gives positivity of the quotient by its strict monomial. Positivity
survives the final selection and correction because the calculated
fields are retained. The bounded quotient and the positive regular
unit then give the requested bound on every output regime with two
fixed extra powers of the width. Source: `05-elimination.tex:439–493,
636–673,870–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E Z : Endpoint source} {w : StageWidth I}

/-- The prescribed pure width power is the same actual monomial
on each later chart, through its initial input map. -/
theorem Earlier.width_monomial_power (h : I.Earlier E) (hm : I.m = E.m) (N : ℕ) (x : Space (E.n+E.k))
    (hx : x ∈ E.field.core.realDomain) :
    monomialValue E.field (fun j => (N:ℝ) * w.exponent (Fin.cast hm.symm j)) x =
      (monomialValue I.field w.exponent (I.inputAt E h x))^N := by
  have read := h.read_monomial hm.symm (fun j => (N:ℝ) * w.exponent (Fin.cast hm.symm j)) x hx
  have expEq : (fun j => (N:ℝ)*w.exponent (Fin.cast hm.symm j)) ∘ Fin.cast hm = fun j => (N:ℝ)*w.exponent j := by
    funext j
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
  rw [expEq] at read
  rw [← read]
  unfold monomialValue
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [mul_assoc,← Finset.mul_sum]
  ring

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once an ordinary bound is tested on the actual uncorrected
fields, every output regime of the corrected field list has the
required coarse field bound. -/
theorem coarse_of_ordinary_width_bound (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) (same : E.SameCalculatedFields Z) (h : I.Earlier E) (g : I.Earlier Z)
    (hm : I.m = E.m) (hn : I.m = Z.m) (j : Fin (E.d+1)) (j' : Fin (Z.d+1)) (slot : j.val=j'.val)
    (M : ℕ) (K : ℝ) (hK : 0 < K)
    (bound : ∀ (U : Endpoint source) (tail : E.Earlier U), tail.fixedFree →
      ∀ᶠ a in atTop, |(E.slots j).value (E.inputAt U tail (U.anchors.point a))| ≤
        K * (w.current I (I.inputAt U (h.trans tail) (U.anchors.point a)))^(M+3))
    (B : PacketRegimeWitness Z.field.core) :
    ∀ᶠ a in atTop,
      let ρ := w.current I (I.inputAt Z g (B.point a))
      0 < ρ ∧ |(Z.slots j').value (B.point a)| ≤ ρ^M := by
  let γ : Space E.m := fun j => ((M+2 : ℕ) : ℝ) * w.exponent (Fin.cast hm.symm j)
  let ν : Space Z.m := fun j => ((M+2 : ℕ) : ℝ) * w.exponent (Fin.cast hn.symm j)
  have ordinary : ∀ (U : Endpoint source) (tail : E.Earlier U), tail.fixedFree →
      ∀ᶠ a in atTop, |(E.slots j).value (E.inputAt U tail (U.anchors.point a))| ≤
        K * monomialValue E.field γ (E.inputAt U tail (U.anchors.point a)) := by
    intro U tail fixed
    have powers := (h.trans tail).width_power_bounds calculus reg (power := 1) one_pos (M+2)
    filter_upwards [bound U tail fixed,powers] with a ha hp
    have eq := h.width_monomial_power (w := w) hm (M+2) _ (tail.inside _ (U.anchors.admissible a))
    have map := congrFun (Endpoint.inputAt_trans h tail) (U.anchors.point a)
    simp only [Function.comp_apply] at map
    rw [← map] at eq
    simp only [pow_one] at hp
    exact ha.trans (mul_le_mul_of_nonneg_left (hp.2.trans_eq eq.symm) hK.le)
  obtain ⟨ok,pos⟩ := E.positive_normalization_of_suffix_bound calculus j γ K hK ordinary
  have form : HEq (PacketFormula.mul (.base j) (.monomial (-γ)) : E.Expression)
      (PacketFormula.mul (.base j') (.monomial (-ν)) : Z.Expression) := by
    rcases E with ⟨T',M',K',N',d',G',c',Y',A',H'⟩
    obtain ⟨B',H,rfl⟩ := same
    obtain rfl : j=j' := Fin.ext slot
    rfl
  obtain ⟨good,positive⟩ := same.positive _ _ form ok pos
  let f : Z.Expression := .mul (.base j') (.monomial (-ν))
  obtain ⟨D,hD,all⟩ := Z.history.jet_eventually_bounded f good positive []
  obtain ⟨c,hc,units⟩ := reg.unit_every_regime w calculus
  let q := I.inputAt Z g ∘ B.point
  let ρ := w.current I ∘ q
  have unit := g.common_limit_pullback (I.history.value w.unit) c units B
  obtain ⟨positiveWidth,lim⟩ := reg.vanishes_on_suffix calculus g B
  let H := D*(2/c)^(M+2)
  have slack : Tendsto (fun a => H * (ρ a)^2) atTop (𝓝 0) := by
    have vanishes : Tendsto ρ atTop (𝓝 0) := lim
    simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero] using (vanishes.pow 2).const_mul H
  filter_upwards [all B,unit.eventually (lt_mem_nhds (half_lt_self hc)),positiveWidth,
    slack.eventually (gt_mem_nhds zero_lt_one)] with a ha hu hp hs
  have unitPos : 0 < I.history.value w.unit (q a) := (half_pos hc).trans hu
  have value : Z.history.value f (B.point a) = (Z.slots j').value (B.point a) / monomialValue Z.field ν (B.point a) := by
    simp only [f,StageHistory.value,PacketFormula.value,PacketFormula.eval,monomialValue,Pi.neg_apply,neg_mul,
      Finset.sum_neg_distrib,neg_neg,Real.exp_neg,div_eq_mul_inv]
    simp only [Function.comp_apply,Endpoint.field,inv_inv]
  change |Z.history.value f (B.point a)| ≤ D at ha
  have monoPos : 0 < monomialValue Z.field ν (B.point a) := Real.exp_pos _
  rw [value,abs_div,abs_of_pos monoPos,div_le_iff₀ monoPos] at ha
  have pure := g.width_monomial_power (w := w) hn (M+2) (B.point a) (B.admissible a)
  have pay : monomialValue I.field w.exponent (q a) ≤ (2/c)*ρ a := by
    change I.history.value w.unit (q a) > c/2 at hu
    rw [show ρ a = I.history.value w.unit (q a)*monomialValue I.field w.exponent (q a) by
      change w.current I (q a) = _
      rw [Width.current_product,RealPacketField.monomial,exponentCoordinates_ofCoordinates] <;> rfl]
    have hp' : c/2 * monomialValue I.field w.exponent (q a) ≤ I.history.value w.unit (q a)*monomialValue I.field w.exponent (q a) :=
      mul_le_mul_of_nonneg_right hu.le (Real.exp_pos _).le
    -- Compare after multiplying by the positive limiting unit.
    calc monomialValue I.field w.exponent (q a) = (2/c)*(c/2*monomialValue I.field w.exponent (q a)) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp' (by positivity)
  refine ⟨hp,?_⟩
  change |(Z.slots j').value (B.point a)| ≤ ρ a^M
  rw [pure] at ha
  calc _ ≤ D * monomialValue I.field w.exponent (q a)^(M+2) := ha
    _ ≤ D * ((2/c)*ρ a)^(M+2) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le pay _) hD.le
    _ = (H*ρ a^2)*ρ a^M := by rw [mul_pow,pow_add]; dsimp [H]; ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hp.le _) hs.le

#print axioms Earlier.width_monomial_power
#print axioms coarse_of_ordinary_width_bound

end Hilbert16.CleanRoom.Endpoint
