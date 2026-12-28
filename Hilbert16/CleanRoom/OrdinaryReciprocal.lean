import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryPolynomial
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryQuotient
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RelativeScalar
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The replayed reciprocal on an ordinary neighborhood

The lower input error is measured at each point in its own
transverse width. On any ordinary variation transport the center
power bound by its exponent inequality and estimate the stored
polynomial at this input. The limit one of the computed unit
keeps the inverse regular. The ordinary radius can then be
chosen independently of the anchor.
Source: `05-elimination.tex:264–317,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r B accuracy depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {time : ℕ → ℕ} {ν : Space J.m} {s : ℕ → ℕ}
  {old : J.Earlier U} {p : CommonInputs U W R.mode.fresh} {proj : CommonInputs J I 1}
  {G : PacketFormula (W.d + 1) W.n W.m W.k}

theorem monomialValue_neg (U : Endpoint source) (a : Space U.m) (x : Space (U.n + U.k)) :
    U.history.value (.monomial (-a)) x = (monomialValue U.field a x)⁻¹ :=
  Factors.exponential_neg _ _

theorem inverse_product_eq {v t d : ℝ} (hd : 0 < d) (hv : 0 < v)
    (read : v * d⁻¹ = t⁻¹) : v * t = d := by
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, inv_zero] at read
    exact (mul_pos hv (inv_pos.mpr hd)).ne' read
  rw [← div_eq_mul_inv, ← one_div, div_eq_div_iff hd.ne' ht, one_mul] at read
  exact read

namespace LiftRequest

set_option maxHeartbeats 2300000 in
theorem ordinary_reciprocal (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (track : Tracks U.anchors.point U.b (p.project ∘ W.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (W.anchors.point i) ∈ U.field.core.realDomain)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (same : J.m = I.m) (other : U.m = J.m) (dim : W.m = I.m)
    (nn : 0 ≤ exponentOfCoordinates J.m ν)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (prior : R.ordinaryInputs h old p proj (B + 2 + accuracy + 1 + 1))
    (hd : B + 2 + accuracy + 1 < depth)
    (test : Correction W (some G))
    (read : ∀ y ∈ W.field.core.realDomain,
      let a := ν ∘ Fin.cast same.symm
      W.history.value (G.mul (.monomial (-(a ∘ Fin.cast dim)))) y =
        (reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a)
          (I.inputAt W h y))⁻¹) :
    R.ordinaryRelative h p accuracy (U.history.value (.monomial (-(ν ∘ Fin.cast other))))
      (-((ν ∘ Fin.cast same.symm) ∘ Fin.cast dim)) G := by
  let a := ν ∘ Fin.cast same.symm
  let T := reverseTaylor R.augmented.transverseIndex depth (monomialValue I.field a)
  let check (x : Space (W.n + W.k)) :=
    let y := I.inputAt W h x
    let width := R.width.current I y ^ R.mode.power
    let correction := W.history.value G x
    let ideal := U.history.value (.monomial (-(ν ∘ Fin.cast other))) (p.project x) /
      W.history.value (.monomial (-(a ∘ Fin.cast dim))) x
    x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < width ∧ 1 / 2 ≤ |correction| ∧ |correction| ≤ 16 ∧
    |correction - ideal| ≤ 16 * width ^ accuracy
  suffices box : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (W.field.ordinaryInput x) W.b < r →
      W.field.freeInput x = W.field.freeInput (W.anchors.point i) → check x by
    obtain ⟨r, hr, ev⟩ := box
    exact ⟨r, 1 / 2, 16, hr, by norm_num, by norm_num, ev⟩
  apply W.ordinary_of_suffix
  intro Z tail fixed
  obtain ⟨tr, admitted⟩ := fixed.projection track inside
  obtain ⟨lim, pos, size⟩ := equation.current calculus tail
  have closeness := R.augmented.ordinary_polynomial (h := h) calculus tail lower tr admitted lim pos size
    (prior Z tail fixed) hd same other ν nn
  have power := ordinary_lower calculus same (h.trans tail) low
  have unit := test.one_on_suffix tail
  filter_upwards [admitted, lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    pos, closeness, power, unit.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    unit.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))] with i hi hs hp hc hb hl hu
  let x := W.inputAt Z tail (Z.anchors.point i)
  let y := I.inputAt W h x
  let d := monomialValue I.field a y
  let v := W.history.value G x
  have here : x ∈ W.field.core.realDomain := tail.inside _ (Z.anchors.admissible i)
  have pd : 0 < d := Real.exp_pos _
  have hv : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hl
  have absV : |v| ≤ 2 := by rw [abs_of_pos hv]; exact hu
  have actual : I.inputAt Z (h.trans tail) (Z.anchors.point i) = y := by
    rw [Endpoint.inputAt_trans h tail]
    rfl
  have back : W.history.value (.monomial (-(a ∘ Fin.cast dim))) x = d⁻¹ := by
    rw [monomialValue_neg, h.monomial_back dim a x here]
  have prod : v * d⁻¹ = (T y)⁻¹ := by
    have result := read x here
    change v * W.history.value (.monomial (-(a ∘ Fin.cast dim))) x = (T y)⁻¹ at result
    rwa [back] at result
  have eq := inverse_product_eq pd hv prod
  rw [actual] at hb
  have err := ordinary_inverse_quotient (B := B + 2) (a := accuracy) hp hs hb hc eq absV
  unfold check
  dsimp only
  refine ⟨here, hi, h.inside _ here, ?_, ?_, absV.trans (by norm_num), ?_⟩
  · change 0 < R.widthPower y
    rw [← actual]
    exact hp
  · exact le_trans hl (le_abs_self v)
  · change |v - U.history.value (.monomial (-(ν ∘ Fin.cast other))) (p.project x) /
        W.history.value (.monomial (-(a ∘ Fin.cast dim))) x| ≤ 16 * R.widthPower y ^ accuracy
    rw [back, monomialValue_neg, inv_div_inv, ← actual]
    exact err

#print axioms ordinary_reciprocal

end LiftRequest

#print axioms inverse_product_eq

end Hilbert16.CleanRoom
