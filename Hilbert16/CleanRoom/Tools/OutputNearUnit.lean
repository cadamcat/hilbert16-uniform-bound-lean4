import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The output bound near the anchors from a unit output

If the output is a unit at the end of a calculation, it is the leading
monomial times a factor with a nonzero limit on every regime. Its quotient
by a power of a width with a positive unit is then a monomial times bounded
factors. When this quotient tends to zero along the anchors, the monomial
has positive order, so it is small on a box about the anchors: an ordinary
ball about the base with the free inputs of an anchor. There the output is
below that power of the width. Source: `05-elimination.tex:283–293,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem coordinates_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
      change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
      exact Subsingleton.elim _ _
  | succ m ih =>
      have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
        funext i
        rfl
      change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
        toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
          toLex (y 0, exponentOfCoordinates m (Fin.tail y))
      rw [← toLex_add]
      apply toLex.injective
      simp [htail, ih]

private theorem coordinates_neg {m : ℕ} (x : Space m) :
    exponentOfCoordinates m (-x) = -exponentOfCoordinates m x := by
  have hsum : exponentOfCoordinates m (-x) + exponentOfCoordinates m x = 0 := by
    rw [← coordinates_add]
    simp [exponentOfCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 hsum

/-- A monomial which tends to zero along a regime has positive order. -/
theorem monomial_order_pos_of_tendsto {T' : Type} {m' k' n' : ℕ} {F' : FlagSignature m' k'} {b' : Space n'}
    (Q : RealPacketField T' F' n' b') (W : PacketRegimeWitness Q.core) (γ : Space m')
    (lim : Tendsto (fun a => monomialValue Q γ (W.point a)) atTop (𝓝 0)) :
    0 < exponentOfCoordinates m' γ := by
  rcases lt_trichotomy (exponentOfCoordinates m' γ) 0 with neg | zero | pos
  · exfalso
    have hpos : 0 < exponentOfCoordinates m' (-γ) := by
      rw [coordinates_neg]
      exact neg_pos.mpr neg
    have decay := strict_monomial_decay Q W hpos
    have one : ∀ a, monomialValue Q γ (W.point a) *
        (Q.monomial (exponentOfCoordinates m' (-γ)) ∘ W.point) a = 1 := by
      intro a
      simp only [Function.comp_apply, monomialValue, RealPacketField.monomial,
        exponentCoordinates_ofCoordinates, ← Real.exp_add, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, neg_neg, neg_add_cancel, Real.exp_zero]
    have prod := lim.mul decay
    rw [mul_zero] at prod
    have ones : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := prod.congr one
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ones)
  · exfalso
    have h0 : γ = 0 := (exponentOfCoordinates_eq_zero_iff γ).mp zero
    have ones : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) :=
      lim.congr fun a => by simp [monomialValue, h0]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ones)
  · exact pos

set_option maxHeartbeats 4000000 in
/-- A unit output divided by a power of a width with a positive unit, tending
to zero along the anchors, is below that power on a box about the anchors. -/
theorem Endpoint.unit_output_box (calculus : Packages.FormulaPacketClosure source) (D : Endpoint source)
    (slot : Fin (D.d+1)) (unit : D.UnitAt slot) (U : Space (D.n+D.k) → ℝ) (μ : Space D.m) (e : ℕ)
    {cU : ℝ} (hcU : 0 < cU)
    (Ulim : ∀ W : PacketRegimeWitness D.field.core, Tendsto (U ∘ W.point) atTop (𝓝 cU))
    (small : Tendsto (fun a => |D.samples slot a| /
      (U (D.anchors.point a) * monomialValue D.field μ (D.anchors.point a))^e) atTop (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ ball D.b r,
      0 < U (Fin.append t (packetFreeInput (D.anchors.point a))) ∧
      |(D.slots slot).value (Fin.append t (packetFreeInput (D.anchors.point a)))| ≤
        (U (Fin.append t (packetFreeInput (D.anchors.point a))) *
          monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))))^e := by
  classical
  obtain ⟨nz, ok, pos, lims⟩ := unit
  obtain ⟨ok₁, result, pay⟩ := (calculus.1 D).1 _ (D.division_wellFormed slot nz)
  have actual := (D.normalized slot nz (Option.some_get ok).symm).2.2
  have pos₁ : ((D.history.packet (D.division slot nz)).get ok₁).Positive := pos
  obtain ⟨L⟩ := (pay pos₁).2
  obtain ⟨cne, _⟩ := lims true
  set R := (D.history.packet (D.division slot nz)).get ok with hRdef
  let c : ℂ := Germ.value ((R.core.tree.array true).coeff 0 : Germ (𝓝 D.b) ℂ)
  have cpos : 0 < ‖c‖ := norm_pos_iff.mpr cne
  have Rlim : ∀ W : PacketRegimeWitness D.field.core,
      Tendsto (fun a => |R.value (W.point a)|) atTop (𝓝 ‖c‖) := by
    intro W
    have t := limit_at_anchors (P := D.field) (A := W) result.1 L true
    refine t.norm.congr fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  -- the quotient monomial
  let ν : Space D.m := exponentCoordinates D.m (D.firstExponent slot nz)
  let γ : Space D.m := ν - e • μ
  have split : ∀ x, D.field.monomial (D.firstExponent slot nz) x =
      monomialValue D.field γ x * monomialValue D.field μ x ^ e := by
    intro x
    have key : (∑ j, ν j * D.field.scale x j) =
        (∑ j, γ j * D.field.scale x j) + (e : ℝ) * (∑ j, μ j * D.field.scale x j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [γ, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      ring
    change Real.exp (-(∑ j, ν j * D.field.scale x j)) =
      Real.exp (-(∑ j, γ j * D.field.scale x j)) * Real.exp (-(∑ j, μ j * D.field.scale x j)) ^ e
    rw [key, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have inside₀ := PacketFormula.result_tail D.slots D.anchors result
  have monLim : Tendsto (fun a => monomialValue D.field γ (D.anchors.point a)) atTop (𝓝 0) := by
    have hU := Ulim D.anchors
    have hR := Rlim D.anchors
    have target : Tendsto (fun a => |D.samples slot a| /
        (U (D.anchors.point a) * monomialValue D.field μ (D.anchors.point a))^e *
          (U ∘ D.anchors.point) a ^ e / |R.value (D.anchors.point a)|) atTop (𝓝 (0 * cU^e / ‖c‖)) :=
      (small.mul (hU.pow e)).div hR cpos.ne'
    rw [zero_mul, zero_div] at target
    refine target.congr' ?_
    filter_upwards [inside₀, hU.eventually (lt_mem_nhds (half_lt_self hcU)),
      hR.eventually (lt_mem_nhds (half_lt_self cpos))] with a hin hu hr
    have hUpos : 0 < U (D.anchors.point a) := lt_trans (half_pos hcU) hu
    have hRpos : 0 < |R.value (D.anchors.point a)| := lt_trans (half_pos cpos) hr
    have hmon : 0 < monomialValue D.field μ (D.anchors.point a) := Real.exp_pos _
    have hγp : 0 < monomialValue D.field γ (D.anchors.point a) := Real.exp_pos _
    change |(D.slots slot).value (D.anchors.point a)| / _ * (U (D.anchors.point a)) ^ e / _ = _
    rw [actual _ hin, split, abs_mul, abs_mul, abs_of_pos hγp, abs_of_pos (pow_pos hmon e), mul_pow]
    field_simp
  have hγ : 0 < exponentOfCoordinates D.m γ := monomial_order_pos_of_tendsto D.field D.anchors γ monLim
  have eqm : ∀ y, D.field.monomial (exponentOfCoordinates D.m γ) y = monomialValue D.field γ y := fun y => by
    simp only [RealPacketField.monomial, monomialValue, exponentCoordinates_ofCoordinates]
  -- the box
  let ε : ℝ := (cU/2)^e / (‖c‖ + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr, box⟩ := ordinary_box D.anchors
    (fun y => y ∈ R.core.realDomain ∧ |R.value y| ≤ ‖c‖ + 1 ∧ monomialValue D.field γ y ≤ ε ∧ cU/2 ≤ U y)
    (fun W => by
      have dec := strict_monomial_decay D.field W hγ
      filter_upwards [Hilbert16.EliminationCharts.packetRestriction_eventually_mem_regime result.1 W (PacketRequest.nonempty D.m D.n D.k D.b).some,
        (Rlim W).eventually (gt_mem_nhds (lt_add_one ‖c‖)), dec.eventually (ge_mem_nhds hε),
        (Ulim W).eventually (lt_mem_nhds (half_lt_self hcU))] with a h1 h2 h3 h4
      refine ⟨h1, h2.le, ?_, h4.le⟩
      rw [← eqm]
      exact h3)
  refine ⟨r, hr, ?_⟩
  filter_upwards [box] with a ha t ht
  obtain ⟨hin, hRb, hm, hU⟩ := ha t ht
  have hUpos : 0 < U (Fin.append t (packetFreeInput (D.anchors.point a))) :=
    lt_of_lt_of_le (half_pos hcU) hU
  have hmon : 0 < monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))) :=
    Real.exp_pos _
  refine ⟨hUpos, ?_⟩
  have hγp : 0 < monomialValue D.field γ (Fin.append t (packetFreeInput (D.anchors.point a))) :=
    Real.exp_pos _
  rw [actual _ hin, split, abs_mul, abs_mul, abs_of_pos hγp, abs_of_pos (pow_pos hmon e), mul_pow]
  calc monomialValue D.field γ (Fin.append t (packetFreeInput (D.anchors.point a))) *
          monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))) ^ e *
          |R.value (Fin.append t (packetFreeInput (D.anchors.point a)))|
        ≤ ε * monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))) ^ e * (‖c‖ + 1) := by
          gcongr
    _ = (cU/2)^e * monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))) ^ e := by
          simp only [ε]
          field_simp
    _ ≤ U (Fin.append t (packetFreeInput (D.anchors.point a))) ^ e *
          monomialValue D.field μ (Fin.append t (packetFreeInput (D.anchors.point a))) ^ e := by
          gcongr

/-- The output bound near the anchors for a unit output and a regular width
at the start of the calculation, when the output divided by the power of the
width tends to zero along the anchors. -/
theorem Segment.outputNear_of_unit (calculus : Packages.FormulaPacketClosure source) {X J D : Endpoint source}
    (C : Segment X J D) (slot : Fin (D.d+1)) (unit : D.UnitAt slot) (w : StageWidth J) (reg : w.Regular J)
    (e : ℕ) (small : Tendsto (fun a => |D.samples slot a| /
      (w.current J (C.atStart (D.anchors.point a)))^e) atTop (𝓝 0)) :
    C.OutputNear slot w e := by
  obtain ⟨cU, hcU, lims⟩ := Width.Regular.unit_every_regime w reg calculus
  let U : Space (D.n+D.k) → ℝ := fun x => J.history.value w.unit (C.atStart x)
  let μ : Space D.m := w.exponent ∘ Fin.cast C.sameFlag.symm
  have factor : ∀ x ∈ D.field.core.realDomain, w.current J (C.atStart x) = U x * monomialValue D.field μ x := by
    intro x hx
    rw [Width.current_product, C.earlier.monomial_back C.sameFlag.symm w.exponent x hx]
    simp only [RealPacketField.monomial, monomialValue, exponentCoordinates_ofCoordinates, Segment.atStart, U]
  have Ulim : ∀ W : PacketRegimeWitness D.field.core, Tendsto (U ∘ W.point) atTop (𝓝 cU) :=
    fun W => C.earlier.common_limit_pullback (J.history.value w.unit) cU lims W
  have small' : Tendsto (fun a => |D.samples slot a| /
      (U (D.anchors.point a) * monomialValue D.field μ (D.anchors.point a))^e) atTop (𝓝 0) :=
    small.congr fun a => by rw [factor _ (D.anchors.admissible a)]
  obtain ⟨r, hr, box⟩ := D.unit_output_box calculus slot unit U μ e hcU Ulim small'
  refine ⟨r, hr, ?_⟩
  filter_upwards [box] with a ha x hx hfree hball
  have hxe : x = Fin.append (D.field.ordinaryInput x) (packetFreeInput (D.anchors.point a)) := by
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      rfl
    | right i =>
      rw [Fin.append_right]
      exact congrFun hfree i
  obtain ⟨hpos, hbound⟩ := ha (D.field.ordinaryInput x) hball
  rw [← hxe] at hpos hbound
  rw [factor x hx]
  exact ⟨mul_pos hpos (Real.exp_pos _), hbound⟩

#print axioms monomial_order_pos_of_tendsto
#print axioms Endpoint.unit_output_box
#print axioms Segment.outputNear_of_unit

end Hilbert16.CleanRoom
