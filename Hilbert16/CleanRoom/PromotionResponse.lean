import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PromotionTangent
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.ThicknessResponseAtAnchor
/-! # The transverse response of a promotion

Differentiate the exact transverse identity on the completed
layout, including its dependence through the records. Subtract the
distinguished residual direction before estimating the action of
the strict width derivative on the remaining input tangent.
Source: `05-elimination.tex:120–135,319–345,352–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {sign : Bool}
  {i : ℕ} {x : Space (X.n + e')}

def PromotionEquation (R : LiftRequest X I L) (h : I.Earlier E) (sign : Bool) : Prop :=
  ∀ y ∈ E.field.core.realDomain,
    I.inputAt E h y R.augmented.transverseIndex =
      R.widthPower (I.inputAt E h y) * lateralSign sign

theorem PromotionEquation.extend {h : I.Earlier E} (eq : R.PromotionEquation h sign)
    (tail : E.Earlier Z) : R.PromotionEquation (h.trans tail) sign := by
  intro y hy
  rw [Endpoint.inputAt_trans h tail]
  exact eq _ (tail.inside _ hy)

theorem PromotionEquation.at_anchors (eq : R.PromotionEquation V.earlier sign) :
    ∀ᶠ i in atTop, V.atStart (E.anchors.point i) R.augmented.transverseIndex =
      R.width.current I (V.atStart (E.anchors.point i)) ^ R.mode.power * lateralSign sign :=
  Eventually.of_forall fun i => eq _ (E.anchors.admissible i)

theorem PromotionEquation.tangent (eq : R.PromotionEquation V.earlier sign)
    (inside : x ∈ M.domain i)
    (smooth : DifferentiableAt ℝ R.widthPower (V.atStart (M.assemble i x)))
    (v : Space (X.n + e')) :
    M.tangent i x v R.augmented.transverseIndex =
      lateralSign sign * fderiv ℝ R.widthPower (V.atStart (M.assemble i x)) (M.tangent i x v) := by
  let slot : Space (I.n + I.k) →L[ℝ] ℝ := ContinuousLinearMap.proj R.augmented.transverseIndex
  have left := slot.hasFDerivAt.comp x (M.has_tangent inside)
  have right := (smooth.hasFDerivAt.comp x (M.has_tangent inside)).mul_const (lateralSign sign)
  have same : slot ∘ V.atStart ∘ M.assemble i =ᶠ[𝓝 x]
      fun z => R.widthPower (V.atStart (M.assemble i z)) * lateralSign sign := by
    filter_upwards [(M.domain_open i).mem_nhds inside] with y hy
    exact eq _ hy
  exact DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq same)) v

theorem PromotionEquation.response (eq : R.PromotionEquation V.earlier sign)
    (retain : V.retention = R.retention) (inside : x ∈ M.domain i)
    (smooth : DifferentiableAt ℝ R.widthPower (V.atStart (M.assemble i x)))
    (small : ‖fderiv ℝ R.widthPower (V.atStart (M.assemble i x))‖ ≤ 1)
    {s : ℝ} {j : Fin (I.n + I.k)}
    (direct : s ≤ 4 * |fderiv ℝ R.widthPower (V.atStart (M.assemble i x)) (Pi.single j 1)|)
    (v : Space (X.n + e')) (u : ℝ) :
    s * |u| ≤ 4 * (‖fderiv ℝ (M.square i) x v‖ +
      ‖M.tangent i x v - u • (Pi.single j 1 : Space (I.n + I.k))‖) := by
  let D := fderiv ℝ R.widthPower (V.atStart (M.assemble i x))
  let h := M.tangent i x v
  let z := u • (Pi.single j 1 : Space (I.n + I.k))
  have read : M.squarePosition (Fin.castAdd e' (Fin.cast R.center.1.symm (Fin.last Y.n))) =
      R.augmented.transverseIndex := by
    rw [Layout.squarePosition, Fin.addCases_left, retain]
    exact Fin.ext R.transverse_input
  have main := norm_le_pi_norm (fderiv ℝ (M.square i) x v)
    (Fin.castAdd e' (Fin.cast R.center.1.symm (Fin.last Y.n)))
  have signUnit : |lateralSign sign| = 1 := by cases sign <;> norm_num [lateralSign]
  rw [M.square_tangent inside, read, eq.tangent inside smooth, Real.norm_eq_abs, abs_mul,
    signUnit, one_mul] at main
  have off : |D (h - z)| ≤ ‖h - z‖ := by
    rw [← Real.norm_eq_abs]
    exact (D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) small)
  have value : |D z| ≤ ‖fderiv ℝ (M.square i) x v‖ + ‖h - z‖ := by
    have split : D z = D h - D (h - z) := by rw [map_sub, sub_sub_cancel]
    rw [split]
    exact (abs_sub _ _).trans (add_le_add main off)
  refine (mul_le_mul_of_nonneg_right direct (abs_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm _ |u|, ← abs_mul]
  have eqz : D z = u * D (Pi.single j 1) := by unfold z; rw [map_smul, smul_eq_mul]
  rw [eqz] at value
  exact mul_le_mul_of_nonneg_left value (by norm_num)

theorem direct_width_lower {N : ℕ} {f : Space N → ℝ} {y v : Space N} {s : ℝ}
    (smooth : DifferentiableAt ℝ f y) (pos : 0 < s) (scale : s ≤ 2 * |f y|)
    (direct : 1 / 2 ≤ |fderiv ℝ (Real.log ∘ f) y v|) :
    s ≤ 4 * |fderiv ℝ f y v| := by
  have nz : 0 < |f y| := by linarith
  have eq := (smooth.hasFDerivAt.log (abs_pos.mp nz)).fderiv
  change 1 / 2 ≤ |fderiv ℝ (fun x => Real.log (f x)) y v| at direct
  rw [eq, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, ← div_eq_inv_mul,
    le_div_iff₀ nz] at direct
  linarith

#print axioms PromotionEquation.extend
#print axioms PromotionEquation.at_anchors
#print axioms PromotionEquation.tangent
#print axioms PromotionEquation.response
#print axioms direct_width_lower

end Hilbert16.CleanRoom.LiftRequest
