import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.ThicknessEstimate
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.FormulaFirstDerivative
import Hilbert16.CleanRoom.Tools.NoRecordTangent
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Inverting a single thickness with no records

The regular old coordinate map controls all components at the start.
After the thickness the only rescaled component is the transverse
one. Differentiate its actual width equation at the reference;
the derivative of the positive width is bounded, so the inverse
loses at most the chosen thickness power. Source:
`05-elimination.tex:233–245,334–352,383–400,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} {Q : Segment X J E}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed full ordinary back map and the scalar thickness
identity give the local inverse estimate at an actual reference. -/
theorem single_thickness_inverse_at (L : Layout Q e 0)
    (a : ℕ) {z : Space (X.n+e)} (inside : z ∈ L.domain a)
    (back : Space (J.n+J.k) → Space (E.n+E.k)) (width : Space (J.n+J.k) → ℝ)
    (ξ : Fin (E.n+E.k)) (power : ℕ) (hp : 0 < power)
    (read : ∀ x ∈ E.field.core.realDomain, ∀ j,
      back (Q.atStart x) j = if j = ξ then width (Q.atStart x) ^ power * x ξ else x j)
    (K D : ℝ) (hK : 0 < K) (hD : 0 < D)
    (backDiff : DifferentiableAt ℝ back (Q.atStart (L.assemble a z)))
    (widthDiff : DifferentiableAt ℝ width (Q.atStart (L.assemble a z)))
    (backBound : ‖fderiv ℝ back (Q.atStart (L.assemble a z))‖ ≤ K)
    (widthBound : ‖fderiv ℝ width (Q.atStart (L.assemble a z))‖ ≤ D)
    (pos : 0 < width (Q.atStart (L.assemble a z))) (small : width (Q.atStart (L.assemble a z)) ≤ 1)
    (coordinateSmall : |L.assemble a z ξ| ≤ 1) :
    (fderiv ℝ (L.square a) z).IsInvertible ∧
      ‖(fderiv ℝ (L.square a) z).inverse‖ ≤ (K + (power : ℝ)*D) * (width (Q.atStart (L.assemble a z)) ^ power)⁻¹ := by
  let r := width (Q.atStart (L.assemble a z))
  let start := Q.atStart ∘ L.assemble a
  let t := L.tangent a z
  let f := fderiv ℝ (L.square a) z
  let g := (fderiv ℝ back (start z)).comp t
  let u := (fderiv ℝ width (start z)).comp t
  have hback : HasFDerivAt (back ∘ start) g z := backDiff.hasFDerivAt.comp z (L.has_tangent inside)
  have hwidth : HasFDerivAt (width ∘ start) u z := widthDiff.hasFDerivAt.comp z (L.has_tangent inside)
  have assemble : HasFDerivAt (L.assemble a) L.assembleLinear z := by
    rw [funext (L.assemble_affine a)]
    exact L.assembleLinear.hasFDerivAt.const_add _
  apply inverse_of_lower_bound f (K := (K + (power : ℝ)*D) * (r^power)⁻¹) (by positivity)
  intro v
  have startBound := L.no_record_tangent_bound inside v
  have bg : ‖g v‖ ≤ K * ‖f v‖ := by
    change ‖fderiv ℝ back (start z) (t v)‖ ≤ _
    exact ((fderiv ℝ back (start z)).le_opNorm _).trans
      (mul_le_mul backBound startBound (norm_nonneg _) hK.le)
  have bu : |u v| ≤ D * ‖f v‖ := by
    rw [← Real.norm_eq_abs]
    change ‖fderiv ℝ width (start z) (t v)‖ ≤ _
    exact ((fderiv ℝ width (start z)).le_opNorm _).trans
      (mul_le_mul widthBound startBound (norm_nonneg _) hD.le)
  have rpos : 0 < r ^ power := pow_pos pos _
  have rsmall : r ^ power ≤ 1 := pow_le_one₀ pos.le small
  refine (L.assembleLinear_lower v).trans ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let proj : Space (E.n+E.k) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hproj := proj.hasFDerivAt.comp z hback
  have hcoord := proj.hasFDerivAt.comp z assemble
  have bound : |g v j| ≤ K * ‖f v‖ := (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g v) j : _ ≤ ‖g v‖).trans bg
  by_cases equal : j = ξ
  · subst j
    have readEq : proj ∘ back ∘ start =ᶠ[𝓝 z] fun y => (width (start y)) ^ power * L.assemble a y ξ := by
      filter_upwards [(L.domain_open a).mem_nhds inside] with y hy
      exact (read _ hy ξ).trans (if_pos rfl)
    have prod := (hwidth.pow power).mul hcoord
    have eq := DFunLike.congr_fun ((hproj.congr_of_eventuallyEq readEq.symm).unique prod) v
    change g v ξ = _ at eq
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul,ContinuousLinearMap.proj_apply,Function.comp_apply] at eq
    have diffEq : r ^ power * L.assembleLinear v ξ = g v ξ - (power : ℝ) * r^(power-1) * u v * L.assemble a z ξ := by
      have eq' : g v ξ = r^power * L.assembleLinear v ξ + L.assemble a z ξ * ((power : ℝ)*r^(power-1)*u v) := by
        simpa only [nsmul_eq_mul,proj,ContinuousLinearMap.proj_apply,r,start,Function.comp_apply] using eq
      linear_combination -eq'
    have paid : |(power : ℝ) * r^(power-1) * u v * L.assemble a z ξ| ≤ (power : ℝ)*D*‖f v‖ := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg pos.le _)]
      calc
        _ ≤ ((power : ℝ)*r^(power-1))*(D*‖f v‖)*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left bu (by positivity)) coordinateSmall (abs_nonneg _) (by positivity)
        _ ≤ (power : ℝ)*D*‖f v‖ := by
          rw [mul_one,mul_assoc ((power : ℝ)),mul_assoc ((power : ℝ)) D]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (pow_le_one₀ pos.le small)) (by positivity)
    have scaled : r^power * |L.assembleLinear v ξ| ≤ (K + (power : ℝ)*D) * ‖f v‖ := by
      rw [← abs_of_pos rpos,← abs_mul,diffEq]
      exact (abs_sub _ _).trans ((add_le_add bound paid).trans_eq (by ring))
    rw [Real.norm_eq_abs, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ rpos, mul_comm]
    exact scaled
  · have readEq : proj ∘ back ∘ start =ᶠ[𝓝 z] proj ∘ L.assemble a := by
      filter_upwards [(L.domain_open a).mem_nhds inside] with y hy
      exact (read _ hy j).trans (if_neg equal)
    have eq := DFunLike.congr_fun ((hproj.congr_of_eventuallyEq readEq.symm).unique hcoord) v
    change g v j = L.assembleLinear v j at eq
    rw [Real.norm_eq_abs,← eq]
    have k : K ≤ (K + (power : ℝ)*D)*(r^power)⁻¹ := by
      calc
        K ≤ K + (power : ℝ)*D := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) ((one_le_inv₀ rpos).mpr rsmall)
    exact bound.trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected width and the actual matched input anchors give
the uniform inverse estimate at the chosen thickness power. -/
theorem single_thickness_jacobian (L : Layout Q e 0) (hits : Q.Hits)
    (calculus : Packages.FormulaPacketClosure source)
    (back : Space (J.n+J.k) → Space (E.n+E.k)) (w : StageWidth J) (reg : w.Regular J)
    (ξ : Fin E.n) (base : E.b ξ = 0) (power : ℕ) (hp : 0 < power)
    (kept : J.AnchorsKept E Q.earlier)
    (read : ∀ x ∈ E.field.core.realDomain, ∀ j,
      back (Q.atStart x) j = if j = Fin.castAdd E.k ξ then w.current J (Q.atStart x) ^ power * x (Fin.castAdd E.k ξ) else x j)
    (backJet : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ back (J.anchors.point a) ∧ ‖fderiv ℝ back (J.anchors.point a)‖ ≤ K) :
    L.JacobianBound id L.anchor (Q.hitScale (w.current J ∘ J.anchors.point)) power := by
  obtain ⟨K,hK,bound⟩ := backJet
  obtain ⟨ok,pos,_,_,_,_,_⟩ := reg.store calculus
  obtain ⟨D,hD,widthBound⟩ := J.history.first_derivative_bounded w.formula ok pos
  let result := J.history.packet_result _ (Option.some_get ok).symm
  have sub := (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have conv := tendsto_pi_nhds.mp E.anchors.ordinary_converges ξ
  rw [base] at conv
  have tiny : Tendsto (fun a => |E.anchors.point a (Fin.castAdd E.k ξ)|) atTop (𝓝 0) := by simpa using conv.abs
  refine ⟨K+(power : ℝ)*D,by positivity,?_⟩
  filter_upwards [kept,sub.eventually bound,sub.eventually widthBound,
    sub.eventually (PacketFormula.result_tail J.slots J.anchors result),sub.eventually reg.vanishes.1,
    sub.eventually (reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)),tiny.eventually (gt_mem_nhds zero_lt_one)]
    with a hk hb hw hr hpw hsmall hξ
  have inside : L.anchor a ∈ L.domain a := by
    change L.assemble a (L.anchor a) ∈ E.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact E.anchors.admissible a
  have xEq : Q.atStart (L.assemble a (L.anchor a)) = J.anchors.point (J.indexAt E Q.earlier a) := by
    rw [L.assemble_anchor hits]
    exact hk
  have diff : DifferentiableAt ℝ (w.current J) (J.anchors.point (J.indexAt E Q.earlier a)) :=
    (J.history.analytic_on_room w.formula ok _ hr).differentiableAt
  have paid := L.single_thickness_inverse_at a inside back (w.current J) (Fin.castAdd E.k ξ) power hp read
    K D hK hD (xEq.symm ▸ hb.1) (xEq.symm ▸ diff) (xEq.symm ▸ hb.2) (xEq.symm ▸ hw)
    (xEq.symm ▸ hpw) (xEq.symm ▸ hsmall.le) (by rw [L.assemble_anchor hits]; exact hξ.le)
  rw [xEq] at paid
  exact paid

#print axioms single_thickness_inverse_at
#print axioms single_thickness_jacobian

end Hilbert16.CleanRoom.Layout
