import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.DirectPromotionTangents
import Hilbert16.CleanRoom.Tools.DirectResidualInverse
import Hilbert16.CleanRoom.Tools.FormulaFirstDerivative
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inverse Jacobian at the actual signed promotion

The regular inverse reading bounds the tangent in every retained
physical direction. The last scalar equation controls the sole
added residual, and its differentiated width is bounded in all
other directions by positivity of the stored formula.
Source: `05-elimination.tex:100–175,184–201,334–381,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K E : Endpoint source} {C : Segment X J K} {S : Segment K K E}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected promoted physical square has a single inverse
power loss in the size of the original scalar. The nonzero
residual derivative is tested on this very chart. -/
theorem direct_promotion_jacobian (L : Layout (C.extend S) 0 r)
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hitsB : B.Hits)
    (p : Retention W K) (one : K.n+K.k = W.n+W.k+1)
    (l : ℕ) (d : ℕ) (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion d c q none]) (dimK : K.n = l+1) (dimE : E.n = l)
    (ξ : Fin (K.n+K.k)) (residual : ξ ∉ range p.position)
    (lastIn : Fin.castAdd K.k (Fin.cast dimK.symm (Fin.last l)) ∈ range p.position)
    (admit : MapsTo p.project K.field.core.realDomain W.field.core.realDomain)
    (map : ∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x))
    (hits : (C.extend S).Hits) (plainS : S.Plain) (hitsS : S.Hits)
    (w : StageWidth K) (reg : w.Regular K) (sign : Bool)
    (equation : ∀ x ∈ E.field.core.realDomain,
      S.input x (Fin.castAdd K.k (Fin.cast dimK.symm (Fin.last l))) = w.current K (S.input x) * lateralSign sign)
    (back : Space (X.n+X.k) → Space W.n)
    (read : ∀ x ∈ W.field.core.realDomain, back (B.input x) = W.field.ordinaryInput x)
    (uniform : ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ back (X.anchors.point a) ∧ ‖fderiv ℝ back (X.anchors.point a)‖ ≤ A)
    (ρ : ℕ → ℝ)
    (unit : ∀ᶠ a in atTop, 0 < (C.extend S).hitScale ρ a ∧ (C.extend S).hitScale ρ a ≤ 1)
    (smaller : ∀ᶠ a in atTop, (C.extend S).hitScale ρ a ≤ w.current K (S.input (E.anchors.point a)))
    (lower : ∀ᶠ a in atTop, w.current K (S.input (E.anchors.point a)) / 2 ≤
      |fderiv ℝ (w.current K) (S.input (E.anchors.point a)) (Pi.single ξ 1)|) :
    L.JacobianBound id L.anchor ((C.extend S).hitScale ρ) 1 := by
  obtain ⟨A,hA,backBound⟩ := uniform
  obtain ⟨ok,pos,_,_,_,_,_⟩ := reg.store calculus
  obtain ⟨D₀,hD₀,widthBound⟩ := K.history.first_derivative_bounded w.formula ok pos
  let Q := C.extend S
  let ζ := Fin.castAdd K.k (Fin.cast dimK.symm (Fin.last l))
  let proj : Space (K.n+K.k) →L[ℝ] ℝ := ContinuousLinearMap.proj ζ
  have ne : ζ ≠ ξ := fun eq => residual (eq ▸ lastIn)
  have projBound : ‖proj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact norm_le_pi_norm x ζ
  have absSign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have result := K.history.packet_result _ (Option.some_get ok).symm
  let D := 1+D₀
  refine ⟨A*(1+2*D),by dsimp [D]; positivity,?_⟩
  filter_upwards [unit,smaller,lower,hits.strict.tendsto_atTop.eventually backBound,
    hitsS.strict.tendsto_atTop.eventually ((PacketFormula.result_tail K.slots K.anchors result).and widthBound)]
    with a hu small low hb hw
  let z := L.anchor a
  let r := Q.hitScale ρ a
  let x := S.input (E.anchors.point a)
  have inside : z ∈ L.domain a := by
    change L.assemble a z ∈ E.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact E.anchors.admissible a
  have input : Q.input (L.assemble a z) = X.anchors.point (Q.index a) := by
    rw [L.assemble_anchor hits,hits.exact_hit]
  have xEq : S.atStart (L.assemble a z) = x := by rw [L.assemble_anchor hits,← plainS.input]
  have diffW : DifferentiableAt ℝ (w.current K) x := by
    rw [show x = K.anchors.point (S.index a) from hitsS.exact_hit a]
    exact (K.history.analytic_on_room w.formula ok _ hw.1).differentiableAt
  have normW : ‖fderiv ℝ (w.current K) x‖ ≤ D₀ := by
    rw [show x = K.anchors.point (S.index a) from hitsS.exact_hit a]
    exact hw.2
  let g := fderiv ℝ (S.atStart ∘ L.assemble a) z
  let f := fderiv ℝ (L.square a) z
  let row : Space (K.n+K.k) →L[ℝ] ℝ := proj - lateralSign sign • fderiv ℝ (w.current K) x
  have upper : ‖row‖ ≤ D := by
    calc
      ‖row‖ ≤ ‖proj‖ + ‖lateralSign sign • fderiv ℝ (w.current K) x‖ := norm_sub_le _ _
      _ ≤ D := by
        rw [norm_smul,Real.norm_eq_abs,absSign,one_mul]
        exact add_le_add projBound normW
  have lowerRow : r/2 ≤ |row (Pi.single ξ 1)| := by
    have hz : proj (Pi.single ξ 1) = 0 := by
      change (Pi.single ξ (1 : ℝ) : Space (K.n+K.k)) ζ = 0
      simp [Pi.single_apply,ne]
    change r/2 ≤ |proj (Pi.single ξ 1) - lateralSign sign * fderiv ℝ (w.current K) x (Pi.single ξ 1)|
    rw [hz,zero_sub,abs_neg,abs_mul,absSign,one_mul]
    exact (div_le_div_of_nonneg_right small (by norm_num)).trans low
  have hG : HasFDerivAt (S.atStart ∘ L.assemble a) g z :=
    ((S.earlier.analytic_input _ inside).differentiableAt.comp z
      ((L.assemble_contDiff a).differentiable (by simp) _)).hasFDerivAt
  have hRow : HasFDerivAt (fun y => proj y - lateralSign sign * w.current K y) row x := by
    have eqFun : (fun y : Space (K.n+K.k) => lateralSign sign * w.current K y) = lateralSign sign • w.current K := rfl
    rw [show (fun y => proj y - lateralSign sign * w.current K y) =
      (fun y => proj y) - (fun y => lateralSign sign * w.current K y) from rfl,eqFun]
    exact proj.hasFDerivAt.sub (diffW.hasFDerivAt.const_smul (lateralSign sign))
  have hZero : (fun y => proj y - lateralSign sign * w.current K y) ∘ S.atStart ∘ L.assemble a =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(L.domain_open a).mem_nhds inside] with y hy
    change S.atStart (L.assemble a y) ζ - lateralSign sign * w.current K (S.atStart (L.assemble a y)) = 0
    rw [← plainS.input,equation _ hy]
    ring
  have vanishes (v : Space (X.n+0)) : row (g v) = 0 := by
    have hRow' : HasFDerivAt (fun y => proj y - lateralSign sign * w.current K y) row
        (S.atStart (L.assemble a z)) := by rw [xEq]; exact hRow
    have chain := hRow'.comp z hG
    have zero := (chain.congr_of_eventuallyEq hZero.symm).fderiv
    rw [fderiv_const_apply] at zero
    exact (DFunLike.congr_fun zero v).symm
  have same (v : Space (X.n+0)) : ‖v‖ ≤ ‖g v‖ :=
    L.promotion_tangent_same l d c q steps dimK dimE inside v
  have other (v : Space (X.n+0)) : ‖g v - g v ξ • (Pi.single ξ 1 : Space (K.n+K.k))‖ ≤ A * ‖f v‖ := by
    apply L.promotion_other_tangent B plain hitsB p one ξ residual admit map hits back read inside hA.le
    · rw [input]
      exact hb.1
    · rw [input]
      exact hb.2
  have rpos : 0 < r := hu.1
  obtain ⟨inv,paid⟩ := direct_residual_inverse_bound f (fun v => g v) row ξ (half_pos rpos)
    hA.le (by dsimp [D]; positivity) lowerRow upper same other vanishes
  refine ⟨inv,paid.trans ?_⟩
  change A * (1+D/(r/2)) ≤ A*(1+2*D)*(r^1)⁻¹
  rw [pow_one]
  have reciprocal : 1 ≤ r⁻¹ := (one_le_inv₀ rpos).mpr hu.2
  calc
    A * (1 + D / (r / 2)) = A * (1 + 2*D*r⁻¹) := by field_simp <;> ring
    _ ≤ A * (r⁻¹ + 2*D*r⁻¹) := mul_le_mul_of_nonneg_left (add_le_add_left reciprocal _) hA.le
    _ = _ := by ring

#print axioms direct_promotion_jacobian

end Hilbert16.CleanRoom.Layout
