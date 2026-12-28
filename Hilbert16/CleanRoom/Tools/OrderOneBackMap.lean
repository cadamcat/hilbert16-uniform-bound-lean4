import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.FormulaFirstDerivative
import Hilbert16.CleanRoom.Tools.RegularAffineLayout
/-! # The uniform inverse reading of the regular ordinary block

The inverse reading consists of the retained affine coordinates and
the computed normalized scalar. Its first derivative is bounded at
the old exact hits, independently of the floor chosen afterward.
Source: `05-elimination.tex:184–201,691–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Read the old regular coordinates from a physical input. -/
def orderOneBack {l k : ℕ} (b : Space (l+1)) (A : Space (l+1) ≃L[ℝ] Space (l+1))
    (f : Space ((l+1)+k) → ℝ) (x : Space ((l+1)+k)) : Space (l+1) :=
  Fin.snoc (fun j => affinePacketInput k 0 b A.symm x (Fin.castAdd k j.castSucc)) (f x)

/-- The derivative of the back reading is bounded by the fixed
linear affine part and the normalized scalar's derivative. -/
theorem orderOneBack_derivative {l k : ℕ} (b : Space (l+1)) (A : Space (l+1) ≃L[ℝ] Space (l+1))
    (f : Space ((l+1)+k) → ℝ) (x : Space ((l+1)+k)) (df : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (orderOneBack b A f) x ∧
      ‖fderiv ℝ (orderOneBack b A f) x‖ ≤ ‖ordinaryBlockLinear k A.symm.toContinuousLinearMap‖ + ‖fderiv ℝ f x‖ := by
  let B := ordinaryBlockLinear k A.symm.toContinuousLinearMap
  let d := fderiv ℝ f x
  let D : Space ((l+1)+k) →L[ℝ] Space (l+1) :=
    ContinuousLinearMap.pi (fun j => Fin.lastCases d (fun i => (ContinuousLinearMap.proj (Fin.castAdd k i.castSucc)).comp B) j)
  have affine : HasFDerivAt (affinePacketInput k 0 b A.symm) B x := by
    change HasFDerivAt (fun y => Fin.append ((0 : Space (l+1))-A.symm b) 0 + B y) B x
    exact B.hasFDerivAt.const_add _
  have has : HasFDerivAt (orderOneBack b A f) D x := by
    apply hasFDerivAt_pi.mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [orderOneBack,Fin.snoc_last,D,Fin.lastCases_last,ContinuousLinearMap.proj_pi] using df.hasFDerivAt
    · have h := (ContinuousLinearMap.proj (Fin.castAdd k j.castSucc)).hasFDerivAt.comp x affine
      change HasFDerivAt (fun y => affinePacketInput k 0 b A.symm y (Fin.castAdd k j.castSucc))
        ((ContinuousLinearMap.proj (Fin.castAdd k j.castSucc)).comp B) x at h
      simpa only [orderOneBack,Fin.snoc_castSucc,D,Fin.lastCases_castSucc,ContinuousLinearMap.proj_pi] using h
  refine ⟨has.differentiableAt,?_⟩
  rw [has.fderiv]
  change ‖D‖ ≤ ‖B‖ + ‖d‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [D,ContinuousLinearMap.pi_apply,Fin.lastCases_last]
    exact (d.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  · simp only [D,ContinuousLinearMap.pi_apply,Fin.lastCases_castSucc,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    exact (norm_le_pi_norm _ _).trans ((B.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)))

namespace StageHistory

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space (l+1)}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) c} {B : PacketRegimeWitness (Y 0).core}

/-- For a computed positive normalized scalar the back reading has
a common first derivative bound on a tail of the physical anchors. -/
theorem order_one_back_bound (H : StageHistory source Y B)
    (L : Space (l+1) ≃L[ℝ] Space (l+1)) (f : PacketFormula (d+1) (l+1) M K)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ (orderOneBack c L (H.value f)) (B.point a) ∧
      ‖fderiv ℝ (orderOneBack c L (H.value f)) (B.point a)‖ ≤ C := by
  obtain ⟨C,hC,deriv⟩ := H.first_derivative_bounded f ok pos
  have result := H.packet_result _ (Option.some_get ok).symm
  refine ⟨‖ordinaryBlockLinear K L.symm.toContinuousLinearMap‖ + C,by positivity,?_⟩
  filter_upwards [PacketFormula.result_tail Y B result,deriv] with a ha hd
  have diff := (H.analytic_on_room f ok _ ha).differentiableAt
  obtain ⟨back,paid⟩ := orderOneBack_derivative c L (H.value f) (B.point a) diff
  exact ⟨back,paid.trans (add_le_add_right hd _)⟩

#print axioms order_one_back_bound

end StageHistory
end Hilbert16.CleanRoom
