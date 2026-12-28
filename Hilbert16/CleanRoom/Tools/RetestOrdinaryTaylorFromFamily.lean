import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestAngularVerticalCover
import Hilbert16.FlagPaths.TaylorPoly
/-! # Ordinary value Taylor control on the complete original family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Integrating the actual differentiated ordinary Taylor comparison
through the original angular bands gives the value Taylor comparison
on these same tests. The family's real jet bounds already provide the
rest of the ordinary Taylor control whenever the fixed order is paid. -/
theorem ControlledPacketTests.ordinaryTaylorControl_of_paid_order
    (A : ControlledPacketTests F b R ι) (M : ℕ) (positive : 0 < M)
    (jet : M ≤ R.jetOrder) (taylor : M ≤ R.taylorOrder) :
    Nonempty (OrdinaryTaylorControl A M) := by
  obtain ⟨K,hK,vertical⟩ := A.ordinary_derivative_taylor
  let C := max K A.commonBound
  refine ⟨⟨C,A.commonBound_positive.trans_le (le_max_right _ _),A.smallJets,?_,?_,?_⟩⟩
  · intro i j a ha u hu forward
    exact (A.ordinary_jet_bound i j a (ha.trans jet) u hu forward).trans (le_max_right _ _)
  · intro L i j a ha hM u hu forward window
    exact A.positive_jet_small L i j a ha (hM.trans jet) u hu forward window
  · intro i sign band j u v inside forward
    let T := A.test i
    let ref := fun w : ℝ => ((T.ordinary.real_reference w j : ℝ) : ℂ)
    let f := fun t : ℝ => T.ordinary.value ((u : ℂ)+Complex.I*t) j
    let g := realTaylor M ref u
    let h := fun t => f t-g t
    have cover (t : ℝ) (ht : t ∈ uIcc 0 v) :
        ∃ l : Fin m, (u : ℂ)+Complex.I*t ∈ (T.geometry.room sign l).domain :=
      T.geometry.verticalCover sign band u v inside t ht
    have ordinary (t : ℝ) (ht : t ∈ uIcc 0 v) :
        (u : ℂ)+Complex.I*t ∈ T.ordinary.domain := by
      obtain ⟨l,hl⟩ := cover t ht
      exact (T.room_ordinary_range hl).1
    have real : (u : ℂ) ∈ T.ordinary.domain := by
      simpa using ordinary 0 left_mem_uIcc
    have hzero : h 0 = 0 := by
      have nzero := congrFun (T.ordinary.real_agreement u real) j
      dsimp [h,f,g,ref]
      rw [Hilbert16.FlagPaths.realTaylor_zero]
      simpa using sub_eq_zero.mpr nzero
    have fm (t : ℝ) (ht : t ∈ uIcc 0 v) : DifferentiableAt ℝ f t := by
      have analytic := (T.ordinary.holomorphic _ (ordinary t ht)).restrictScalars (𝕜 := ℝ)
      have analyticCoordinate := ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℝ] ℂ).analyticAt _).comp analytic
      let line := fun s : ℝ => (u : ℂ)+Complex.I*(s : ℂ)
      have dline : DifferentiableAt ℝ line t := by
        unfold line
        fun_prop
      change DifferentiableAt ℝ (((ContinuousLinearMap.proj j : ComplexSpace n →L[ℝ] ℂ) ∘ T.ordinary.value) ∘ line) t
      exact analyticCoordinate.differentiableAt.comp t dline
    have gm (t : ℝ) : DifferentiableAt ℝ g t := by
      unfold g realTaylor
      fun_prop
    have diff (t : ℝ) (ht : t ∈ uIcc 0 v) : DifferentiableAt ℝ h t := (fm t ht).sub (gm t)
    have derivative (t : ℝ) (ht : t ∈ uIcc 0 v) : ‖deriv h t‖ ≤ K*|v|^M := by
      obtain ⟨l,hl⟩ := cover t ht
      have comparison := (vertical i sign l j u t hl).2 M 1
        (taylor.trans (le_max_right _ _)) le_rfl positive
      rw [show deriv h t = deriv f t-deriv g t from deriv_sub (fm t ht) (gm t)]
      have bound : ‖deriv f t-deriv g t‖ ≤ K*|t|^M := by
        simpa [f,g,ref,realJet] using comparison
      have absLe : |t| ≤ |v| := by
        rcases mem_uIcc.mp ht with ht | ht
        · rw [abs_of_nonneg ht.1,abs_of_nonneg (ht.1.trans ht.2)]
          exact ht.2
        · rw [abs_of_nonpos ht.2,abs_of_nonpos (ht.1.trans ht.2)]
          linarith [ht.1]
      exact bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) absLe _) hK)
    have main := Convex.norm_image_sub_le_of_norm_deriv_le diff derivative (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    calc
      ‖h v‖ ≤ K*|v|^M*|v| := by simpa [hzero,Real.norm_eq_abs] using main
      _ = K*|v|^(M+1) := by rw [pow_succ]; ring
      _ ≤ C*|v|^(M+1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg _) _)

#print axioms ControlledPacketTests.ordinaryTaylorControl_of_paid_order

end Hilbert16.Blueprint
