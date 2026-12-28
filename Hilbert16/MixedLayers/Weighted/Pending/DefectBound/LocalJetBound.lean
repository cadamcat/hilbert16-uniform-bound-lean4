import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Defects of a holomorphic value with two smooth corrections -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem jet_eqOn {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hfg : EqOn f g U)
    (w : List (ComplexDerivativeSlot d)) :
    EqOn (complexIndependentJet w f) (complexIndependentJet w g) U := by
  induction w with
  | nil => exact hfg
  | cons s w ih =>
    intro x hx
    simp only [complexIndependentJet]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

theorem jet_smooth {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (w : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet w f) U := by
  induction w with
  | nil => exact hf
  | cons s w ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem jet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (w : List (ComplexDerivativeSlot d)) :
    EqOn (complexIndependentJet w (fun y => f y + g y))
      (fun y => complexIndependentJet w f y + complexIndependentJet w g y) U := by
  induction w with
  | nil => intro x hx; rfl
  | cons s w ih =>
    intro x hx
    simp only [complexIndependentJet]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
    rw [fderiv_fun_add
      (((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((jet_smooth hU hg w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl

theorem jet_sub {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (w : List (ComplexDerivativeSlot d)) :
    EqOn (complexIndependentJet w (fun y => f y - g y))
      (fun y => complexIndependentJet w f y - complexIndependentJet w g y) U := by
  induction w with
  | nil => intro x hx; rfl
  | cons s w ih =>
    intro x hx
    simp only [complexIndependentJet]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
    rw [fderiv_fun_sub
      (((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((jet_smooth hU hg w).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl

def correctionProductConstant {d : ℕ} (w : List (ComplexDerivativeSlot d)) (i : Fin d) : ℝ :=
  max (Classical.choose (MixedWeightedChart.jet_mul_bound (n := d) (k := 0) ((i, true) :: w)))
    (Classical.choose (MixedWeightedChart.jet_mul_bound (n := d) (k := 0) ((i, false) :: w)))

theorem correctionProductConstant_nonneg {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) (i : Fin d) : 0 ≤ correctionProductConstant w i :=
  ((Classical.choose_spec (MixedWeightedChart.jet_mul_bound (n := d) (k := 0)
    ((i, true) :: w))).1).trans (le_max_left _ _)

/-- A holomorphic summand contributes no defect. The two smooth correction products
are controlled by jets one order above the requested word. -/
theorem correction_defect_bound {d : ℕ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) {x : ComplexSpace d} (hx : x ∈ U)
    (f f₀ g₁ g₂ d₁ d₂ : ComplexSpace d → ℂ)
    (hf : EqOn f (fun y => f₀ y + g₁ y * d₁ y + g₂ y * d₂ y) U)
    (hf₀ : AnalyticOnNhd ℂ f₀ U)
    (hg₁ : ContDiffOn ℝ (⊤ : ℕ∞) g₁ U)
    (hg₂ : ContDiffOn ℝ (⊤ : ℕ∞) g₂ U)
    (hd₁ : ContDiffOn ℝ (⊤ : ℕ∞) d₁ U)
    (hd₂ : ContDiffOn ℝ (⊤ : ℕ∞) d₂ U)
    (w : List (ComplexDerivativeSlot d)) (i : Fin d) (Mw Md : ℝ)
    (hMw : 0 ≤ Mw) (hMd : 0 ≤ Md)
    (hgw₁ : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v g₁ x‖ ≤ Mw)
    (hgw₂ : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v g₂ x‖ ≤ Mw)
    (hdw₁ : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v d₁ x‖ ≤ Md)
    (hdw₂ : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v d₂ x‖ ≤ 2 * Md) :
    ‖inputDefect i (complexIndependentJet w f) x‖ ≤
      6 * correctionProductConstant w i * Mw * Md := by
  let c₁ := fun y => g₁ y * d₁ y
  let c₂ := fun y => g₂ y * d₂ y
  have hc₁ : ContDiffOn ℝ (⊤ : ℕ∞) c₁ U := hg₁.mul hd₁
  have hc₂ : ContDiffOn ℝ (⊤ : ℕ∞) c₂ U := hg₂.mul hd₂
  have hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) f₀ U :=
    (hf₀.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hjet (v : List (ComplexDerivativeSlot d)) :
      complexIndependentJet v f x = complexIndependentJet v f₀ x +
        complexIndependentJet v c₁ x + complexIndependentJet v c₂ x := by
    calc
      complexIndependentJet v f x =
          complexIndependentJet v (fun y => f₀ y + c₁ y + c₂ y) x := jet_eqOn hU hf v hx
      _ = complexIndependentJet v (fun y => f₀ y + c₁ y) x +
          complexIndependentJet v c₂ x := jet_add hU (hs₀.add hc₁) hc₂ v hx
      _ = _ := congrArg (fun q : ℂ => q + complexIndependentJet v c₂ x)
        (jet_add hU hs₀ hc₁ v hx)
  have hzero := Hilbert16.PacketCalculus.analyticAt_inputDefect_zero
    (Hilbert16.PacketCalculus.analyticOnNhd_complexIndependentJet hU hf₀ w x hx) i
  have heq : inputDefect i (complexIndependentJet w f) x =
      (complexIndependentJet ((i, true) :: w) c₁ x -
        Complex.I * complexIndependentJet ((i, false) :: w) c₁ x) +
      (complexIndependentJet ((i, true) :: w) c₂ x -
        Complex.I * complexIndependentJet ((i, false) :: w) c₂ x) := by
    change complexIndependentJet ((i, true) :: w) f x -
      Complex.I * complexIndependentJet ((i, false) :: w) f x = _
    rw [hjet, hjet]
    change complexIndependentJet ((i, true) :: w) f₀ x -
      Complex.I * complexIndependentJet ((i, false) :: w) f₀ x = 0 at hzero
    linear_combination hzero
  have hprod (im : Bool) (g h : ComplexSpace d → ℂ) (M : ℝ) (hM : 0 ≤ M)
      (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
      (hgB : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
        ‖complexIndependentJet v g x‖ ≤ Mw)
      (hhB : ∀ v : List (ComplexDerivativeSlot d), v.length ≤ w.length + 1 →
        ‖complexIndependentJet v h x‖ ≤ M) :
      ‖complexIndependentJet ((i, im) :: w) (fun y => g y * h y) x‖ ≤
        correctionProductConstant w i * Mw * M := by
    let B := Classical.choose (MixedWeightedChart.jet_mul_bound (n := d) (k := 0) ((i, im) :: w))
    have hb := (Classical.choose_spec
      (MixedWeightedChart.jet_mul_bound (n := d) (k := 0) ((i, im) :: w))).2
    have hraw := hb g h x U Mw M hU hx hg hh
      (fun v hv => hgB v (by simpa using hv)) (fun v hv => hhB v (by simpa using hv))
    have hB : B ≤ correctionProductConstant w i := by
      cases im
      · exact le_max_right _ _
      · exact le_max_left _ _
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB hMw) hM)
  rw [heq]
  have h₁t := hprod true g₁ d₁ Md hMd hg₁ hd₁ hgw₁ hdw₁
  have h₁f := hprod false g₁ d₁ Md hMd hg₁ hd₁ hgw₁ hdw₁
  have h₂t := hprod true g₂ d₂ (2 * Md) (by positivity) hg₂ hd₂ hgw₂ hdw₂
  have h₂f := hprod false g₂ d₂ (2 * Md) (by positivity) hg₂ hd₂ hgw₂ hdw₂
  have hi₁ : ‖Complex.I * complexIndependentJet ((i, false) :: w) c₁ x‖ =
      ‖complexIndependentJet ((i, false) :: w) c₁ x‖ := by simp [norm_mul]
  have hi₂ : ‖Complex.I * complexIndependentJet ((i, false) :: w) c₂ x‖ =
      ‖complexIndependentJet ((i, false) :: w) c₂ x‖ := by simp [norm_mul]
  have hsum := norm_add_le
    (complexIndependentJet ((i, true) :: w) c₁ x -
      Complex.I * complexIndependentJet ((i, false) :: w) c₁ x)
    (complexIndependentJet ((i, true) :: w) c₂ x -
      Complex.I * complexIndependentJet ((i, false) :: w) c₂ x)
  have hs₁ := norm_sub_le (complexIndependentJet ((i, true) :: w) c₁ x)
    (Complex.I * complexIndependentJet ((i, false) :: w) c₁ x)
  have hs₂ := norm_sub_le (complexIndependentJet ((i, true) :: w) c₂ x)
    (Complex.I * complexIndependentJet ((i, false) :: w) c₂ x)
  rw [hi₁] at hs₁
  rw [hi₂] at hs₂
  nlinarith

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
