import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Analytic dependence of slice jets on parameters
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def jetSliceJointJet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {n : ℕ} (word : List (Fin n)) (F : ComplexSpace n × W → ℂ) :
    ComplexSpace n × W → ℂ :=
  match word with
  | [] => F
  | i :: rest => fun z => fderiv ℂ (jetSliceJointJet rest F) z (Pi.single i 1, 0)

private theorem jetSliceJointJet_analytic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (jetSliceJointJet word F) O := by
  intro word
  induction word with
  | nil => exact hF
  | cons i rest ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem jetSlice_eq_joint {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {n : ℕ}
    {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (word : List (Fin n)) (X : ComplexSpace n) (w : W), (X, w) ∈ O →
      complexProfileJet word (fun Y => F (Y, w)) X = jetSliceJointJet word F (X, w) := by
  intro word
  induction word with
  | nil => intro X w hXw; rfl
  | cons i rest ih =>
      intro X w hXw
      let V : Set (ComplexSpace n) := {Y | (Y, w) ∈ O}
      have hV : IsOpen V := by
        change IsOpen ((fun Y : ComplexSpace n => (Y, w)) ⁻¹' O)
        exact hO.preimage (continuous_id.prodMk continuous_const)
      have hXV : X ∈ V := hXw
      have hfun : EqOn
          (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y)
          (fun Y => jetSliceJointJet rest F (Y, w)) V := by
        intro Y hY
        exact ih Y w hY
      have hderivEq :
          fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X =
            fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X := by
        calc
          _ = fderivWithin ℂ
              (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) V X :=
            (fderivWithin_of_isOpen hV hXV).symm
          _ = fderivWithin ℂ (fun Y => jetSliceJointJet rest F (Y, w)) V X :=
            fderivWithin_congr hfun (ih X w hXw)
          _ = _ := fderivWithin_of_isOpen hV hXV
      have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet rest F) O :=
        jetSliceJointJet_analytic hO hF rest
      have hJointDiff : DifferentiableAt ℂ (jetSliceJointJet rest F) (X, w) :=
        (hJoint (X, w) hXw).differentiableAt
      have hmapDiff : DifferentiableAt ℂ (fun Y : ComplexSpace n => (Y, w)) X :=
        (hasFDerivAt_prodMk_left X w).differentiableAt
      have hmapFDeriv : fderiv ℂ (fun Y : ComplexSpace n => (Y, w)) X =
          ContinuousLinearMap.inl ℂ (ComplexSpace n) W :=
        (hasFDerivAt_prodMk_left X w).fderiv
      calc
        complexProfileJet (i :: rest) (fun Y => F (Y, w)) X =
            fderiv ℂ (fun Y => complexProfileJet rest (fun Y' => F (Y', w)) Y) X
              (Pi.single i 1) := rfl
        _ = fderiv ℂ (fun Y => jetSliceJointJet rest F (Y, w)) X
              (Pi.single i 1) := by
          exact congrArg (fun D => D (Pi.single i 1)) hderivEq
        _ = fderiv ℂ (jetSliceJointJet rest F) (X, w) (Pi.single i 1, 0) := by
          change fderiv ℂ (jetSliceJointJet rest F ∘
            (fun Y : ComplexSpace n => (Y, w))) X (Pi.single i 1) = _
          rw [fderiv_comp X hJointDiff hmapDiff, hmapFDeriv]
          simp [ContinuousLinearMap.comp_apply]

/- Proof sketch. Define the joint jet `G : List (Fin n) → ComplexSpace n × W → ℂ`, `G [] = F`, `G (i :: w) z = fderiv ℂ (G w) z (Pi.single i 1, 0)`; it is analytic on `O` by induction (`AnalyticOnNhd.fderiv`, composition with the continuous linear evaluation). For `(X, w) ∈ O` show `complexProfileJet word (fun X => F (X, w)) X = G word (X, w)` by induction on `word`: the slice `X ↦ G w (X, w)` has derivative `fderiv ℂ (G w) (X, w) ∘ inl` (`HasFDerivAt.comp` with the affine embedding `X ↦ (X, w)`), and the slice functions agree on the open slice `{X | (X, w) ∈ O}` (use `Filter.EventuallyEq.fderiv_eq`). Then `w ↦ G word (X₀, w)` is analytic on `{w | (X₀, w) ∈ O}` (composition with `w ↦ (X₀, w)`). -/
/-- Jets in the first variables of a jointly analytic function, at a fixed point, depend analytically on the remaining parameters. -/
theorem analyticOnNhd_jet_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {n : ℕ} {F : ComplexSpace n × W → ℂ} {O : Set (ComplexSpace n × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (word : List (Fin n)) (X₀ : ComplexSpace n) :
    AnalyticOnNhd ℂ (fun w => complexProfileJet word (fun X => F (X, w)) X₀) {w | (X₀, w) ∈ O} := by
  let A : Set W := {w | (X₀, w) ∈ O}
  have hA : IsOpen A := by
    change IsOpen ((fun w : W => (X₀, w)) ⁻¹' O)
    exact hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (jetSliceJointJet word F) O :=
    jetSliceJointJet_analytic hO hF word
  have hpair : AnalyticOnNhd ℂ (fun w : W => (X₀, w)) A := by
    intro w hw
    exact analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => jetSliceJointJet word F (X₀, w)) A := by
    exact hJoint.comp hpair (by intro w hw; exact hw)
  have hEq : A.EqOn (fun w => jetSliceJointJet word F (X₀, w))
      (fun w => complexProfileJet word (fun X => F (X, w)) X₀) := by
    intro w hw
    exact (jetSlice_eq_joint hO hF word X₀ w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

end Hilbert16.OneRateLayers
