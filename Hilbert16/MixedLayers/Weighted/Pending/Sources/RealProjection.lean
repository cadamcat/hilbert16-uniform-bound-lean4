import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
/-! # Independent jets after taking real coordinates -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Hilbert16.Blueprint Hilbert16.ExactZeroCharts

variable {d : ℕ}

def realProjection : ComplexSpace d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    (Complex.reCLM.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).restrictScalars ℝ))

theorem realProjection_apply (x : ComplexSpace d) (i : Fin d) :
    realProjection x i = ((x i).re : ℂ) := rfl

theorem realProjection_slot (j : Fin d) (im : Bool) :
    realProjection (Pi.single j (if im then Complex.I else (1 : ℂ))) =
      if im then 0 else Pi.single j (1 : ℂ) := by
  cases im <;> ext i <;> by_cases h : j = i
  all_goals simp [realProjection_apply, Pi.single_apply, h, eq_comm]

/-- An imaginary slot annihilates a function of real coordinates. All real slots agree with
the independent jets of its analytic extension at the real projection. -/
theorem jet_realProjection {g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hg : AnalyticOnNhd ℂ g U)
    (hin : ∀ x, realProjection x ∈ U) (wd : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet wd (fun y => g (realProjection y)) x =
      if (∀ s ∈ wd, s.2 = false) then complexIndependentJet wd g (realProjection x) else 0 := by
  classical
  induction wd generalizing x with
  | nil => simp [complexIndependentJet]
  | cons slot wd ih =>
    by_cases hwd : ∀ s ∈ wd, s.2 = false
    · have heq : complexIndependentJet wd (fun y => g (realProjection y)) =
          fun y => complexIndependentJet wd g (realProjection y) := by
        funext y
        rw [ih y, if_pos hwd]
      have hana := (analyticOnNhd_complexIndependentJet hU hg wd) (realProjection x) (hin x)
      have hdiff : DifferentiableAt ℝ (complexIndependentJet wd g) (realProjection x) :=
        (hana.differentiableAt.hasFDerivAt.restrictScalars ℝ).differentiableAt
      obtain ⟨j, im⟩ := slot
      change fderiv ℝ (complexIndependentJet wd (fun y => g (realProjection y))) x
        (Pi.single j (if im then Complex.I else 1)) = _
      rw [heq]
      change fderiv ℝ (complexIndependentJet wd g ∘ (realProjection : ComplexSpace d → ComplexSpace d)) x
        (Pi.single j (if im then Complex.I else 1)) = _
      rw [fderiv_comp x hdiff realProjection.differentiableAt,
        ContinuousLinearMap.comp_apply, realProjection.fderiv, realProjection_slot]
      cases im with
      | false =>
        have hall : ∀ s ∈ ((j, false) :: wd), s.2 = false := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · rfl
          · exact hwd s hs
        simp only [Bool.false_eq_true, ↓reduceIte, complexIndependentJet]
        rw [if_pos hall]
      | true =>
        have hnot : ¬ ∀ s ∈ ((j, true) :: wd), s.2 = false := by
          intro h
          have h' := h (j, true) List.mem_cons_self
          contradiction
        simp only [↓reduceIte, if_neg hnot, map_zero]
    · have heq : complexIndependentJet wd (fun y => g (realProjection y)) = fun _ => (0 : ℂ) := by
        funext y
        rw [ih y, if_neg hwd]
      have hnot : ¬ ∀ s ∈ (slot :: wd), s.2 = false :=
        fun h => hwd (fun s hs => h s (List.mem_cons_of_mem slot hs))
      simp only [complexIndependentJet, heq, fderiv_const_apply, if_neg hnot,
        ContinuousLinearMap.zero_apply]

theorem jet_append (u v : List (ComplexDerivativeSlot d)) (f : ComplexSpace d → ℂ) :
    complexIndependentJet (u ++ v) f = complexIndependentJet u (complexIndependentJet v f) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    simp only [List.cons_append, complexIndependentJet, ih]

theorem jet_zero (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction wd with
  | nil => rfl
  | cons s wd ih =>
    simp only [complexIndependentJet, ih, fderiv_const_apply, ContinuousLinearMap.zero_apply]

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
