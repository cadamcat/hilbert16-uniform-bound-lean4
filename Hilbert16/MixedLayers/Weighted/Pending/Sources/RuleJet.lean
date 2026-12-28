import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RealProjection
import Hilbert16.MixedLayers.Weighted.Pending.Sources.RuleRational
import Hilbert16.MixedLayers.Weighted.RawDefs
/-! # Uniform jet bounds for the auxiliary coordinate cutoffs -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {d : ℕ}

private theorem coordinateRule_fderiv (c : Fin d) (x : ComplexSpace d) :
    fderiv ℝ (coordinateRule c) x = Complex.ofRealCLM.comp
      (((1 / (1 + (x c).re ^ 2)) / Real.pi) •
        (Complex.reCLM.comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) c).restrictScalars ℝ))) := by
  let L : ComplexSpace d →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) c).restrictScalars ℝ)
  have hinner : HasFDerivAt (fun y : ComplexSpace d => (y c).re) L x := L.hasFDerivAt
  have houter : HasDerivAt (fun r : ℝ => 1 / 2 + Real.arctan r / Real.pi)
      ((1 / (1 + (x c).re ^ 2)) / Real.pi) (x c).re := by
    convert ((Real.hasDerivAt_arctan (x c).re).div_const Real.pi).const_add (1 / 2) using 1 <;> ring
  have hreal := houter.comp_hasFDerivAt x hinner
  have hcomplex := Complex.ofRealCLM.hasFDerivAt.comp x hreal
  exact hcomplex.fderiv

theorem coordinateRule_oneJet (c j : Fin d) (im : Bool) :
    complexIndependentJet [(j, im)] (coordinateRule c) =
      if j = c ∧ im = false then fun x => ruleRational c (realProjection x) else fun _ => 0 := by
  classical
  funext x
  change fderiv ℝ (coordinateRule c) x (Pi.single j (if im then Complex.I else 1)) = _
  rw [coordinateRule_fderiv]
  cases im <;> by_cases h : j = c
  all_goals simp [h, ruleRational, realProjection_apply, div_eq_mul_inv,
    Pi.single_apply, mul_comm, mul_left_comm]

theorem coordinateRule_norm_le_one (c : Fin d) (x : ComplexSpace d) :
    ‖coordinateRule c x‖ ≤ 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan (x c).re
  have h2 := Real.arctan_lt_pi_div_two (x c).re
  have hπ := Real.pi_pos
  have hlo : -(1 / 2 : ℝ) < Real.arctan (x c).re / Real.pi := by
    rw [lt_div_iff₀ hπ]
    linarith
  have hhi : Real.arctan (x c).re / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hπ]
    linarith
  simp only [coordinateRule, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

/-- All jets up to a fixed order of any chosen auxiliary coordinate rule are globally bounded. -/
theorem coordinateRule_jet_bound (c : Fin d) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ wd : List (ComplexDerivativeSlot d), wd.length ≤ N →
      ∀ x : ComplexSpace d, ‖complexIndependentJet wd (coordinateRule c) x‖ ≤ B := by
  classical
  obtain ⟨B, hB, hbound⟩ := ruleRational_jet_bound c N
  refine ⟨max 1 B, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro wd
  induction wd using List.reverseRecOn with
  | nil =>
    intro _ x
    exact (coordinateRule_norm_le_one c x).trans (le_max_left _ _)
  | append_singleton wd slot ih =>
    intro hwd x
    obtain ⟨j, im⟩ := slot
    have hlen : wd.length ≤ N := by
      simp only [List.length_append, List.length_singleton] at hwd
      omega
    rw [jet_append, coordinateRule_oneJet]
    split_ifs with h
    · exact (hbound wd hlen x).trans (le_max_right _ _)
    · rw [jet_zero]
      simp only [norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
