import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedMargins
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# The damped mixed admitted domain, its margins and its field

The damped mixed certificate admits every pair of positive clocks: the
slope bound of the undamped domain is absent. The damped domain is the union
over all slope bounds of the undamped domains, hence open, and its margins
are the undamped ones with the slope margin replaced by `1`. The damped
field is `-W z` plus the undamped mixed field.
Source: 08-mixed.tex:3-65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

section Domain

variable (S : MixedSpec) (amp inRad pSlack : ℝ)

/-- The damped admitted set: some slope bound admits the point. -/
def dampedMixedDomain : Set (MixedPoint S) :=
  ⋃ m : ℝ, undampedMixedDomain S amp inRad pSlack m

theorem dampedMixedDomain_open : IsOpen (dampedMixedDomain S amp inRad pSlack) :=
  isOpen_iUnion fun m => undampedMixedDomain_open S amp inRad pSlack m

/-- The damped margin vector: the slope margin is replaced by `1`. -/
def dampedMarginVec (x : MixedPoint S) : Space (mixedMarginCount S) :=
  Fin.append
    ![mixedLength S.left.count S.right.count S.ordinaryDimension x,
      mixedSlope S.left.count S.right.count S.ordinaryDimension x, 1]
    (fun i => mixedMarginVec S amp inRad pSlack 0 x (Fin.natAdd 3 i))

theorem mixedMarginVec_tail (m : ℝ) (x : MixedPoint S) (i) :
    mixedMarginVec S amp inRad pSlack m x (Fin.natAdd 3 i) =
      mixedMarginVec S amp inRad pSlack 0 x (Fin.natAdd 3 i) := by
  simp only [mixedMarginVec, Fin.append_right]

theorem dampedMargin_mem_iff (hamp : 0 < amp) (hinRad : 0 < inRad) (hpSlack : 0 < pSlack)
    (x : MixedPoint S) :
    x ∈ dampedMixedDomain S amp inRad pSlack ↔ ∀ j, 0 < dampedMarginVec S amp inRad pSlack x j := by
  constructor
  · rintro hx j
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    have hall := (mixedMargin_mem_iff S amp inRad pSlack m hamp hinRad hpSlack x).mp hm
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · fin_cases i
      · have h := hall (Fin.castAdd _ 0)
        simpa [dampedMarginVec, mixedMarginVec] using h
      · have h := hall (Fin.castAdd _ 1)
        simpa [dampedMarginVec, mixedMarginVec] using h
      · simp [dampedMarginVec]
    · have h := hall (Fin.natAdd 3 i)
      rw [mixedMarginVec_tail] at h
      simpa only [dampedMarginVec, Fin.append_right] using h
  · intro h
    have hL : 0 < mixedLength S.left.count S.right.count S.ordinaryDimension x := by
      have h0 := h (Fin.castAdd _ 0)
      simpa [dampedMarginVec] using h0
    set m := mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x + 1 with hmdef
    refine mem_iUnion.mpr ⟨m, (mixedMargin_mem_iff S amp inRad pSlack m hamp hinRad hpSlack x).mpr ?_⟩
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · fin_cases i
      · simpa [mixedMarginVec] using hL
      · have h1 := h (Fin.castAdd _ 1)
        simpa [dampedMarginVec, mixedMarginVec] using h1
      · simp only [mixedMarginVec, Fin.append_left]
        simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        rw [hmdef, add_mul, div_mul_cancel₀ _ hL.ne']
        linarith
    · rw [mixedMarginVec_tail]
      have h1 := h (Fin.natAdd 3 i)
      simpa only [dampedMarginVec, Fin.append_right] using h1

theorem dampedMargin_analytic_univ (j : Fin (mixedMarginCount S)) :
    AnalyticOnNhd ℝ (fun x : MixedPoint S => dampedMarginVec S amp inRad pSlack x j) univ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    · simp only [dampedMarginVec]
      simpa using (mixedLength_analytic _ _ _).mono (subset_univ _)
    · simp only [dampedMarginVec]
      simpa using (mixedSlope_analytic _ _ _).mono (subset_univ _)
    · simp only [dampedMarginVec]
      simpa using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : MixedPoint S => (1 : ℝ)) univ)
  · simp only [dampedMarginVec, Fin.append_right]
    exact mixedMargin_analytic_univ S amp inRad pSlack 0 (Fin.natAdd 3 i)

theorem dampedMargin_complete (hamp : 0 < amp) (hinRad : 0 < inRad) (hpSlack : 0 < pSlack)
    (p : ℕ → MixedPoint S) (b : MixedPoint S) (hlim : Filter.Tendsto p Filter.atTop (nhds b))
    (hmargin : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ dampedMarginVec S amp inRad pSlack (p k) j) :
    b ∈ dampedMixedDomain S amp inRad pSlack := by
  apply (dampedMargin_mem_iff S amp inRad pSlack hamp hinRad hpSlack b).mpr
  intro j
  obtain ⟨c, hc, hbound⟩ := hmargin j
  have hcont : Continuous (fun y => dampedMarginVec S amp inRad pSlack y j) :=
    continuousOn_univ.mp (dampedMargin_analytic_univ S amp inRad pSlack j).continuousOn
  exact hc.trans_le (ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Filter.Eventually.of_forall hbound))

/-- The admitted conditions in rate form. -/
theorem dampedMixedDomain_facts (x : MixedPoint S)
    (hx : x ∈ dampedMixedDomain S amp inRad pSlack) :
    0 < mixedLength S.left.count S.right.count S.ordinaryDimension x ∧
    (∀ j, 0 < S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j, 0 < S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
      mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j ∈ S.left.fast, S.fastLower / 2 <
      S.left.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    (∀ j ∈ S.right.fast, S.fastLower / 2 <
      S.right.rate (mixedSlope S.left.count S.right.count S.ordinaryDimension x /
        mixedLength S.left.count S.right.count S.ordinaryDimension x) j) ∧
    ‖mixedLeft S.left.count S.right.count S.ordinaryDimension x‖ < amp ∧
    ‖mixedRight S.left.count S.right.count S.ordinaryDimension x‖ < amp ∧
    |mixedInput S.left.count S.right.count S.ordinaryDimension x - S.stateCenter| < inRad ∧
    ‖mixedParam S.left.count S.right.count S.ordinaryDimension x - S.parameterCenter‖ <
      pSlack := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact undampedMixedDomain_facts S amp inRad pSlack m x hm

theorem dampedMixedDomain_slope (x : MixedPoint S)
    (hx : x ∈ dampedMixedDomain S amp inRad pSlack) :
    0 < mixedSlope S.left.count S.right.count S.ordinaryDimension x := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact hm.2.1

/-- The damped state domain. -/
def dampedStateDomain : Set (MixedPoint S × ℝ × ℝ) :=
  ⋃ m : ℝ, mixedStateDomain S amp inRad pSlack m

theorem dampedStateDomain_open : IsOpen (dampedStateDomain S amp inRad pSlack) :=
  isOpen_iUnion fun m => mixedStateDomain_open S amp inRad pSlack m

theorem dampedStateDomain_mem (hampS : amp < S.profileRadius) (x : MixedPoint S)
    (hx : x ∈ dampedMixedDomain S amp inRad pSlack)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ) (hw : |w - S.stateCenter| < S.stateRadius) :
    (x, s, w) ∈ dampedStateDomain S amp inRad pSlack := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨m, mixedStateDomain_mem S amp inRad pSlack m hampS x hm s hs w hw⟩

/-- The damped mixed field `-W z + L F`. -/
def dampedField (x : MixedPoint S) (t z : ℝ) : ℝ :=
  -(mixedSlope S.left.count S.right.count S.ordinaryDimension x) * z + mixedField S x t z

theorem dampedField_analytic (hampS : amp < S.profileRadius)
    (hpSlackS : pSlack < S.parameterRadius) :
    AnalyticOnNhd ℝ (fun w : MixedPoint S × ℝ × ℝ => dampedField S w.1 w.2.1 w.2.2)
      (dampedStateDomain S amp inRad pSlack) := by
  intro w hw
  obtain ⟨m, hm⟩ := mem_iUnion.mp hw
  have h1 := mixedField_analytic S amp inRad pSlack m hampS hpSlackS w hm
  have hW : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ =>
      mixedSlope S.left.count S.right.count S.ordinaryDimension w.1) w :=
    ((mixedSlope_analytic _ _ _) w.1 (mem_univ _)).comp analyticAt_fst
  have hz : AnalyticAt ℝ (fun w : MixedPoint S × ℝ × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  exact (hW.neg.mul hz).add h1

end Domain

end Hilbert16.BoxKernels
