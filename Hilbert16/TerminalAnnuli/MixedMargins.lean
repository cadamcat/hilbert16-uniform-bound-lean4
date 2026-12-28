import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedProjections
/-!
# Finite analytic margins for the undamped mixed domain

Squared margins keep every bound analytic: one margin per scalar inequality,
one per rate, and one per coordinate square for the norm bounds. Positivity
of all margins is equivalent to domain membership, and positive-margin limits
stay inside.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

section MixedMargins

variable (S : MixedSpec) (amp inRad pSlack maxSlope : ℝ)

/-- Margin count: three scalars, left/right rates, fast margins, coordinate
squares for the amplitude/state/parameter bounds. Right-nested to match the
append chain. -/
def mixedMarginCount : ℕ :=
  3 + (S.left.count + (S.right.count + (S.left.fast.card +
    (S.right.fast.card + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))))

/-- The margin vector. -/
def mixedMarginVec
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))) :
    Space (mixedMarginCount S) :=
  Fin.append
    ![mixedLength S.left.count S.right.count S.ordinaryDimension x,
      mixedSlope S.left.count S.right.count S.ordinaryDimension x,
      maxSlope * mixedLength S.left.count S.right.count S.ordinaryDimension x -
        mixedSlope S.left.count S.right.count S.ordinaryDimension x]
    (Fin.append
      (fun j => (S.left.intercept j : ℝ) *
        mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (S.left.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension x)
      (Fin.append
        (fun j => (S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x +
          (S.right.slope j : ℝ) *
            mixedSlope S.left.count S.right.count S.ordinaryDimension x)
        (Fin.append
          (fun j => (S.left.intercept ((S.left.fast.orderIsoOfFin rfl j).1) : ℝ) *
            mixedLength S.left.count S.right.count S.ordinaryDimension x +
            (S.left.slope ((S.left.fast.orderIsoOfFin rfl j).1) : ℝ) *
              mixedSlope S.left.count S.right.count S.ordinaryDimension x -
            (S.fastLower / 2) *
              mixedLength S.left.count S.right.count S.ordinaryDimension x)
          (Fin.append
            (fun j => (S.right.intercept ((S.right.fast.orderIsoOfFin rfl j).1) : ℝ) *
              mixedLength S.left.count S.right.count S.ordinaryDimension x +
              (S.right.slope ((S.right.fast.orderIsoOfFin rfl j).1) : ℝ) *
                mixedSlope S.left.count S.right.count S.ordinaryDimension x -
              (S.fastLower / 2) *
                mixedLength S.left.count S.right.count S.ordinaryDimension x)
            (Fin.append
              (fun j => amp ^ 2 -
                (mixedLeft S.left.count S.right.count S.ordinaryDimension x j) ^ 2)
              (Fin.append
                (fun j => amp ^ 2 -
                  (mixedRight S.left.count S.right.count S.ordinaryDimension x j) ^ 2)
                (Fin.append
                  (fun _ : Fin 1 => inRad ^ 2 -
                    (mixedInput S.left.count S.right.count S.ordinaryDimension x -
                      S.stateCenter) ^ 2)
                  (fun k => pSlack ^ 2 -
                    (mixedParam S.left.count S.right.count S.ordinaryDimension x k -
                      S.parameterCenter k) ^ 2))))))))

/-- Scalar margins are analytic. -/
theorem mixedMargin_scalar_analytic (i : Fin 3) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        (![mixedLength S.left.count S.right.count S.ordinaryDimension x,
          mixedSlope S.left.count S.right.count S.ordinaryDimension x,
          maxSlope * mixedLength S.left.count S.right.count S.ordinaryDimension x -
            mixedSlope S.left.count S.right.count S.ordinaryDimension x] : Fin 3 → ℝ) i)
      univ := by
  fin_cases i
  · simp only [Matrix.cons_val_zero]
    exact (mixedLength_analytic _ _ _).mono (subset_univ _)
  · simp only [Matrix.cons_val_one]
    exact (mixedSlope_analytic _ _ _).mono (subset_univ _)
  · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact (analyticOnNhd_const.mul
      ((mixedLength_analytic _ _ _).mono (subset_univ _))).sub
      ((mixedSlope_analytic _ _ _).mono (subset_univ _))

/-- Left rate margins are analytic. -/
theorem mixedMargin_leftRate_analytic (j : Fin S.left.count) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        (S.left.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (S.left.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension x) univ :=
  (analyticOnNhd_const.mul
    ((mixedLength_analytic _ _ _).mono (subset_univ _))).add
    (analyticOnNhd_const.mul
      ((mixedSlope_analytic _ _ _).mono (subset_univ _)))

/-- Right rate margins are analytic. -/
theorem mixedMargin_rightRate_analytic (j : Fin S.right.count) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        (S.right.intercept j : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (S.right.slope j : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension x) univ :=
  (analyticOnNhd_const.mul
    ((mixedLength_analytic _ _ _).mono (subset_univ _))).add
    (analyticOnNhd_const.mul
      ((mixedSlope_analytic _ _ _).mono (subset_univ _)))

#print axioms mixedMargin_scalar_analytic
#print axioms mixedMargin_leftRate_analytic

/-- Fast left margins are analytic. -/
theorem mixedMargin_fastL_analytic (j : Fin S.left.fast.card) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        (S.left.intercept ((S.left.fast.orderIsoOfFin rfl j).1) : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (S.left.slope ((S.left.fast.orderIsoOfFin rfl j).1) : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension x -
        (S.fastLower / 2) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x) univ :=
  (((analyticOnNhd_const.mul (mixedLength_analytic _ _ _)).add
    (analyticOnNhd_const.mul (mixedSlope_analytic _ _ _))).sub
    (analyticOnNhd_const.mul (mixedLength_analytic _ _ _)))

/-- Fast right margins are analytic. -/
theorem mixedMargin_fastR_analytic (j : Fin S.right.fast.card) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        (S.right.intercept ((S.right.fast.orderIsoOfFin rfl j).1) : ℝ) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x +
        (S.right.slope ((S.right.fast.orderIsoOfFin rfl j).1) : ℝ) *
          mixedSlope S.left.count S.right.count S.ordinaryDimension x -
        (S.fastLower / 2) *
          mixedLength S.left.count S.right.count S.ordinaryDimension x) univ :=
  (((analyticOnNhd_const.mul (mixedLength_analytic _ _ _)).add
    (analyticOnNhd_const.mul (mixedSlope_analytic _ _ _))).sub
    (analyticOnNhd_const.mul (mixedLength_analytic _ _ _)))

/-- Left amplitude square margins are analytic. -/
theorem mixedMargin_leftBox_analytic (j : Fin S.left.count) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        amp ^ 2 - (mixedLeft S.left.count S.right.count S.ordinaryDimension x j) ^ 2)
      univ :=
  analyticOnNhd_const.sub ((mixedLeft_coord_analytic _ _ _ j).pow 2)

/-- Right amplitude square margins are analytic. -/
theorem mixedMargin_rightBox_analytic (j : Fin S.right.count) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        amp ^ 2 - (mixedRight S.left.count S.right.count S.ordinaryDimension x j) ^ 2)
      univ :=
  analyticOnNhd_const.sub ((mixedRight_coord_analytic _ _ _ j).pow 2)

/-- Input state square margin is analytic. -/
theorem mixedMargin_inputBox_analytic :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        inRad ^ 2 - (mixedInput S.left.count S.right.count S.ordinaryDimension x -
          S.stateCenter) ^ 2) univ :=
  analyticOnNhd_const.sub
    (((mixedInput_analytic _ _ _).sub analyticOnNhd_const).pow 2)

/-- Parameter square margins are analytic. -/
theorem mixedMargin_paramBox_analytic (k : Fin S.ordinaryDimension) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        pSlack ^ 2 - (mixedParam S.left.count S.right.count S.ordinaryDimension x k -
          S.parameterCenter k) ^ 2) univ :=
  analyticOnNhd_const.sub
    (((mixedParam_coord_analytic _ _ _ k).sub analyticOnNhd_const).pow 2)

/-- Every margin is analytic on the whole space. -/
theorem mixedMargin_analytic_univ (j : Fin (mixedMarginCount S)) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        mixedMarginVec S amp inRad pSlack maxSlope x j) univ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h3 : ∀ i : Fin 3, AnalyticOnNhd ℝ (fun x : Space
        (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
          (![mixedLength S.left.count S.right.count S.ordinaryDimension x,
            mixedSlope S.left.count S.right.count S.ordinaryDimension x,
            maxSlope * mixedLength S.left.count S.right.count S.ordinaryDimension x -
              mixedSlope S.left.count S.right.count S.ordinaryDimension x] :
            Fin 3 → ℝ) i) univ :=
      fun i => mixedMargin_scalar_analytic S maxSlope i
    simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact h3 i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_leftRate_analytic S i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_rightRate_analytic S i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_fastL_analytic S i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_fastR_analytic S i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_leftBox_analytic S amp i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_rightBox_analytic S amp i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_inputBox_analytic S inRad
  · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
    exact mixedMargin_paramBox_analytic S pSlack i

/-- Every margin is analytic on the admitted domain. -/
theorem mixedMargin_analytic (j : Fin (mixedMarginCount S)) :
    AnalyticOnNhd ℝ (fun x : Space
      (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) =>
        mixedMarginVec S amp inRad pSlack maxSlope x j)
      (undampedMixedDomain S amp inRad pSlack maxSlope) :=
  (mixedMargin_analytic_univ S amp inRad pSlack maxSlope j).mono (subset_univ _)

#print axioms mixedMargin_analytic_univ
#print axioms mixedMargin_analytic

/-- Square margins encode absolute bounds. -/
theorem square_margin_iff (r x : ℝ) (hr : 0 < r) :
    0 < r ^ 2 - x ^ 2 ↔ |x| < r := by
  constructor
  · intro h
    apply (sq_lt_sq₀ (abs_nonneg x) hr.le).mp
    simpa only [sq_abs] using sub_pos.mp h
  · intro h
    have hs := (sq_lt_sq₀ (abs_nonneg x) hr.le).mpr h
    rw [sq_abs] at hs
    linarith only [hs]

/-- Domain membership is positivity of all margins. -/
theorem mixedMargin_mem_iff (hamp : 0 < amp) (hinRad : 0 < inRad)
    (hpSlack : 0 < pSlack)
    (x : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))) :
    x ∈ undampedMixedDomain S amp inRad pSlack maxSlope ↔
      ∀ j, 0 < mixedMarginVec S amp inRad pSlack maxSlope x j := by
  constructor
  · intro hx j
    obtain ⟨hL, hW, hS, hleft, hright, hfastL, hfastR, hE, hD, hz, hη⟩ := hx
    simp only [Set.mem_iInter] at hleft hright hfastL hfastR
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · fin_cases i
      · simp only [mixedMarginVec, Fin.append_left, Matrix.cons_val_zero]
        exact hL
      · simp only [mixedMarginVec, Fin.append_left, Matrix.cons_val_one]
        exact hW
      · simp only [mixedMarginVec, Fin.append_left, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact sub_pos.mpr hS
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      exact hleft i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      exact hright i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      exact sub_pos.mpr (hfastL _ ((S.left.fast.orderIsoOfFin rfl i).2))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      exact sub_pos.mpr (hfastR _ ((S.right.fast.orderIsoOfFin rfl i).2))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      have hle : ‖mixedLeft S.left.count S.right.count S.ordinaryDimension x i‖ ≤
          ‖mixedLeft S.left.count S.right.count S.ordinaryDimension x‖ :=
        norm_le_pi_norm _ _
      have hlt : |mixedLeft S.left.count S.right.count S.ordinaryDimension x i| < amp := by
        rw [← Real.norm_eq_abs]
        exact hle.trans_lt hE
      exact (square_margin_iff amp _ hamp).mpr hlt
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      have hle : ‖mixedRight S.left.count S.right.count S.ordinaryDimension x i‖ ≤
          ‖mixedRight S.left.count S.right.count S.ordinaryDimension x‖ :=
        norm_le_pi_norm _ _
      have hlt : |mixedRight S.left.count S.right.count S.ordinaryDimension x i| < amp := by
        rw [← Real.norm_eq_abs]
        exact hle.trans_lt hD
      exact (square_margin_iff amp _ hamp).mpr hlt
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      exact (square_margin_iff inRad _ hinRad).mpr hz
    · simp only [mixedMarginVec, Fin.append_left, Fin.append_right]
      have hle : ‖(mixedParam S.left.count S.right.count S.ordinaryDimension x -
          S.parameterCenter) i‖ ≤
          ‖mixedParam S.left.count S.right.count S.ordinaryDimension x -
            S.parameterCenter‖ :=
        norm_le_pi_norm _ _
      have hlt : |mixedParam S.left.count S.right.count S.ordinaryDimension x i -
          S.parameterCenter i| < pSlack := by
        have h2 := hle.trans_lt hη
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h2
      exact (square_margin_iff pSlack _ hpSlack).mpr hlt
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, mixedMarginVec, Fin.append_left,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons] using
        h (Fin.castAdd _ 0)
    · simpa only [Set.mem_setOf_eq, mixedMarginVec, Fin.append_left,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons] using
        h (Fin.castAdd _ 1)
    · have h0 := h (Fin.castAdd _ 2)
      simp only [mixedMarginVec, Fin.append_left, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
      exact sub_pos.mp h0
    · simp only [Set.mem_iInter]
      intro j
      have h0 := h (Fin.natAdd 3 (Fin.castAdd _ j))
      simpa only [Set.mem_setOf_eq, mixedMarginVec, Fin.append_right,
        Fin.append_left] using h0
    · simp only [Set.mem_iInter]
      intro j
      have h0 := h (Fin.natAdd 3 (Fin.natAdd _ (Fin.castAdd _ j)))
      simpa only [Set.mem_setOf_eq, mixedMarginVec, Fin.append_right,
        Fin.append_left] using h0
    · simp only [Set.mem_iInter]
      intro j' hj'
      set k : Fin S.left.fast.card :=
        (S.left.fast.orderIsoOfFin rfl).symm ⟨j', hj'⟩ with hkdef
      have hkk : (((S.left.fast.orderIsoOfFin rfl) k).1) = j' := by
        rw [hkdef]
        rw [OrderIso.apply_symm_apply]
      have h0 := h (Fin.natAdd 3 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ k))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      rw [hkk] at h0
      exact sub_pos.mp h0
    · simp only [Set.mem_iInter]
      intro j' hj'
      set k : Fin S.right.fast.card :=
        (S.right.fast.orderIsoOfFin rfl).symm ⟨j', hj'⟩ with hkdef
      have hkk : (((S.right.fast.orderIsoOfFin rfl) k).1) = j' := by
        rw [hkdef]
        rw [OrderIso.apply_symm_apply]
      have h0 := h (Fin.natAdd 3
        (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ k)))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      rw [hkk] at h0
      exact sub_pos.mp h0
    · apply (pi_norm_lt_iff hamp).mpr
      intro j
      have h0 := h (Fin.natAdd 3
        (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j))))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      have h1 := (square_margin_iff amp _ hamp).mp h0
      simpa only [Real.norm_eq_abs] using h1
    · apply (pi_norm_lt_iff hamp).mpr
      intro j
      have h0 := h (Fin.natAdd 3 (Fin.natAdd _
        (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ j)))))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      have h1 := (square_margin_iff amp _ hamp).mp h0
      simpa only [Real.norm_eq_abs] using h1
    · have h0 := h (Fin.natAdd 3 (Fin.natAdd _
        (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ 0)))))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      exact (square_margin_iff inRad _ hinRad).mp h0
    · apply (pi_norm_lt_iff hpSlack).mpr
      intro k
      have h0 := h (Fin.natAdd 3 (Fin.natAdd _
        (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 k))))))))
      simp only [mixedMarginVec, Fin.append_right, Fin.append_left] at h0
      have h1 := (square_margin_iff pSlack _ hpSlack).mp h0
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using h1

/-- Positive-margin limits stay in the admitted domain. -/
theorem mixedMargin_complete (hamp : 0 < amp) (hinRad : 0 < inRad)
    (hpSlack : 0 < pSlack)
    (p : ℕ → Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (b : Space (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))
    (hlim : Filter.Tendsto p Filter.atTop (nhds b))
    (hmargin : ∀ j, ∃ c : ℝ, 0 < c ∧
      ∀ k, c ≤ mixedMarginVec S amp inRad pSlack maxSlope (p k) j) :
    b ∈ undampedMixedDomain S amp inRad pSlack maxSlope := by
  apply (mixedMargin_mem_iff S amp inRad pSlack maxSlope hamp hinRad hpSlack b).mpr
  intro j
  obtain ⟨c, hc, hbound⟩ := hmargin j
  have hcont : Continuous
      (fun y => mixedMarginVec S amp inRad pSlack maxSlope y j) :=
    continuousOn_univ.mp
      (mixedMargin_analytic_univ S amp inRad pSlack maxSlope j).continuousOn
  exact hc.trans_le (ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Filter.Eventually.of_forall hbound))

#print axioms mixedMargin_mem_iff
#print axioms mixedMargin_complete

end MixedMargins
