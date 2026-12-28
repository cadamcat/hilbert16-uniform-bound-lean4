import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartPathHorizontalPhase
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialVerticalAngularErrors
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # Path estimates from the real and vertical chart controls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- Assemble the path estimates of the actual holomorphic determination
on the prescribed forward range. The angular modulus is chosen from the
vertical jet constants before any path or cut.
Source: `02-flags.tex:338–424,793–835` and `04-calculus.tex:46–57,795–812`. -/
theorem initialPathEstimates_of_vertical_controls_exists {C : ℝ} (CThree : 3 ≤ C) (power : ℕ)
    (realError : VanishingModulus) :
    ∃ ω : VanishingModulus,
      ∀ {m k N : ℕ} {F : FlagSignature m k} (P : FreePath F) (D : BandDetermination P)
        (start J M : ℝ) (p : ℕ) (fraction : Fin m → ℝ),
        (∀ u, start < u → InitialVerticalJetColumn P D u J M p fraction) →
        (∀ j, AnalyticOnNhd ℂ (D.logarithm j) D.domain) →
        (∀ i u, start < u → 1 < P.referenceLog i u) →
        (∀ i, Tendsto (P.referenceLog i) atTop atTop) →
        (∀ i, Tendsto (P.rate i) atTop atTop) →
        (∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u) atTop atTop) →
        (∀ i u, start < u → P.rate i u ≤ C * P.referenceLog i u * plog power (P.referenceLog i u)) →
        (∀ i j u, i < j → start < u →
          let gap := P.referenceLog i u - P.referenceLog j u
          1 ≤ gap ∧ gap / 2 ≤ P.rate i u - P.rate j u ∧
            P.rate i u - P.rate j u ≤ C * gap * plog power gap) →
        (∀ (i : Fin m) (h : i.val + 1 < m) u, start < u →
          let j : Fin m := ⟨i.val + 1, h⟩
          (P.rate i u - P.rate j u) / (P.referenceLog i u - P.referenceLog j u) ≤ C * P.rate j u) →
        (∀ i u, start < u → JetsAt N C power (P.referenceLog i) u) →
        (∀ i j u, i < j → start < u → JetsAt N C power (fun v => P.referenceLog i v - P.referenceLog j v) u) →
        (∀ i u, start < u → |deriv (P.rate i) u| ≤ realError.value u * (P.rate i u) ^ 2) →
        (∀ i u, start < u → VJ 2 (C * P.referenceLog i u * plog power (P.referenceLog i u))
          (initialVerticalLog D i u) (initialVerticalSegment P i u)) →
        (∀ i j u, i < j → start < u → VJ 2 (C * (P.referenceLog i u - P.referenceLog j u) *
          plog power (P.referenceLog i u - P.referenceLog j u))
            (fun v => initialVerticalLog D i u v - initialVerticalLog D j u v) (initialVerticalSegment P i u)) →
        (∀ j l r z, j ≤ F.freeNode l → r ≤ N → z ∈ angularRange P j 4 start →
          ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
            Real.exp (3 * P.referenceLog (F.freeNode l) z.re)) →
        ∀ exceptionalError : ℕ → VanishingModulus,
          (∀ (j : Fin m) (h : 0 < j.val) (n : ℕ) u, start < u →
            Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ C * P.enteringExceptional j +
              (exceptionalError n).value u * P.scale j u / (1 + P.referenceLog j u) ^ n) →
          (∀ (j : Fin m) (h : 0 < j.val) u, start < u → C < P.enteringExceptional j →
            Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / C ≤
              P.rate ⟨j.val - 1, by omega⟩ u) →
          ∃ H : PathEstimates P (fun _ _ => D) N 4 start, H.constant = C ∧ H.polylogPower = power ∧
            H.error = ω ∧ H.exceptional_error = exceptionalError := by
  have cap : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 3).trans CThree
  obtain ⟨angularError, angular⟩ := initialVerticalAngular_errors_exists cap power
  let ω : VanishingModulus := {
    value := fun u => realError.value u + angularError.value u
    nonnegative := fun u => add_nonneg (realError.nonnegative u) (angularError.nonnegative u)
    tends_zero := by simpa using realError.tends_zero.add angularError.tends_zero }
  refine ⟨ω, ?_⟩
  intro m k N F P D start J M p fraction column analytic logs diverges rateDiverges gapDiverges rateUpper
    realGap adjacent realJets realGapJets second nodeJets gapJets freeJets exceptionalError exceptional exceptionalSpeed
  have ratePositive (j : Fin m) (u : ℝ) (hu : start < u) : 0 < P.rate j u :=
    by linarith only [logs j u hu, (column u hu).rates j]
  have zEq (z : ℂ) : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have inside {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 start) :
      z.im ∈ initialVerticalSegment P j z.re := abs_lt.mp hz.2
  have ownHeight {j i : Fin m} (ji : j ≤ i) {z : ℂ} (hz : z ∈ angularRange P j 4 start) :
      z.im ∈ initialVerticalSegment P i z.re :=
    (column z.re hz.1).nested (by linarith only [logs i z.re hz.1]) ji (inside hz)
  have bothDomains (j : Fin m) (z : ℂ) (hz : z ∈ angularRange P j 4 start) :
      z ∈ D.domain ∩ P.domain := by
    simpa only [zEq] using (column z.re hz.1).inside j z.im (inside hz)
  have angularAt {j i : Fin m} (ji : j ≤ i) {z : ℂ} (hz : z ∈ angularRange P j 4 start) :=
    angular P D z.re J M p fraction (column z.re hz.1) (fun l => (logs l z.re hz.1).le)
      (fun l t lt => ⟨(realGap l t z.re lt hz.1).1, (realGap l t z.re lt hz.1).2.1⟩)
      (fun l => nodeJets l z.re hz.1) (fun l t lt => gapJets l t z.re lt hz.1)
      i z.im (ownHeight ji hz)
  have angularLe (u : ℝ) : angularError.value u ≤ ω.value u :=
    le_add_of_nonneg_left (realError.nonnegative u)
  let H : PathEstimatesBase P (fun _ _ => D) N 4 start := {
    path_domain := fun j z hz => (bothDomains j z hz).2
    determination_domain := fun _ j z hz => (bothDomains j z hz).1
    constant := C
    constant_positive := (by norm_num : (0 : ℝ) < 3).trans_le CThree
    polylogPower := power
    error := ω
    positive := fun i u hu => ⟨logs i u hu, ratePositive i u hu⟩
    diverges := diverges
    rate_diverges := rateDiverges
    gap_diverges := gapDiverges
    first_bounds := fun i u hu => ⟨(column u hu).rates i, rateUpper i u hu⟩
    gaps := fun i j u ij hu => (realGap i j u ij hu).2
    rate_order := fun i j u ij hu => by
      obtain ⟨one, lower, _⟩ := realGap i j u ij hu
      linarith only [one, lower]
    adjacent_speed := adjacent
    jets := fun i r u hr hN hu => by
      have smooth : Smooth (P.referenceLog i) := fun r =>
        (P.referenceLog_smooth i).of_le (by exact_mod_cast le_top)
      rw [realJet_ofReal smooth, Complex.norm_real, Real.norm_eq_abs]
      exact realJets i u hu r hr hN
    gap_jets := fun i j r u ij hr hN hu => by
      have smooth : Smooth (fun v => P.referenceLog i v - P.referenceLog j v) := fun r =>
        ((P.referenceLog_smooth i).sub (P.referenceLog_smooth j)).of_le (by exact_mod_cast le_top)
      rw [realJet_ofReal smooth, Complex.norm_real, Real.norm_eq_abs]
      exact realGapJets i j u ij hu r hr hN
    second_small := fun i u hu =>
      (second i u hu).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (angularError.nonnegative u)) (sq_nonneg _))
    angular_real := fun _ j i z ji hz => by
      have h := (angularAt ji hz).1.trans (angularLe z.re)
      simpa only [initialVerticalLog, zEq] using h
    angular_imaginary := fun _ j i z ji hz => by
      have wider := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (angularLe z.re) (abs_nonneg z.im)) (ratePositive i z.re hz.1).le
      simpa only [initialVerticalLog, zEq] using (angularAt ji hz).2.1.trans wider
    angular_gap := fun _ j i l z ji il hz => by
      have ordered := (column z.re hz.1).ordered i l il.le
      have wider := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (angularLe z.re) (abs_nonneg z.im)) (sub_nonneg.mpr ordered)
      simpa only [initialVerticalLog, zEq] using ((angularAt ji hz).2.2.2.2 l il).trans wider
    angular_speed := fun _ j i z ji hz => by
      have wider := mul_le_mul_of_nonneg_right (angularLe z.re) (ratePositive i z.re hz.1).le
      simpa only [zEq] using (angularAt ji hz).2.2.1.trans wider
    vertical_real_speed := fun _ j i z ji hz => by
      have wider := mul_le_mul_of_nonneg_right (angularLe z.re) (ratePositive i z.re hz.1).le
      simpa only [zEq] using (angularAt ji hz).2.2.2.1.trans wider
    vertical_jets := fun _ j i r z ji hr h₂ hz => by
      rw [realJet_eq_iteratedDeriv]
      exact nodeJets i z.re hz.1 z.im (ownHeight ji hz) r hr h₂
    vertical_gap_jets := fun _ j i l r z ji il hr h₂ hz => by
      rw [realJet_eq_iteratedDeriv]
      exact gapJets i l z.re il hz.1 z.im (ownHeight ji hz) r hr h₂
    free_jets := fun j l r z jl hr hz => (freeJets j l r z jl hr hz).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right CThree (by linarith only [logs (F.freeNode l) z.re hz.1])))
    exceptional_error := exceptionalError
    exceptional := exceptional
    exceptional_speed := exceptionalSpeed }
  exact ⟨{ H with horizontal_phase := initialPath_horizontalPhase_of_analytic H (fun _ => analytic) },
    rfl, rfl, rfl, rfl⟩

#print axioms initialPathEstimates_of_vertical_controls_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
