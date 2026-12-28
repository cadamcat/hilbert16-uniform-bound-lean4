import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.FormExists
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Family
import Hilbert16.BoxKernels.SimpleNonzero.Pending.NonzeroRoomLower
import Hilbert16.BoxKernels.SimpleNonzero.Ranges
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.Preparation.Statements
/-!
# The split of a simple-root box with nonzero time exponent

The explicit additive library rooms over the frame fix the size of the
additive forms; below the tolerance of that size the root branches give a
split of the box at equally spaced levels of `B τ^λ`, provided the amplitude
`B` is definable.
Source: 10-terminal.tex:9–19, 179–194, 266–359, 1135–1145.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/-- A simple-root box with nonzero time exponent and definable amplitude has
a split. Source: 10-terminal.tex:266–359. -/
theorem terminal_box_simple_nonzero_exponent_split (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ) (_hε : 0 < ε), ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F →
        N.factor.FitsFrame F →
        N.clockPower ∈ F.clockPowers →
        (∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
            let p := fun j : Fin a => x (Fin.castAdd 2 j)
            let X := N.profiles.value p (P.coordinate x).1 1
            N.factor.value p X (root p X) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
            |(P.coordinate x).2 - root p X| < ε ∧
            N.factor.value p 0 (root p 0) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
            ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin) →
          N.clockPower ≠ 0 →
          Preparation.GloballySubanalyticOn P.region
            (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j))) →
          P.HasLiteralChartAtlas →
          Nonempty (TerminalPieceSplit P ε) := by
  obtain ⟨κ, hκ, hlib⟩ := exists_additive_explicit_library
  obtain ⟨R, M, hR, hM, hform₀⟩ := exists_simple_nonzero_form F
  set κ' : Elimination.AdditiveARoomData → ℝ := fun D =>
    addLowFrac κ D / Real.exp (addExpSum D.slow) with hκ'
  have hκ'pos : ∀ D, 0 < κ' D := fun D => div_pos (addLowFrac_pos κ hκ D) (Real.exp_pos _)
  obtain ⟨δ, hδ, hlow⟩ := exists_nonzero_room_lower F κ' hκ'pos (M / (R / 2))
  obtain ⟨κs, hκs, hlibs⟩ := exists_stable_explicit_library
  set κs' : Elimination.AdditiveARoomData → ℝ := fun D =>
    min (κs ⟨16 * M / (R / 2), D.ordinaryDimension + D.slow.count + 2, 1 / 32⟩) (1 / 64) /
      Real.exp (2 * addExpSum D.slow) with hκs'
  have hκs'pos : ∀ D, 0 < κs' D := fun D =>
    div_pos (lt_min (hκs _) (by norm_num)) (Real.exp_pos _)
  obtain ⟨δs, hδs, hlows⟩ := exists_nonzero_room_lower F κs' hκs'pos (M / (R / 2))
  set κo : Elimination.AdditiveARoomData → ℝ := fun D =>
    1 / (Real.exp (2 * addExpSum D.slow) * (1 + |D.boundRatio|)) with hκo
  have hκopos : ∀ D, 0 < κo D := fun D => by
    rw [hκo]; dsimp only; positivity
  obtain ⟨δo, hδo, hlowo⟩ := exists_nonzero_room_lower F κo hκopos (M / (R / 2))
  set m := min (min 1 (R / 2)) (R / 2) with hm
  have hm0 : 0 < m := lt_min (lt_min one_pos (by linarith)) (by linarith)
  set m' := min 1 (R / 2) with hm'
  have hm'0 : 0 < m' := lt_min one_pos (by linarith)
  set m'' := min 1 R with hm''
  have hm''0 : 0 < m'' := lt_min one_pos hR
  have hs : 0 < min (min (δ * m / 2) (δs * m' / 2)) (δo * m'' / 600) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨η, hη, hform⟩ := hform₀ _ hs
  refine ⟨min η (F.room / 2), lt_min hη (by linarith [F.room_positive]), ?_⟩
  intro d a A P ε hε hle N hprof hfactor hclock hsimple hlam hB hchart
  have hleη : ε ≤ η := hle.trans (min_le_left _ _)
  obtain ⟨n, Fm, hFm, hcov⟩ := hform d a A P ε hε hleη N hprof hfactor hclock hsimple hlam
  obtain ⟨L0⟩ := hchart
  have hερ : ε ≤ N.factor.radius / 2 := by
    have := hfactor.2.2
    linarith [hle.trans (min_le_right _ _)]
  refine simple_nonzero_split_of_forms κ hκ hlib κs hκs hlibs hε Fm hcov hlam ?_ ?_ ?_ L0 hερ hB
  rotate_left
  · intro i
    unfold stAmpOf nzStRoomData
    rw [(hFm i).1, (hFm i).2.1]
    have h1 := hlows d a A P ε N hlam hprof hfactor hclock (-1) (Or.inl rfl)
    have h2 : (Fm i).size ≤ δs * m' / 2 :=
      (hFm i).2.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hEpos := Real.exp_pos (2 * addExpSum (nonzeroSlow N hlam))
    have h3 : δs * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤
        min (κs ⟨16 * M / (R / 2), StDim N, 1 / 32⟩) (1 / 64) := by
      have : κs' (nonzeroRoomData N hlam (-1) (M / (R / 2))) *
          Real.exp (2 * addExpSum (nonzeroSlow N hlam)) =
          min (κs ⟨16 * M / (R / 2), StDim N, 1 / 32⟩) (1 / 64) := by
        rw [hκs']; dsimp only [nonzeroRoomData]; rw [div_mul_cancel₀ _ hEpos.ne']; rfl
      rw [← this]
      exact mul_le_mul_of_nonneg_right h1 hEpos.le
    calc 2 * (Fm i).size * Real.exp (2 * addExpSum (nonzeroSlow N hlam))
        ≤ 2 * (δs * m' / 2) * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) := by
          have := (Fm i).size_positive
          gcongr
      _ = δs * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) * m' := by ring
      _ ≤ min (κs ⟨16 * M / (R / 2), StDim N, 1 / 32⟩) (1 / 64) * m' :=
          mul_le_mul_of_nonneg_right h3 hm'0.le
  · intro i
    unfold OrdSize
    rw [(hFm i).1, (hFm i).2.1]
    have h1 := hlowo d a A P ε N hlam hprof hfactor hclock (-1) (Or.inl rfl)
    have h2 : (Fm i).size ≤ δo * m'' / 600 := (hFm i).2.2.trans (min_le_right _ _)
    have hsz := (Fm i).size_positive
    set e := Real.exp (2 * addExpSum (nonzeroSlow N hlam)) with he
    have hepos : 0 < e := Real.exp_pos _
    have hMR : 0 ≤ M / R := div_nonneg hM.le hR.le
    have hρ : |M / (R / 2)| = 2 * (M / R) := by
      rw [abs_of_nonneg (by positivity)]; field_simp
    have h3 : δo * (e * (1 + 2 * (M / R))) ≤ 1 := by
      have : κo (nonzeroRoomData N hlam (-1) (M / (R / 2))) = 1 / (e * (1 + 2 * (M / R))) := by
        rw [hκo]; dsimp only [nonzeroRoomData]; rw [hρ]
      rw [this] at h1
      have hpos : 0 < e * (1 + 2 * (M / R)) := by positivity
      rwa [le_div_iff₀ hpos] at h1
    calc 600 * (Fm i).size * e * (1 + M / R)
        ≤ 600 * (δo * m'' / 600) * e * (1 + M / R) := by gcongr
      _ = m'' * (δo * (e * (1 + M / R))) := by ring
      _ ≤ m'' * 1 := by
          gcongr
          calc δo * (e * (1 + M / R)) ≤ δo * (e * (1 + 2 * (M / R))) := by gcongr; linarith
            _ ≤ 1 := h3
      _ = m'' := mul_one _
  intro i σ hσ
  unfold addAmpOf
  rw [(hFm i).1, (hFm i).2.1]
  have h1 := hlow d a A P ε N hlam hprof hfactor hclock σ hσ
  have h2 : (Fm i).size ≤ δ * m / 2 :=
    (hFm i).2.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  set D := nonzeroRoomData N hlam σ (M / (R / 2)) with hD
  have hE : Real.exp (addExpSum D.slow) = Real.exp (addExpSum (nonzeroSlow N hlam)) := rfl
  have hEpos := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
  have h3 : δ * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ addLowFrac κ D := by
    have : κ' D * Real.exp (addExpSum (nonzeroSlow N hlam)) = addLowFrac κ D := by
      rw [hκ']; dsimp only; rw [hE]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right h1 hEpos.le
  calc 2 * (Fm i).size * Real.exp (addExpSum (nonzeroSlow N hlam))
      ≤ 2 * (δ * m / 2) * Real.exp (addExpSum (nonzeroSlow N hlam)) := by
        have := (Fm i).size_positive
        gcongr
    _ = δ * Real.exp (addExpSum (nonzeroSlow N hlam)) * m := by ring
    _ ≤ addLowFrac κ D * m := mul_le_mul_of_nonneg_right h3 hm0.le

end Hilbert16.BoxKernels
