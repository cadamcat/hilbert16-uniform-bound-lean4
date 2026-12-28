import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialAffineGrowth
import Hilbert16.ChartRoomContinuation.InitialVerticalAffineJets
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical jets for a dependent logarithm -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The later real rates and gaps, and the bounded reference background,
give the scale comparison needed to convert the vertical affine jets to
the reference of the row. Source: `02-flags.tex:338–387,409–424`. -/
theorem initialAffine_vertical_jets_from_later_exists
    {m k : ℕ} {F : FlagSignature m k} (i lead : Fin m) (later : i < lead)
    (c : Fin m → ℝ) (before : ∀ l, l < lead → c l = 0) (positive : 0 < c lead)
    {K M : ℝ} (cap : 0 ≤ K) (backgroundCap : 0 ≤ M) (p N : ℕ) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (u : ℝ) (βReal : ℝ → ℝ) {reference : ℝ},
        reference = affSum c P.referenceLog βReal u → floor ≤ reference →
        (∀ l, i < l → floor ≤ P.referenceLog l u) →
        (∀ l s, i < l → l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, i < l → P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, i < l → l ≤ s → P.rate s u ≤ P.rate l u) →
        |βReal u| ≤ M → |deriv βReal u| ≤ M →
        ∀ {U : Set ℝ}, IsOpen U → ∀ (L : Fin m → ℝ → ℂ) (β : ℝ → ℂ),
          (∀ l, VSm (L l) U) → VSm β U →
          (∀ l, i < l → VJ N (K * P.referenceLog l u * plog p (P.referenceLog l u)) (L l) U) →
          (∀ l, i < l → ∀ w ∈ U, (L l w).re ≤ P.referenceLog l u + 1) →
          VJ N M β U →
          VJ N (C * reference * plog q reference)
            (fun w => ∑ l, (c l : ℂ) * Complex.exp (L l w) + β w) U := by
  obtain ⟨floorControl, controls⟩ :=
    initialAffine_growth_control_exists c lead before positive backgroundCap
  let fraction := min 1 (3 / 4 * c lead)
  have fractionPositive : 0 < fraction := lt_min one_pos (by positivity)
  have fractionLe : fraction ≤ 1 := min_le_left _ _
  let expCap := Real.exp 1 * ((N.factorial : ℝ) * 4 ^ N * (1 + K) ^ N)
  let q := (p + 1) * N
  let C := (coeffMass c * expCap + M) * (2 ^ q / fraction)
  let floor := max 2 (max floorControl (1 / fraction))
  have CNonnegative : 0 ≤ C := by
    have := coeffMass_nonneg c
    dsimp [C, expCap]
    positivity
  have two : (2 : ℝ) ≤ floor := le_max_left _ _
  have floorControlLe : floorControl ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have fractionFloor : 1 / fraction ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, floor, q, CNonnegative, ?_⟩
  intro P u βReal reference value referenceFloor logs gaps rates ordered bg bgRate U openU L β
    smooth bgSmooth jets realPart bgJets
  have rateOne (l : Fin m) (after : i < l) : 1 ≤ P.rate l u := by
    linarith only [two.trans (logs l after), rates l after]
  have control := controls P.referenceLog βReal u (floorControlLe.trans (logs lead later))
    (fun s after => floorControlLe.trans (gaps lead s later after)) (rateOne lead later)
    (fun s after => ordered lead s later after.le)
    (fun s after => zero_le_one.trans (rateOne s (later.trans_le after))) bg bgRate
  have leading : fraction * Real.exp (P.referenceLog lead u) ≤ reference :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
      ((affSum_bounds control).1.trans_eq value.symm)
  have one (l : Fin m) (after : lead ≤ l) : 1 ≤ P.referenceLog l u :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (two.trans (logs l (later.trans_le after)))
  have compare (l : Fin m) (after : lead ≤ l) : P.referenceLog l u ≤ P.referenceLog lead u := by
    rcases after.eq_or_lt with same | lt
    · simp [same]
    · linarith only [two.trans (gaps lead l later lt)]
  exact initialVerticalAffine_jets openU c lead before (fun l => P.referenceLog l u) L β
    cap backgroundCap fractionPositive fractionLe leading (fractionFloor.trans referenceFloor) one compare
    smooth bgSmooth (fun l after => jets l (later.trans_le after))
    (fun l after => realPart l (later.trans_le after)) bgJets

/-- The dependent vertical logarithm has jets in its own real reference,
once the later logarithms and the chart background are controlled.
Source: `02-flags.tex:338–387,409–424`. -/
theorem initialDependent_vertical_jets_exists
    {m k : ℕ} {F : FlagSignature m k} {i : Fin m}
    (dependent : i ∉ Set.range F.freeNode) {K M : ℝ} (cap : 0 ≤ K) (backgroundCap : 0 ≤ M)
    (p N : ℕ) :
    ∃ (C floor : ℝ) (q : ℕ), 0 ≤ C ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u →
        (∀ l, floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l, P.referenceLog l u / 2 ≤ P.rate l u) →
        (∀ l s, l ≤ s → P.rate s u ≤ P.rate l u) →
        |P.referenceBackground u i| ≤ M → |deriv (fun v => P.referenceBackground v i) u| ≤ M →
        ∀ {U : Set ℝ}, IsOpen U → ∀ (L : Fin m → ℝ → ℂ) (β : ℝ → ℂ),
          (∀ l, VSm (L l) U) → VSm β U →
          (∀ l, i < l → VJ N (K * P.referenceLog l u * plog p (P.referenceLog l u)) (L l) U) →
          (∀ l, i < l → ∀ w ∈ U, (L l w).re ≤ P.referenceLog l u + 1) →
          VJ N M β U →
          EqOn (L i) (fun w => ∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l w) + β w) U →
          VJ N (C * P.referenceLog i u * plog q (P.referenceLog i u)) (L i) U := by
  obtain ⟨lead, later, positive, before⟩ := F.leading i dependent
  obtain ⟨C, floor, q, nonnegative, bound⟩ := initialAffine_vertical_jets_from_later_exists (F := F)
    i lead later (F.coefficient i) before positive cap backgroundCap p N
  refine ⟨C, floor, q, nonnegative, ?_⟩
  intro P u past logs gaps rates ordered bg bgRate U openU L β smooth bgSmooth jets realPart bgJets same
  have value : P.referenceLog i u = affSum (F.coefficient i) P.referenceLog
      (fun v => P.referenceBackground v i) u := P.dependent_agreement i u past dependent
  exact (bound P u (fun v => P.referenceBackground v i) value (logs i)
    (fun l _ => logs l) (fun l s _ lt => gaps l s lt) (fun l _ => rates l)
    (fun l s _ le => ordered l s le) bg bgRate openU L β smooth bgSmooth jets realPart bgJets).congr openU same

#print axioms initialAffine_vertical_jets_from_later_exists
#print axioms initialDependent_vertical_jets_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
