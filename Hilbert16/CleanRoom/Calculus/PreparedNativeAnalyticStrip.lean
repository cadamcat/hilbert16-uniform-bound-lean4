import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonPrimitivePath
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Realization
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
/-! # The native logarithms along the selected ordinary strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- The actual native chart logarithms are holomorphic along the whole
selected ordinary strip. The free coordinates read the same chosen
free functions, and one real background and speed bound is fixed
from the compact ordinary chart range before any test is selected.
Source: `02-flags.tex:289–364,389–404`;
`04-calculus.tex:695–709,751–812,839–855`. -/
theorem FlagChartExtension.nativeAnalyticStrip (E : FlagChartExtension C)
    (J : ℕ) {width : ℝ} (widthPositive : 0 < width)
    {K : Set (ComplexSpace n)} (compact : IsCompact K) (fit : K ⊆ E.domain) :
    ∃ M : ℝ, 0 < M ∧ ∀ {N : ℕ} (T : OrdinaryTest n b N),
      T.domain = interpolationStrip width → MapsTo T.value (interpolationStrip width) K →
      (∀ t, T.real_reference t ∈ ball b E.radius) →
      ∀ (P : FreePath F), FollowsFreeRules P →
        ∃ (Q : FreePath F) (D : BandDetermination Q) (B : Fin m → ControlledBackground J),
          Q.domain = univ ∧ Q.freeLog = P.freeLog ∧ Q.start = P.start ∧ Q.anchor = P.anchor ∧
          Q.uncappedAnchor = P.uncappedAnchor ∧ FollowsFreeRules Q ∧
          (∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) ∧
          D.domain = interpolationStrip width ∧ D.background = (fun z => E.background (T.value z)) ∧
          (∀ l, AnalyticOnNhd ℂ (D.logarithm l) (interpolationStrip width)) ∧
          (∀ l, (B l).domain = {z | |z.im| < width / 2} ∧
            (B l).value = (fun z => D.background z l) ∧
            (B l).reference = (fun t => (Q.referenceBackground t l : ℂ)) ∧ (B l).constant ≤ M) ∧
          ∀ t l, |Q.referenceBackground t l| ≤ M ∧ |deriv (fun u => Q.referenceBackground u l) t| ≤ M := by
  obtain ⟨M, positive, prepare⟩ := FlagChartExtension.primitivePath_onStrip E J widthPositive compact fit
  refine ⟨M, positive, ?_⟩
  intro N T domain range realFit P rules
  let extended := FreePath.entireContinuation P rules
  obtain ⟨Q, D, B, free, qDomain, start, anchor, mark, qRules, freeReal, dDomain, background, controls⟩ :=
    prepare T domain range realFit extended (FreePath.entireContinuation_followsFreeRules P rules)
  have whole : Q.domain = univ := qDomain
  have onStrip : D.domain = interpolationStrip width := by
    rw [dDomain]
    ext z
    constructor
    · intro hz
      exact domain ▸ hz.2.1
    · intro hz
      exact ⟨mem_univ _, domain.symm ▸ hz, fit (range hz)⟩
  have β (l : Fin m) : AnalyticOnNhd ℂ (fun z => D.background z l) D.domain := by
    intro z hz
    rw [onStrip] at hz
    rw [background]
    exact (E.background_analytic l _ (fit (range hz))).comp (T.holomorphic z (domain.symm ▸ hz))
  have logs (l : Fin m) : AnalyticOnNhd ℂ (D.logarithm l) (interpolationStrip width) := by
    have retained : D.domain ⊆ Q.domain := by rw [whole]; exact subset_univ _
    exact onStrip ▸ BandDetermination.analytic_logs_of_background D retained β l
  refine ⟨Q, D, B, whole, free, start, anchor, mark, qRules, freeReal, onStrip, background, logs, controls, ?_⟩
  intro t l
  obtain ⟨bDomain, _, reference, bounded⟩ := controls l
  have realPoint : (t : ℂ) ∈ (B l).domain := by
    rw [bDomain]
    change |(t : ℂ).im| < width / 2
    simpa only [Complex.ofReal_im, abs_zero] using half_pos widthPositive
  have values := ControlledBackground.real_value_rate_of_reference (B l) Q l reference realPoint
  exact ⟨values.1.trans bounded, values.2.trans bounded⟩

/-- Rate floors fit all broad angular ranges within the reserved part
of the same ordinary interpolation strip. The native logarithm and
its controlled background are both defined there. Source:
`02-flags.tex:389–404,602–619`; `04-calculus.tex:46–77,705–711,747–753`. -/
theorem BandDetermination.angularRanges_fit_nativeStrip (Q : FreePath F) (D : BandDetermination Q)
    {N : ℕ} (B : Fin m → ControlledBackground N) {width angularWidth start : ℝ} (widthPositive : 0 < width)
    (whole : Q.domain = univ) (domain : D.domain = interpolationStrip width)
    (background : ∀ l, (B l).domain = {z | |z.im| < width / 2})
    (ready : ∀ j u, start < u → max 1 (2 * angularWidth / width) ≤ Q.rate j u) :
    ∀ j z, z ∈ angularRange Q j angularWidth start →
      z ∈ Q.domain ∧ z ∈ D.domain ∧ ∀ l, z ∈ (B l).domain := by
  intro j z hit
  have speed : 0 < Q.rate j z.re :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (ready j z.re hit.1))
  have pay : 2 * angularWidth / width ≤ Q.rate j z.re :=
    (le_max_right _ _).trans (ready j z.re hit.1)
  have fit : angularWidth / Q.rate j z.re ≤ width / 2 := by
    have paid := (div_le_iff₀ widthPositive).mp pay
    apply (div_le_iff₀ speed).mpr
    linarith only [paid]
  have strip : |z.im| < width / 2 := hit.2.trans_le fit
  refine ⟨by rw [whole]; exact mem_univ _, ?_, ?_⟩
  · rw [domain]
    exact strip.trans (by linarith only [widthPositive])
  · intro l
    rw [background l]
    exact strip

#print axioms FlagChartExtension.nativeAnalyticStrip
#print axioms BandDetermination.angularRanges_fit_nativeStrip

end Hilbert16.CleanRoom
