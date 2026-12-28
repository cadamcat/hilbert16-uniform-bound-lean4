import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularGapJets
import Hilbert16.CleanRoom.Calculus.PreparedAngularModulus
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalModulus
import Hilbert16.CleanRoom.Calculus.PreparedNativeAngularEstimates
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeNodeAngular
/-! # The finite path estimates of a native determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Real estimates on the actual prepared ray before its angular
rooms are selected. Source: `02-flags.tex:366–387,426–505,793–835`. -/
structure PreparedNativeRealBounds (P : FreePath F) (start width C : ℝ) (power : ℕ)
    (exceptionalError : ℕ → VanishingModulus) : Prop where
  positive : ∀ i u, start < u → 1 < P.referenceLog i u ∧ 0 < P.rate i u
  width_rate : ∀ i u, start < u → 8 / width < P.rate i u
  clock : ∀ i u, start < u → Real.exp u ≤ P.referenceLog i u
  diverges : ∀ i, Tendsto (P.referenceLog i) atTop atTop
  rate_diverges : ∀ i, Tendsto (P.rate i) atTop atTop
  gap_diverges : ∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u) atTop atTop
  first : ∀ i u, start < u → P.referenceLog i u / 2 ≤ P.rate i u ∧
    P.rate i u ≤ C * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ power
  gaps : ∀ i j u, i < j → start < u →
      let gap := P.referenceLog i u - P.referenceLog j u
      1 ≤ gap ∧ gap / 2 ≤ P.rate i u - P.rate j u ∧
        P.rate i u - P.rate j u ≤ C * gap * (1 + Real.log gap) ^ power
  adjacent : ∀ (i : Fin m) (h : i.val + 1 < m) u, start < u →
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ C * P.rate ⟨i.val + 1, h⟩ u
  exceptional : ∀ (j : Fin m) (h : 0 < j.val) (loss : ℕ) u, start < u →
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
      C * P.enteringExceptional j +
        (exceptionalError loss).value u * P.scale j u / (1 + P.referenceLog j u) ^ loss
  exceptional_speed : ∀ (j : Fin m) (h : 0 < j.val) u, start < u → C < P.enteringExceptional j →
    Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / C ≤
      P.rate ⟨j.val - 1, by omega⟩ u

/-- The angular error from vertical Taylor comparison at width four.
Source: `02-flags.tex:389–404,532–552`. -/
def nativeAngularError (K : ℝ) (positive : 0 ≤ K) : VanishingModulus where
  value := fun u => 84 * K * Real.exp (-u / 2)
  nonnegative := fun _ => by positivity
  tends_zero := by
    have grow := Filter.tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have decay := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).const_mul (84 * K)
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using decay

/-- Assemble the selected native complex jets and real rates into
the path estimates used by the explicit contour constructor.
Source: `02-flags.tex:352–404,495–552,793–835`; `04-calculus.tex:46–77`. -/
theorem nativePathEstimates_of_jetBounds (F : FlagSignature m k) (N jetPower realPower : ℕ)
    {width C K Kfree : ℝ} (widthPositive : 0 < width) (Cpositive : 0 < C) (Kpositive : 0 < K) :
    ∃ clock : ℝ, ∀ (P : FreePath F) (D : BandDetermination P) (start : ℝ)
      (exceptionalError : ℕ → VanishingModulus),
      clock ≤ start → P.start ≤ start → P.domain = univ → D.domain = interpolationStrip width →
      (∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain) →
      (∀ u : ℝ, ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ)) →
      PreparedNativeRealBounds P start width C realPower exceptionalError →
      (∀ (u : ℝ) (band : Fin m) (v : ℝ), start < u → |v| ≤ 8 / P.referenceLog band u →
        let z := (u : ℂ) + Complex.I * (v : ℂ)
        z ∈ D.domain → ∀ r, r ≤ max N 2 →
          (∀ i, band ≤ i → ‖iteratedDeriv r (D.logarithm i) z‖ ≤
            K * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ jetPower) ∧
          (∀ i j, band ≤ i → i < j →
            let gap := P.referenceLog i u - P.referenceLog j u
            ‖iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
              K * gap * (1 + Real.log gap) ^ jetPower) ∧
          ∀ l, band ≤ F.freeNode l →
            ‖realJet r (fun t => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (v : ℂ)) l)) u‖ ≤
              Real.exp (Kfree * P.referenceLog (F.freeNode l) u)) →
      ∃ H : PathEstimates P (fun _ _ => D) N 4 start,
        H.constant = max C (max K Kfree) ∧ H.polylogPower = max realPower jetPower ∧
          H.error = nativeAngularError K Kpositive.le ∧ H.exceptional_error = exceptionalError := by
  obtain ⟨clock, polylog⟩ := polylog_over_scale_le_of_clock jetPower
  refine ⟨clock, ?_⟩
  intro P D start exceptionalError clockStart pathStart whole domain background realBackground real jets
  let L := max C (max K Kfree)
  let power := max realPower jetPower
  let E := nativeAngularError K Kpositive.le
  let δ (u : ℝ) := Real.exp (-u / 2)
  have Lpositive := Cpositive.trans_le (le_max_left _ _ : C ≤ L)
  have retained : D.domain ⊆ P.domain := by rw [whole]; exact subset_univ _
  have analytic (i : Fin m) := BandDetermination.analytic_logs_of_background D retained background i
  have realPoint (u : ℝ) : (u : ℂ) ∈ D.domain := by
    rw [domain]
    simpa [interpolationStrip] using widthPositive
  have geometry (u v : ℝ) (band : Fin m) (past : start < u)
      (height : |v| ≤ 4 / P.rate band u) :
      |v| ≤ 8 / P.referenceLog band u ∧ ((u : ℂ) + Complex.I * (v : ℂ)) ∈ D.domain := by
    have fPositive : 0 < P.referenceLog band u := one_pos.trans (real.positive band u past).1
    have upperWidth : 4 / P.rate band u < width := by
      have pay := (div_lt_iff₀ widthPositive).mp (real.width_rate band u past)
      exact (div_lt_iff₀ (real.positive band u past).2).mpr (by linarith only [pay])
    refine ⟨height.trans ?_, ?_⟩
    · exact (div_le_div_of_nonneg_left (by norm_num) (half_pos fPositive) (real.first band u past).1).trans_eq
        (by ring)
    · rw [domain]
      change |((u : ℂ) + Complex.I * (v : ℂ)).im| < width
      simpa [Complex.mul_im] using height.trans_lt upperWidth
  have enlarge {x : ℝ} (xOne : 1 ≤ x) {a : ℝ} {e : ℕ} (aNonnegative : 0 ≤ a)
      (aLe : a ≤ L) (eLe : e ≤ power) :
      a * x * (1 + Real.log x) ^ e ≤ L * x * (1 + Real.log x) ^ power := by
    have base : 1 ≤ 1 + Real.log x := by linarith only [Real.log_nonneg xOne]
    have xNonnegative := zero_le_one.trans xOne
    exact mul_le_mul (mul_le_mul_of_nonneg_right aLe xNonnegative) (pow_le_pow_right₀ base eLe)
      (pow_nonneg (zero_le_one.trans base) _) (mul_nonneg Lpositive.le xNonnegative)
  have rangeData (band : Fin m) (z : ℂ) (hit : z ∈ angularRange P band 4 start) :
      z = (z.re : ℂ) + Complex.I * (z.im : ℂ) ∧ |z.im| ≤ 8 / P.referenceLog band z.re ∧ z ∈ D.domain := by
    have identity : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    obtain ⟨height, onDomain⟩ := geometry z.re z.im band hit.1 hit.2.le
    exact ⟨identity, height, identity.symm ▸ onDomain⟩
  have vertical (u v : ℝ) (band : Fin m) (past : start < u) (height : |v| ≤ 4 / P.rate band u) :
      ∀ s ∈ uIcc 0 v,
      |s| ≤ 8 / P.referenceLog band u ∧ ((u : ℂ) + Complex.I * (s : ℂ)) ∈ D.domain := by
    intro s hs
    have bounded : |s| ≤ |v| := by
      rcases le_total 0 v with positive | negative
      · rw [uIcc_of_le positive] at hs
        simpa only [abs_of_nonneg hs.1, abs_of_nonneg positive] using hs.2
      · rw [uIcc_of_ge negative] at hs
        simpa only [abs_of_nonpos hs.2, abs_of_nonpos negative, neg_le_neg_iff] using hs.1
    exact geometry u s band past (bounded.trans height)
  have angularNode (band i : Fin m) (z : ℂ) (kept : band ≤ i)
      (hit : z ∈ angularRange P band 4 start) :
      |(D.logarithm i z).re - P.referenceLog i z.re| ≤ E.value z.re ∧
      |(D.logarithm i z).im - z.im * P.rate i z.re| ≤ E.value z.re * |z.im| * P.rate i z.re ∧
      |fderiv ℝ (fun w => (D.logarithm i w).im) z Complex.I - P.rate i z.re| ≤ E.value z.re * P.rate i z.re ∧
      |fderiv ℝ (fun w => (D.logarithm i w).re) z Complex.I| ≤ E.value z.re * P.rate i z.re := by
    let u := z.re
    let v := z.im
    have past : start < u := hit.1
    have height : |v| ≤ 4 / P.rate band u := hit.2.le
    have segment := vertical u v band past height
    have curvature (s : ℝ) (hs : s ∈ uIcc 0 v) :
        ‖iteratedDeriv 2 (D.logarithm i) ((u : ℂ) + Complex.I * (s : ℂ))‖ ≤
          K * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ jetPower :=
      (jets u band s past (segment s hs).1 (segment s hs).2 2 (le_max_right _ _)).1 i kept
    have bandSpeed : P.referenceLog i u / 2 ≤ P.rate band u := by
      rcases kept.lt_or_eq with before | same
      · have d := (real.gaps band i u before past).1
        linarith only [d, (real.first band u past).1]
      · rw [same]
        exact (real.first i u past).1
    have h := BandDetermination.nativeNodeAngular_of_curvature D retained background (pathStart.trans_lt past)
      (realBackground u) (fun s hs => (segment s hs).2) i jetPower (real.positive i u past).1.le
      (real.first i u past).1 bandSpeed Kpositive.le (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos _).le
      height (polylog u _ (clockStart.trans past.le) (real.clock i u past)) curvature
    have identity : (u : ℂ) + Complex.I * (v : ℂ) = z := (rangeData band z hit).1.symm
    have one : 4 * K * ((4 : ℝ) ^ 2 + 4 + 1) * Real.exp (-u / 2) = E.value u := by
      change 4 * K * ((4 : ℝ) ^ 2 + 4 + 1) * Real.exp (-u / 2) = 84 * K * Real.exp (-u / 2)
      ring
    change |(D.logarithm i ((u : ℂ) + Complex.I * (v : ℂ))).re - P.referenceLog i u| ≤ _ ∧ _ at h
    rw [identity, one] at h
    exact h
  have angularGap (band i j : Fin m) (z : ℂ) (kept : band ≤ i) (ordered : i < j)
      (hit : z ∈ angularRange P band 4 start) :
      |(D.logarithm i z - D.logarithm j z).im - z.im * (P.rate i z.re - P.rate j z.re)| ≤
        E.value z.re * |z.im| * (P.rate i z.re - P.rate j z.re) := by
    let u := z.re
    let v := z.im
    have past : start < u := hit.1
    have height : |v| ≤ 4 / P.rate band u := hit.2.le
    have segment := vertical u v band past height
    have curvature (s : ℝ) (hs : s ∈ uIcc 0 v) :=
      jets u band s past (segment s hs).1 (segment s hs).2 2 (le_max_right _ _)
    have bandSpeed : P.referenceLog i u / 2 ≤ P.rate band u := by
      rcases kept.lt_or_eq with before | same
      · have d := (real.gaps band i u before past).1
        linarith only [d, (real.first band u past).1]
      · rw [same]
        exact (real.first i u past).1
    have h := BandDetermination.nativeAngularEstimates_of_curvature D retained background
      (pathStart.trans_lt past) (realBackground u) (fun s hs => (segment s hs).2) i j jetPower
      (real.positive i u past).1.le (real.gaps i j u ordered past).1
      (zero_le_one.trans (real.positive j u past).1.le) (real.first i u past).1
      (real.gaps i j u ordered past).2.1 bandSpeed Kpositive.le (by norm_num : (0 : ℝ) ≤ 4)
      (Real.exp_pos _).le height (polylog u _ (clockStart.trans past.le) (real.clock i u past))
      (fun s hs => (curvature s hs).1 i kept) (fun s hs => (curvature s hs).2.1 i j kept ordered)
    have identity : (u : ℂ) + Complex.I * (v : ℂ) = z := (rangeData band z hit).1.symm
    have one : 4 * K * ((4 : ℝ) ^ 2 + 4 + 1) * Real.exp (-u / 2) = E.value u := by
      change 4 * K * ((4 : ℝ) ^ 2 + 4 + 1) * Real.exp (-u / 2) = 84 * K * Real.exp (-u / 2)
      ring
    have phase := h.2.2.1
    change |(D.logarithm i ((u : ℂ) + Complex.I * (v : ℂ)) -
      D.logarithm j ((u : ℂ) + Complex.I * (v : ℂ))).im - v * (P.rate i u - P.rate j u)| ≤ _ at phase
    rw [identity, one] at phase
    exact phase
  have markNonnegative (j : Fin m) : 0 ≤ P.enteringExceptional j := by
    unfold FreePath.enteringExceptional
    split
    · unfold FreePath.exceptional
      split
      · norm_num
      · rename_i x mark
        exact Real.log_nonneg (by linarith only [P.uncapped_positive _ _ mark])
    · exact le_rfl
  let H : PathEstimates P (fun _ _ => D) N 4 start := {
    path_domain := fun j z hz => by rw [whole]; exact mem_univ _
    determination_domain := fun sign j z hz => (rangeData j z hz).2.2
    constant := L
    constant_positive := Lpositive
    polylogPower := power
    error := E
    positive := real.positive
    diverges := real.diverges
    rate_diverges := real.rate_diverges
    gap_diverges := real.gap_diverges
    first_bounds := fun i u past => ⟨(real.first i u past).1, (real.first i u past).2.trans
      (enlarge (real.positive i u past).1.le Cpositive.le (le_max_left _ _) (le_max_left _ _))⟩
    gaps := fun i j u ord past => ⟨(real.gaps i j u ord past).2.1, (real.gaps i j u ord past).2.2.trans
      (enlarge (real.gaps i j u ord past).1 Cpositive.le (le_max_left _ _) (le_max_left _ _))⟩
    rate_order := fun i j u ord past => by
      have h := real.gaps i j u ord past
      linarith only [h.1, h.2.1]
    adjacent_speed := fun i h u past => (real.adjacent i h u past).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (real.positive _ u past).2.le)
    jets := fun i r u hr rOrder past => by
      rw [BandDetermination.referenceJet_eq_iteratedDeriv D retained background
        (pathStart.trans_lt past) (realPoint u) (realBackground u) i r]
      have hZero : (0 : ℝ) ≤ 8 / P.referenceLog i u :=
        div_nonneg (by norm_num) (zero_le_one.trans (real.positive i u past).1.le)
      have finite := jets u i 0 past (by simpa only [abs_zero] using hZero)
        (by simpa using realPoint u) r (rOrder.trans (le_max_left _ _))
      have bound := finite.1 i le_rfl
      rw [Complex.ofReal_zero, mul_zero, add_zero] at bound
      exact bound.trans (enlarge (real.positive i u past).1.le Kpositive.le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))
    gap_jets := fun i j r u ord hr rOrder past => by
      rw [BandDetermination.referenceGapJet_eq_iteratedDeriv D analytic (pathStart.trans_lt past)
        (realPoint u) (realBackground u) i j r]
      have finite := jets u i 0 past (by rw [abs_zero]; exact div_nonneg (by norm_num) (zero_le_one.trans (real.positive i u past).1.le))
        (by simpa using realPoint u) r (rOrder.trans (le_max_left _ _))
      have bound := finite.2.1 i j le_rfl ord
      rw [Complex.ofReal_zero, mul_zero, add_zero] at bound
      exact bound.trans (enlarge (real.gaps i j u ord past).1 Kpositive.le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))
    second_small := fun i u past => by
      have finite := jets u i 0 past (by rw [abs_zero]; exact div_nonneg (by norm_num) (zero_le_one.trans (real.positive i u past).1.le))
        (by simpa using realPoint u) 2 (le_max_right _ _)
      have bound := finite.1 i le_rfl
      rw [Complex.ofReal_zero, mul_zero, add_zero,
        BandDetermination.secondDeriv_eq_realAcceleration D retained background (pathStart.trans_lt past)
          (realPoint u) (realBackground u) i, Complex.norm_real, Real.norm_eq_abs] at bound
      have pay := angularRemainder_of_polylog jetPower (real.positive i u past).1.le
        (real.positive i u past).1.le (le_refl _) (real.first i u past).1 (real.first i u past).1 (real.first i u past).1
        Kpositive.le (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos _).le
        (v := 0) (by rw [abs_zero]; exact div_nonneg (by norm_num) (real.positive i u past).2.le)
        (polylog u _ (clockStart.trans past.le) (real.clock i u past))
      have more := mul_le_mul_of_nonneg_right (show 4 * K * δ u ≤ E.value u by
        change 4 * K * δ u ≤ 84 * K * δ u
        linarith only [mul_nonneg Kpositive.le (Real.exp_pos (-u / 2)).le]) (sq_nonneg (P.rate i u))
      exact bound.trans (pay.2.2.2.trans more)
    angular_real := fun sign band i z kept hz => (angularNode band i z kept hz).1
    angular_imaginary := fun sign band i z kept hz => (angularNode band i z kept hz).2.1
    angular_gap := fun sign band i j z kept ord hz => angularGap band i j z kept ord hz
    angular_speed := fun sign band i z kept hz => (angularNode band i z kept hz).2.2.1
    vertical_real_speed := fun sign band i z kept hz => (angularNode band i z kept hz).2.2.2
    vertical_jets := fun sign band i r z kept positive short hz => by
      obtain ⟨identity, height, inDomain⟩ := rangeData band z hz
      have hit : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ D.domain := identity ▸ inDomain
      have finite := jets z.re band z.im hz.1 height hit r (short.trans (le_max_right _ _))
      rw [norm_verticalJet_eq_complexJet D.domain_open (analytic i) r hit]
      exact (finite.1 i kept).trans (enlarge (real.positive i z.re hz.1).1.le Kpositive.le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))
    vertical_gap_jets := fun sign band i j r z kept ord positive short hz => by
      obtain ⟨identity, height, inDomain⟩ := rangeData band z hz
      have hit : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ D.domain := identity ▸ inDomain
      have finite := jets z.re band z.im hz.1 height hit r (short.trans (le_max_right _ _))
      have gapAnalytic : AnalyticOnNhd ℂ (fun w => D.logarithm i w - D.logarithm j w) D.domain :=
        fun w hw => (analytic i w hw).sub (analytic j w hw)
      rw [norm_verticalJet_eq_complexJet D.domain_open gapAnalytic r hit]
      exact (finite.2.1 i j kept ord).trans (enlarge (real.gaps i j z.re ord hz.1).1 Kpositive.le
        ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _))
    free_jets := fun band l r z kept rOrder hz => by
      obtain ⟨identity, height, inDomain⟩ := rangeData band z hz
      have hit : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ D.domain := identity ▸ inDomain
      have finite := jets z.re band z.im hz.1 height hit r (rOrder.trans (le_max_left _ _))
      exact (finite.2.2 l kept).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (zero_le_one.trans (real.positive _ z.re hz.1).1.le)))
    exceptional_error := exceptionalError
    exceptional := fun j h loss u past => (real.exceptional j h loss u past).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (markNonnegative j)) le_rfl)
    exceptional_speed := fun j h u past large =>
      (div_le_div_of_nonneg_left (by positivity) Cpositive (le_max_left _ _)).trans
        (real.exceptional_speed j h u past ((le_max_left _ _).trans_lt large))
    horizontal_phase := fun sign j => ⟨K + 1 + (jetPower : ℝ), start, fun z hz _ => by
      obtain ⟨identity, height, inDomain⟩ := rangeData j z hz
      have hit : (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ D.domain := identity ▸ inDomain
      have finite := (jets z.re j z.im hz.1 height hit 1 (by omega)).1 j le_rfl
      rw [iteratedDeriv_one, ← identity] at finite
      exact (norm_horizontalPhase_le_complexDeriv (analytic j z inDomain)).trans
        (finite.trans (polylogJet_le_exp (real.positive j z.re hz.1).1.le Kpositive.le jetPower))⟩ }
  exact ⟨H, rfl, rfl, rfl, rfl⟩

#print axioms nativeAngularError
#print axioms nativePathEstimates_of_jetBounds

end Hilbert16.CleanRoom
