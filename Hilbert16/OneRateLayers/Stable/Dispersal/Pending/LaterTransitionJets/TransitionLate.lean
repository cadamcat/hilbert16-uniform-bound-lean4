import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.InitialPlanUses
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LaterTransitionLate
import Hilbert16.OneRateLayers.Pending.LaterTransitionRaw
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.ArgumentBounds
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.FringeGeometry
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
set_option maxHeartbeats 4000000

/-!
# Transitions of a stable jet after the first index of the inverse leading clock

After the first index `σ(i)` of `h₀` the prefix functions are finite sums over
inverse-clock degrees of first-index extractions, holomorphic in the retained
inputs. On the fringe of band `j` every current argument costs `exp (-c Re Z_j)`
and every later argument is small, so each degree of the transition is bounded by
its dropped monomials; Cauchy estimates on balls of radius polynomial in `Re Z_j`
bound the independent derivatives.

Source: `07-regular.tex:478–509,535–557`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The matching multi-indices of the stable presentation do not depend on the chart data,
the charge or the degree. -/
theorem stablePresentation_matches_toFinset {E E' : FlagChartExtension D}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (Y' : StableChartData A E')
    (κ d κ' d' j : ℕ) (hj : j ≤ m) (α : Space j) :
    ((stablePresentation X C word Y κ d).matches_finite j hj α).toFinset =
      ((stablePresentation X C word Y' κ' d').matches_finite j hj α).toFinset := by
  ext β
  exact (Set.Finite.mem_toFinset _).trans (Set.Finite.mem_toFinset _).symm

theorem stablePresentation_matchDegree_eq {E E' : FlagChartExtension D}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (Y' : StableChartData A E')
    (κ d κ' d' j : ℕ) (hj : j ≤ m) (α : Space j) :
    (stablePresentation X C word Y κ d).matchDegree j hj α =
      (stablePresentation X C word Y' κ' d').matchDegree j hj α := by
  unfold FlagPresentation.matchDegree
  rw [stablePresentation_matches_toFinset X C word Y Y' κ d κ' d' j hj α]
  rfl

theorem stablePresentation_transitionDegree_eq {E E' : FlagChartExtension D}
    (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (Y' : StableChartData A E')
    (κ d κ' d' j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ) :
    (stablePresentation X C word Y κ d).transitionDegree j hj α cut =
      (stablePresentation X C word Y' κ' d').transitionDegree j hj α cut := by
  unfold FlagPresentation.transitionDegree FlagPresentation.matchExponentBound
  rw [stablePresentation_matches_toFinset X C word Y Y' κ d κ' d' j hj.le α]
  rfl

/-- One degree of the transition on the restricted chart is that on the base chart. -/
theorem stableDegreeTransition_eq_base (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (t : TransitionRequest m)
    (terms : Finset ℝ) (d : ℕ) (x : ComplexSpace (n + k)) :
    stableDegreeTransition X C word A t terms d x =
      (stableBasePres X C word A (stableCharge A t.prefixValues) d).extract t.band.val t.band.isLt.le
          t.prefixValues x -
        ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (stableBaseExtension D) x ⟨t.band.val, t.band.isLt⟩) *
          (stableBasePres X C word A (stableCharge A t.prefixValues) d).extract (t.band.val + 1) t.band.isLt
            (Fin.snoc t.prefixValues a) x := rfl

/-- **Jets of a finite degree sum of transitions.** For a band `j` after the leading node and a degree
bound `D`, every function agreeing, on the points of the wide domains of bands `j` and `j + 1` whose
ordinary part lies in the plan room, with the sum over the degrees `d ≤ D` of the one-degree
transitions has all requested independent derivatives bounded by `K exp (-budget Re Z_j)` on the
fringe, beyond a threshold of family expressions. Source: `07-regular.tex:478–509,535–557`. -/
theorem stable_degreeSum_jets (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hj : stableLeadNode A < t.band) (Dg : ℕ) (f : ComplexSpace (n + k) → ℂ)
    (hf : Set.EqOn f (fun x => ∑ d ∈ Finset.range (Dg + 1),
        stableDegreeTransition X C word A t ((stableRequestPlan X C hC A word R').truncation t ht).terms d x)
      {x | x ∈ stableWideDomain X C word (stableChartData A) t.band.val ∧
        x ∈ stableWideDomain X C word (stableChartData A) (t.band.val + 1) ∧
        complexOrdinaryPart x ∈ stableInitialPlanRoom X C hC A word R'}) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word' f ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set jn : ℕ := t.band.val with hjn_def
  have hjn : jn < m := t.band.isLt
  set α := t.prefixValues with hαdef
  set κ := stableCharge A α with hκ
  set cut : ℝ := max 0 t.budget + 1 with hcut
  have hcut1 : 1 ≤ cut := by rw [hcut]; linarith [le_max_left 0 t.budget]
  set terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms with hterms
  set W0 := (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working with hW0
  set Yb := stableBaseChartData A with hYb
  set Ω : Set (ComplexSpace (n + k)) := {x | x ∈ stableWideDomain X C word (stableChartData A) jn ∧
      x ∈ stableWideDomain X C word (stableChartData A) (jn + 1) ∧
      complexOrdinaryPart x ∈ stablePlanRoom X C hC A word W0} with hΩ
  -- per-degree constants
  have hdeg := fun d : ℕ => stable_degreeTransition_bound X C word A jn hjn α κ d cut
  choose Cst ρd Md hCst0 hρd0 hρd1 hMd0 hbd using hdeg
  have hne : (Finset.range (Dg + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos Dg)⟩
  set ρ : ℝ := (Finset.range (Dg + 1)).inf' hne ρd with hρdef
  have hρpos : 0 < ρ := (Finset.lt_inf'_iff hne).mpr fun d _ => hρd0 d
  have hρle : ∀ d ∈ Finset.range (Dg + 1), ρ ≤ ρd d := fun d hd => Finset.inf'_le ρd hd
  have hρ1 : ρ ≤ 1 := (hρle 0 (Finset.mem_range.mpr (Nat.succ_pos Dg))).trans (hρd1 0)
  -- the clock bound and the argument size
  have hρc : 0 < stableChartRadius A := stableChartRadius_pos A
  have h2ρc : 0 < 2 * stableChartRadius A := by linarith
  have hball4 : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    rw [show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
    exact ball_stableChartRadius A
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρc hball4
  set K₀' : ℝ := max K₀ 0 with hK₀'
  set Sr : ℝ := ∑ l, |stableRatioCoeff A l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK₀'0 : 0 ≤ K₀' := le_max_right _ _
  set δ : ℝ := min (ρ / 4) (1 / (8 * (Sr + K₀' + 1))) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos one_pos (by linarith))
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδΘ : (Sr + K₀') * δ ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * (Sr + K₀' + 1)) := min_le_right _ _
    have h2 : (Sr + K₀') * δ ≤ (Sr + K₀' + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    have h3 : (Sr + K₀' + 1) * δ ≤ (Sr + K₀' + 1) * (1 / (8 * (Sr + K₀' + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hne : Sr + K₀' + 1 ≠ 0 := ne_of_gt (by linarith)
    have h4 : (Sr + K₀' + 1) * (1 / (8 * (Sr + K₀' + 1))) = 1 / 8 := by field_simp
    linarith
  -- the fringe ball and the thresholds
  obtain ⟨C₀, ε₁, Rr, ε, Kc, Wc, hC₀, hε₁, hε₁1, hRr2, hε, hKc, hWc, hballF⟩ :=
    stable_fringeBall X C hC A word R' t.band δ hδpos
  obtain ⟨H₀, hH₀, hfr⟩ := stable_bandFringe X C hC A word R' T seed t.sign t.band Rr ε hε
  -- the exponent count and the side weight
  set mass : ℝ := ∑ s : Fin (m + 3), ∑ l, |stableExponent A s l| with hmass
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set sWp : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight with hsWp
  have hsWp : 0 < sWp := (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  set θ : ℝ := mass / sWp with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hmass0 hsWp.le
  set Nw : ℕ := (stableBasePres X C word A κ 0).matchDegree jn hjn.le α +
    (stableBasePres X C word A κ 0).transitionDegree jn hjn α cut + 1 with hNw
  have hNd : ∀ d, (stableBasePres X C word A κ d).matchDegree jn hjn.le α +
      (stableBasePres X C word A κ d).transitionDegree jn hjn α cut + 1 = Nw := by
    intro d
    rw [hNw, stablePresentation_matchDegree_eq X C word Yb Yb κ d κ 0 jn hjn.le α,
      stablePresentation_transitionDegree_eq X C word Yb Yb κ d κ 0 jn hjn α cut]
  have hθN : θ * Nw ≤ 1 / 4 := by
    have hcount : stableTransitionCount X word A t = (Nw : ℝ) := by
      unfold stableTransitionCount
      rw [hNw, stablePresentation_matchDegree_eq X C word (stableChartData A) Yb 0 0 κ 0 jn hjn.le α,
        stablePresentation_transitionDegree_eq X C word (stableChartData A) Yb 0 0 κ 0 jn hjn α cut]
      norm_cast
    have hmem : t ∈ W0.transitions := ht
    have hfold := le_foldr_max_of_mem (stableTransitionCount X word A) hmem
    have hsw := stableRequestPlan_transitionSideWeight X C hC A word R'
    unfold stableTransitionSideWeight at hsw
    rw [hcount] at hfold
    have hN0 : (0 : ℝ) ≤ Nw := Nat.cast_nonneg _
    have hbig : 4 * (1 + (Nw : ℝ)) * (1 + mass) ≤ sWp := by
      have h1 : 4 * (1 + (Nw : ℝ)) * (1 + mass) ≤
          4 * (1 + W0.transitions.foldr (fun t s => max (stableTransitionCount X word A t) s) 0) *
            (1 + mass) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      exact h1.trans hsw
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ hsWp]
    nlinarith
  -- constants of the final bound
  set card : ℕ → ℝ := fun d => (((stableBasePres X C word A κ d).droppedPairs jn hjn α cut
    ((stableBasePres X C word A κ d).transitionDegree jn hjn α cut)).card : ℝ) with hcard
  set Kdeg : ℝ := ∑ d ∈ Finset.range (Dg + 1), Cst d * Md d * card d with hKdeg
  have hKdeg0 : 0 ≤ Kdeg :=
    Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hCst0 d) (hMd0 d)) (Nat.cast_nonneg _)
  set Cw : ℝ := (Wc / ρ) ^ Nw with hCw
  have hCw0 : 0 ≤ Cw := pow_nonneg (div_nonneg (by linarith) hρpos.le) _
  set nmax : ℕ := (stableRequestPlan X C hC A word R').working.derivatives.sup List.length with hnmax
  set Pexp : ℕ := 2 * ((m + 1) * nmax) with hPexp
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_pow_mul_exp_neg_bound Pexp (by norm_num : (0 : ℝ) < 1 / 4)
  set Cr : ℝ := (((nmax : ℝ) + 1) / ε₁) ^ nmax * C₀ ^ ((m + 1) * nmax) with hCr
  have hCr0 : 0 ≤ Cr := mul_nonneg (pow_nonneg (div_nonneg (by positivity) hε₁.le) _)
    (pow_nonneg (by linarith) _)
  set Kfin : ℝ := Kdeg * Cw * Real.exp cut * Cr * Kabs with hKfin
  refine ⟨Kfin, H₀, hH₀, ?_⟩
  intro Knew H hKnew hHH i word' hword z hz hready
  have hready₀ : H₀.Ready (T.test i).path z.re := fun e he => hready e (hHH e he)
  obtain ⟨hscale, hReGe, hside, hsw, hratio, hnorm, hplan⟩ := hfr i z hz hready₀
  set x₀ : ComplexSpace (n + k) := (T.test i).input z with hx₀
  set Rej : ℝ := (flagScales (stableChartExtension A) x₀ t.band).re with hRej
  have hRej2 : 2 ≤ Rej := hRr2.trans (hReGe t.band le_rfl)
  have hRej0 : 0 ≤ Rej := by linarith
  set r : ℝ := ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) with hr
  have hCW1 : 1 ≤ C₀ * Rej ^ 2 := by
    have h1 : (1 : ℝ) ≤ Rej ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C₀ * Rej ^ 2 := mul_le_mul hC₀ h1 zero_le_one (by linarith)
  have hrpos : 0 < r := div_pos hε₁ (pow_pos (by linarith) _)
  have hr1 : r ≤ ε₁ := by
    rw [hr, div_le_iff₀ (pow_pos (by linarith) _)]
    exact le_mul_of_one_le_right hε₁.le (one_le_pow₀ hCW1)
  have hfacts := hballF x₀ (T.test i).geometry.sideWeight hsw hReGe hside hratio hnorm hplan
  -- facts at the points of the ball
  set Wsh : ℝ := Wc * Real.exp (θ * Rej) with hWsh
  have hWsh1 : 1 ≤ Wsh := by
    have h1 : 1 ≤ Real.exp (θ * Rej) := Real.one_le_exp (mul_nonneg hθ0 hRej0)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Wc * Real.exp (θ * Rej) := mul_le_mul hWc h1 zero_le_one (by linarith)
  have hpt : ∀ x ∈ Metric.ball x₀ r,
      complexOrdinaryPart x ∈ Yb.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * stableChartRadius A) ∧
      stableBoundedPointAt Yb (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖Yb.clock.value (complexOrdinaryPart x)‖ ≤ K₀' ∧
      Rej - 1 ≤ (flagScales (stableBaseExtension D) x t.band).re ∧
      (∀ s : Fin (m + 3), jn ≤ flagFirstIndex (stableExponent A s) →
        ‖(stableBasePres X C word A 0 0).argument s x‖ ≤ δ) ∧
      (∀ s : Fin (m + 3), ‖(stableBasePres X C word A 0 0).shifted (jn + 1) s x‖ ≤ Wsh) := by
    intro x hx
    have hxd : ‖x - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
    obtain ⟨hdom, hball2, hbox, -, hsmove, hargs, hsh⟩ := hfacts x hxd
    have hclock : ‖Yb.clock.value (complexOrdinaryPart x)‖ ≤ K₀' :=
      (hK₀ _ (StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom hball2)).trans (le_max_left _ _)
    have hRex : Rej - 1 ≤ (flagScales (stableBaseExtension D) x t.band).re := by
      have h := hsmove t.band le_rfl
      have h' : |(flagScales (stableBaseExtension D) x t.band).re - (flagScales (stableBaseExtension D) x₀ t.band).re| ≤ ε₁ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans h
      have := (abs_le.mp h').1
      have hEq : (flagScales (stableBaseExtension D) x₀ t.band).re = Rej := rfl
      linarith
    exact ⟨hdom, hball2, hbox, hclock, hRex, hargs, fun s => hsh s⟩
  -- the pointwise transition bound on the ball
  set g : ComplexSpace (n + k) → ℂ := fun x =>
    ∑ d ∈ Finset.range (Dg + 1), stableDegreeTransition X C word A t terms d x with hg
  have hcover : ∀ d a, a < cut →
      (∃ β, (stableBasePres X C word A κ d).Matches (jn + 1) hjn (Fin.snoc α a) β) → a ∈ terms :=
    fun d a ha hβ => stable_term_of_match X C hC word R' t ht κ d a ha hβ
  have htermsLt : ∀ a ∈ terms, a < cut := fun a ha =>
    (stableRequestPlan X C hC A word R').truncation_terms t ht a ha
  have hgbound : ∀ x ∈ Metric.ball x₀ r,
      ‖g x‖ ≤ Kdeg * Cw * Real.exp (θ * Nw * Rej) * Real.exp cut * Real.exp (-(cut * Rej)) := by
    intro x hx
    obtain ⟨hdom, hball2, hbox, -, hRex, hargs, hsh⟩ := hpt x hx
    have hRex0 : 0 ≤ (flagScales (stableBaseExtension D) x t.band).re := by linarith
    have hdrop : ∀ d, ∀ p ∈ (stableBasePres X C word A κ d).droppedPairs jn hjn α cut
        ((stableBasePres X C word A κ d).transitionDegree jn hjn α cut),
        ‖Complex.exp (-((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) : ℂ) *
          flagScales (stableBaseExtension D) x ⟨jn, hjn⟩)‖ ≤ Real.exp cut * Real.exp (-(cut * Rej)) := by
      intro d p hp
      have hc := (FlagPresentation.extract_transition_bound (stableBasePres X C word A κ d) jn hjn α cut).1 p hp
      rw [show (⟨jn, hjn⟩ : Fin m) = t.band from rfl, Complex.norm_exp]
      have hre : (-((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) : ℂ) *
          flagScales (stableBaseExtension D) x t.band).re =
          -((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2)) * (flagScales (stableBaseExtension D) x t.band).re := by
        simp [Complex.mul_re]
      rw [hre, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : cut * (flagScales (stableBaseExtension D) x t.band).re ≤
          (stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) * (flagScales (stableBaseExtension D) x t.band).re :=
        mul_le_mul_of_nonneg_right hc hRex0
      have h2 : cut * (Rej - 1) ≤ cut * (flagScales (stableBaseExtension D) x t.band).re :=
        mul_le_mul_of_nonneg_left hRex (by linarith)
      nlinarith
    have hT : ∀ d ∈ Finset.range (Dg + 1), ‖stableDegreeTransition X C word A t terms d x‖ ≤
        Cst d * Md d * card d * (Cw * Real.exp (θ * Nw * Rej)) * (Real.exp cut * Real.exp (-(cut * Rej))) := by
      intro d hd
      rw [stableDegreeTransition_eq_base]
      have hb := hbd d terms htermsLt (hcover d) x Wsh hWsh1 hdom hball2 hbox
        (fun s hs => by
          have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
            have : ¬ flagFirstIndex (stableExponent A s) < jn + 1 := hs
            omega
          exact (hargs s hfi).trans (hδρ.trans (by linarith [hρle d hd, hρd0 d])))
        (fun s hs => by
          have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
            have : flagFirstIndex (stableExponent A s) = jn := hs
            omega
          exact (hargs s hfi).trans (hδρ.trans (by linarith [hρle d hd])))
        hsh
      rw [hNd d] at hb
      refine hb.trans ?_
      have hsum : ∑ p ∈ (stableBasePres X C word A κ d).droppedPairs jn hjn α cut
          ((stableBasePres X C word A κ d).transitionDegree jn hjn α cut),
          ‖Complex.exp (-((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) : ℂ) *
            flagScales (stableBaseExtension D) x ⟨jn, hjn⟩)‖ ≤ card d * (Real.exp cut * Real.exp (-(cut * Rej))) := by
        refine (Finset.sum_le_sum (hdrop d)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hpow : (Wsh / ρd d) ^ Nw ≤ Cw * Real.exp (θ * Nw * Rej) := by
        have h1 : Wsh / ρd d ≤ Wsh / ρ := div_le_div_of_nonneg_left (by linarith) hρpos (hρle d hd)
        have h2 : (Wsh / ρd d) ^ Nw ≤ (Wsh / ρ) ^ Nw :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (hρd0 d).le) h1 Nw
        have h3 : (Wsh / ρ) ^ Nw = Cw * Real.exp (θ * Nw * Rej) := by
          rw [hWsh, hCw, mul_div_right_comm, mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
        exact h2.trans h3.le
      have hc0 : 0 ≤ Cst d * Md d := mul_nonneg (hCst0 d) (hMd0 d)
      have hs0 : 0 ≤ ∑ p ∈ (stableBasePres X C word A κ d).droppedPairs jn hjn α cut
          ((stableBasePres X C word A κ d).transitionDegree jn hjn α cut),
          ‖Complex.exp (-((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) : ℂ) *
            flagScales (stableBaseExtension D) x ⟨jn, hjn⟩)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc Cst d * Md d * (Wsh / ρd d) ^ Nw *
            ∑ p ∈ (stableBasePres X C word A κ d).droppedPairs jn hjn α cut
              ((stableBasePres X C word A κ d).transitionDegree jn hjn α cut),
              ‖Complex.exp (-((stableBasePres X C word A κ d).nodeExponent jn hjn (p.1 + p.2) : ℂ) *
                flagScales (stableBaseExtension D) x ⟨jn, hjn⟩)‖
          ≤ Cst d * Md d * (Cw * Real.exp (θ * Nw * Rej)) *
              (card d * (Real.exp cut * Real.exp (-(cut * Rej)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hc0) hsum hs0
              (mul_nonneg hc0 (mul_nonneg hCw0 (Real.exp_pos _).le))
        _ = Cst d * Md d * card d * (Cw * Real.exp (θ * Nw * Rej)) *
              (Real.exp cut * Real.exp (-(cut * Rej))) := by ring
    calc ‖g x‖ ≤ ∑ d ∈ Finset.range (Dg + 1), ‖stableDegreeTransition X C word A t terms d x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.range (Dg + 1), Cst d * Md d * card d * (Cw * Real.exp (θ * Nw * Rej)) *
            (Real.exp cut * Real.exp (-(cut * Rej))) := Finset.sum_le_sum hT
      _ = Kdeg * Cw * Real.exp (θ * Nw * Rej) * Real.exp cut * Real.exp (-(cut * Rej)) := by
          rw [hKdeg, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
  -- analyticity of `g` on the ball
  have hroom : ∀ x ∈ Metric.ball x₀ r, ∀ (κ' d : ℕ) (j' : ℕ), jn ≤ j' →
      x ∈ (stableBasePres X C word A κ' d).extractDomain j' := by
    intro x hx κ' d j' hj'
    obtain ⟨hdom, -, hbox, hclock, -, hargs, -⟩ := hpt x hx
    refine ⟨hdom, hdom, ?_, ?_⟩
    · show stableBoundedPointAt Yb (complexOrdinaryPart x) ∈
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
      obtain ⟨g1, g2⟩ := hbox
      refine ⟨?_, ?_⟩
      · linarith [norm_nonneg (stableBoundedPointAt Yb (complexOrdinaryPart x)).1]
      · linarith [norm_nonneg ((stableBoundedPointAt Yb (complexOrdinaryPart x)).2 -
          complexify S.parameterCenter)]
    · have hcoords : ∀ s, ‖((stableBasePres X C word A κ' d).pointAt j' x).1 s‖ ≤ δ := by
        intro s
        unfold FlagPresentation.pointAt
        by_cases hE : (stableBasePres X C word A κ' d).Early j' s
        · simp only [hE, if_true, norm_zero]
          exact hδpos.le
        · simp only [hE, if_false]
          have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
            have : ¬ flagFirstIndex (stableExponent A s) < j' := hE
            omega
          exact hargs s hfi
      have hΘ := norm_stableTheta_le Yb ((stableBasePres X C word A κ' d).pointAt j' x) δ K₀' hcoords hclock
      rw [← hSr] at hΘ
      linarith
  have hana : AnalyticOnNhd ℂ g (Metric.ball x₀ r) := by
    intro x hx
    have hEdom : complexOrdinaryPart x ∈ (stableBaseExtension D).domain := (hpt x hx).1.1.1
    show AnalyticAt ℂ (fun y => ∑ d ∈ Finset.range (Dg + 1), stableDegreeTransition X C word A t terms d y) x
    refine Finset.analyticAt_fun_sum _ fun d _ => ?_
    show AnalyticAt ℂ (fun y => (stableBasePres X C word A κ d).extract jn hjn.le α y -
          ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (stableBaseExtension D) y ⟨jn, hjn⟩) *
            (stableBasePres X C word A κ d).extract (jn + 1) hjn (Fin.snoc α a) y) x
    apply AnalyticAt.sub
    · exact (stableBasePres X C word A κ d).analyticOnNhd_extract jn hjn.le α x
        (hroom x hx κ d jn le_rfl)
    · refine Finset.analyticAt_fun_sum terms fun a _ => ?_
      apply AnalyticAt.mul
      · apply AnalyticAt.cexp
        apply AnalyticAt.mul
        · exact analyticAt_const
        · exact analyticOnNhd_flagScales (stableBaseExtension D) ⟨jn, hjn⟩ x hEdom
      · exact (stableBasePres X C word A κ d).analyticOnNhd_extract (jn + 1) hjn (Fin.snoc α a) x
          (hroom x hx κ d (jn + 1) (Nat.le_succ jn))
  -- the transition agrees with `g` near `x₀`
  have hΩopen : IsOpen Ω := by
    have h1 : IsOpen (stableWideDomain X C word (stableChartData A) jn) :=
      FlagPresentation.isOpen_extractDomain (stableWidePresentation X C word (stableChartData A) 0 0) jn
    have h2 : IsOpen (stableWideDomain X C word (stableChartData A) (jn + 1)) :=
      FlagPresentation.isOpen_extractDomain (stableWidePresentation X C word (stableChartData A) 0 0) (jn + 1)
    have h3 : IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ stablePlanRoom X C hC A word W0} :=
      (isOpen_stablePlanRoom X C hC A word W0).preimage (continuous_pi fun i => continuous_apply _)
    exact h1.inter (h2.inter h3)
  have hx₀Ω : x₀ ∈ Ω := by
    have hx₀ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hrpos
    obtain ⟨-, -, -, hclock, -, hargs, -⟩ := hpt x₀ hx₀ball
    have hbox0 : complexOrdinaryPart x₀ ∈ stableBoxRoom B (stableChartData A) := hplan.1
    have hwide : ∀ j', jn ≤ j' → x₀ ∈ stableWideDomain X C word (stableChartData A) j' := by
      intro j' hj'
      refine ⟨hbox0.1, hbox0.1, ?_, ?_⟩
      · show stableBoundedPointAt (stableChartData A) (complexOrdinaryPart x₀) ∈
          stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
        have hm0 : 0 ≤ stableBoxMargin B A := le_max_left 0 _
        obtain ⟨g1, g2⟩ := hbox0.2
        have := B.input_positive
        have := B.parameter_positive
        refine ⟨?_, ?_⟩ <;> linarith
      · have hcoords : ∀ s, ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j' x₀).1 s‖ ≤ δ := by
          intro s
          unfold FlagPresentation.pointAt
          by_cases hE : (stablePresentation X C word (stableChartData A) 0 0).Early j' s
          · simp only [hE, if_true, norm_zero]
            exact hδpos.le
          · simp only [hE, if_false]
            have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
              have : ¬ flagFirstIndex (stableExponent A s) < j' := hE
              omega
            exact hargs s hfi
        have hΘ := norm_stableTheta_le (stableChartData A)
          ((stablePresentation X C word (stableChartData A) 0 0).pointAt j' x₀) δ K₀' hcoords hclock
        rw [← hSr] at hΘ
        linarith
    exact ⟨hwide jn le_rfl, hwide (jn + 1) (Nat.le_succ jn), hplan⟩
  have hEq : Set.EqOn f g Ω := fun x hx => hf hx
  rw [complexIndependentJet_eqOn_of_isOpen hΩopen hEq word' hx₀Ω]
  -- Cauchy estimates
  have hlen : word'.length ≤ nmax := Finset.le_sup hword
  set δc : ℝ := r / ((nmax : ℝ) + 1) with hδc
  have hδcpos : 0 < δc := div_pos hrpos (by positivity)
  have hballδ : x₀ ∈ Metric.ball x₀ (r - (word'.length : ℝ) * δc) := by
    rw [Metric.mem_ball, dist_self]
    have hprod : (word'.length : ℝ) * δc ≤ (nmax : ℝ) * δc :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hδcpos.le
    have hlt : (nmax : ℝ) * δc < r := by
      rw [hδc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  set Mball : ℝ := Kdeg * Cw * Real.exp (θ * Nw * Rej) * Real.exp cut * Real.exp (-(cut * Rej)) with hMball
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := g) (x := x₀) (R := r) (M := Mball) hana hgbound word' hδcpos hballδ
  have hMball0 : 0 ≤ Mball := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKdeg0 hCw0)
    (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
  -- the polynomial Cauchy loss
  have hloss : 1 / δc ^ word'.length ≤ Cr * (1 + Rej) ^ Pexp := by
    have hq1 : 1 ≤ ((nmax : ℝ) + 1) / r := by
      rw [one_le_div hrpos]
      linarith [hr1, hε₁1, (Nat.cast_nonneg nmax : (0 : ℝ) ≤ nmax)]
    have h1 : 1 / δc ^ word'.length = (((nmax : ℝ) + 1) / r) ^ word'.length := by
      rw [hδc, one_div, ← inv_pow, inv_div]
    have h2 : (((nmax : ℝ) + 1) / r) ^ word'.length ≤ (((nmax : ℝ) + 1) / r) ^ nmax :=
      pow_le_pow_right₀ hq1 hlen
    have h3 : ((nmax : ℝ) + 1) / r = ((nmax : ℝ) + 1) / ε₁ * (C₀ * Rej ^ 2) ^ (m + 1) := by
      rw [hr, div_div_eq_mul_div]
      ring
    have h4 : (((nmax : ℝ) + 1) / r) ^ nmax = Cr * (Rej ^ (2 * ((m + 1) * nmax))) := by
      rw [h3, mul_pow, ← pow_mul, mul_pow, ← pow_mul, hCr]
      ring
    have h5 : Rej ^ (2 * ((m + 1) * nmax)) ≤ (1 + Rej) ^ Pexp := by
      rw [hPexp]
      exact pow_le_pow_left₀ hRej0 (by linarith) _
    rw [h1]
    calc (((nmax : ℝ) + 1) / r) ^ word'.length ≤ (((nmax : ℝ) + 1) / r) ^ nmax := h2
      _ = Cr * Rej ^ (2 * ((m + 1) * nmax)) := h4
      _ ≤ Cr * (1 + Rej) ^ Pexp := mul_le_mul_of_nonneg_left h5 hCr0
  have hfinal : ‖complexIndependentJet word' g x₀‖ ≤ Kfin * Real.exp (-t.budget * Rej) := by
    have hstep1 : ‖complexIndependentJet word' g x₀‖ ≤ Mball * (Cr * (1 + Rej) ^ Pexp) := by
      refine hcauchy.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hloss hMball0
    have habs := hKabs Rej hRej0
    have hexp : Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) * (Real.exp (-(1 / 4 * Rej)))⁻¹ ≤
        Real.exp (-t.budget * Rej) := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hθNR : θ * Nw * Rej ≤ 1 / 4 * Rej := mul_le_mul_of_nonneg_right hθN hRej0
      have hb : t.budget * Rej ≤ (cut - 1 / 2) * Rej := by
        apply mul_le_mul_of_nonneg_right _ hRej0
        rw [hcut]
        linarith [le_max_right 0 t.budget]
      nlinarith
    have hE : 0 < Real.exp (-(1 / 4 * Rej)) := Real.exp_pos _
    have hpos1 : (1 + Rej) ^ Pexp ≤ Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹ := by
      rw [le_mul_inv_iff₀ hE]
      exact habs
    calc ‖complexIndependentJet word' g x₀‖ ≤ Mball * (Cr * (1 + Rej) ^ Pexp) := hstep1
      _ ≤ Mball * (Cr * (Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos1 hCr0) hMball0
      _ = Kdeg * Cw * Real.exp cut * Cr * Kabs *
            (Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) * (Real.exp (-(1 / 4 * Rej)))⁻¹) := by
          rw [hMball]
          ring
      _ ≤ Kdeg * Cw * Real.exp cut * Cr * Kabs * Real.exp (-t.budget * Rej) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKdeg0 hCw0)
            (Real.exp_pos _).le) hCr0) hKabs0)
      _ = Kfin * Real.exp (-t.budget * Rej) := by rw [hKfin]
  have hscaleRe : (((T.test i).geometry.determination t.sign t.band).scale t.band z).re = Rej := by
    rw [← hscale t.band]
  rw [hscaleRe]
  exact hfinal.trans (mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le)

/-- **Transitions after the first index of the inverse leading clock.** For `σ(i) < j`, the
transition remainders of the stable jet at present labels of band `j` have all requested
independent derivatives bounded by `K exp (-budget Re Z_j)` on the fringe, beyond a threshold
of family expressions. Source: `07-regular.tex:478–509,535–557`. -/
theorem stable_laterTransition_jets_late (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : stableInverseIndex A < t.band.val) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms with hterms
  set W0 := (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working with hW0
  have hchild : ∀ c ∈ terms,
      ¬ labelAbsent (stableTree X C A word) t.sign (PacketLabel.child t.band t.prefixValues c) := fun c hc =>
    not_labelAbsent_child _ t.sign t.band t.prefixValues c
      ((((stableRequestPlan X C hC A word R').truncation t ht).exact_terms c).mp hc).1
  have hWl : ∀ c ∈ terms, W0.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues c) := fun c hc =>
    initialPlan_childRequested (stableCore X C hC A word) R' t ht c hc
  obtain ⟨Dg, hDg⟩ := stable_transition_range X C hC word W0 t terms hj hσ hpres hchild hWl
    {x | x ∈ stableWideDomain X C word (stableChartData A) t.band.val ∧
      x ∈ stableWideDomain X C word (stableChartData A) (t.band.val + 1) ∧
      complexOrdinaryPart x ∈ stablePlanRoom X C hC A word W0}
    (fun x hx => hx.1) (fun x hx => hx.2.1) (fun _ x hx => hx.2.2)
  exact stable_degreeSum_jets X C hC A word R' T seed t ht hj Dg _ (fun x hx => hDg x hx)

end Hilbert16.OneRateLayers
