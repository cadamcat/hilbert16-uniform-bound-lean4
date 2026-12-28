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
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.FrozenTransitionBound
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets.SmallTaylorCoeffFreeze
import Hilbert16.OneRateLayers.Pending.LaterTransitionLate
import Hilbert16.OneRateLayers.Pending.LaterTransitionRaw
import Hilbert16.OneRateLayers.Pending.LaterTransitionWeighted
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.ArgumentBounds
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.FringeGeometry
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionLate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.WeightedExtractBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableLeadIndex
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
set_option maxHeartbeats 40000000

/-!
# Transitions of a stable jet before the first index of the inverse leading clock

Between the leading node `i` and the first index `σ(i)` of `h₀ = q₀⁻¹` the prefix functions are
the inverse-clock series weighted by the real-analytic step at `p |q₀|`, the same for a prefix and
its children. Their transition is the weighted series of the one-degree transitions, each bounded
by its dropped monomials with `h₀` held at its value, so that the Gevrey sum converges. The
independent derivatives follow from the polarized weights on bidisks of radius
`ε / ((C W)^{m+1} (1 + |Z_i|))`, whose loss `(1 + |Z_i|)^N ≤ exp (C' Re Z_j / sideWeight)` is
absorbed by the side weight.

Source: `07-regular.tex:459–509,535–557`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- `2` is below `m + 3`. -/
theorem stableLaterTwoMod (m : ℕ) : (2 : ℕ) % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)

/-- The shift exponent of the inverse leading clock is the flag coefficient of the leading node. -/
theorem stableLaterExponent_two {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D} :
    stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := by
  simp [stableExponent, stableLaterTwoMod]

/-- The ordinary factor of the inverse leading clock. -/
theorem stableLaterFactor_two {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    {E : FlagChartExtension D} (Y : StableChartData A E) (w : ComplexSpace n) :
    stableFactor Y (2 : Fin (m + 3)) w =
      Complex.exp (-E.background w (stableLeadNode A)) / (stableLeadCoeff A : ℂ) := by
  simp [stableFactor, stableLaterTwoMod]

/-- A small argument whose first index is not before the band is kept by the point of the band. -/
theorem stableLaterPointAt_fst (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} {E : FlagChartExtension D}
    (Y : StableChartData A E) (κ d : ℕ) (j : ℕ) (x : ComplexSpace (n + k)) (t : Fin (m + 3))
    (h : ¬ flagFirstIndex (stableExponent A t) < j) :
    ((stablePresentation X C word Y κ d).pointAt j x).1 t =
      (stablePresentation X C word Y κ d).argument t x := by
  have h' : ¬ (stablePresentation X C word Y κ d).Early j t := h
  unfold FlagPresentation.pointAt
  dsimp only
  rw [if_neg h']

/-- **Transitions before the first index of the inverse leading clock.** For `lead < j < σ(i)`, the
transition remainders of the stable jet at present labels of band `j` have all requested independent
derivatives bounded by `K exp (-budget Re Z_j)` on the fringe, beyond a threshold of family
expressions. Source: `07-regular.tex:459–509,535–557`. -/
theorem stable_laterTransition_jets_weighted (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : stableLeadNode A < t.band) (hσ : t.band.val < stableInverseIndex A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set jn : ℕ := t.band.val with hjn_def
  have hjn : jn < m := t.band.isLt
  have hσm : stableInverseIndex A < m := (stableInverseIndex_bounds A).2
  have hj1 : jn + 1 < m := by omega
  have hlj : (stableLeadNode A).val < jn := hj
  have hσle : jn ≤ stableInverseIndex A := hσ.le
  set α := t.prefixValues with hαdef
  set κ := stableCharge A α with hκ
  set cut : ℝ := max 0 t.budget + 1 with hcut
  have hcut1 : 1 ≤ cut := by rw [hcut]; linarith [le_max_left 0 t.budget]
  set terms := ((stableRequestPlan X C hC A word R').truncation t ht).terms with hterms
  set W0 := (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working with hW0
  set Yb := stableBaseChartData A with hYb
  have hA0 : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  have hρc : 0 < stableChartRadius A := stableChartRadius_pos A
  have h2ρc : 0 < 2 * stableChartRadius A := by linarith
  have hball4 : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ Yb.ordinaryDomain := by
    rw [show 2 * (2 * stableChartRadius A) = 4 * stableChartRadius A by ring]
    exact ball_stableChartRadius A
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound Yb h2ρc hball4
  set K₀' : ℝ := max K₀ 0 with hK₀'
  have hK₀'0 : 0 ≤ K₀' := le_max_right _ _
  obtain ⟨Kfac, hKfac⟩ := exists_stableFactor_restrict_bound Yb h2ρc hball4
  set Kf' : ℝ := max Kfac 0 with hKf'
  have hKf'0 : 0 ≤ Kf' := le_max_right _ _
  have hballE : Metric.ball (complexify b) (2 * (2 * stableChartRadius A)) ⊆ (stableBaseExtension D).domain :=
    fun w hw => (hball4 hw).1.1
  obtain ⟨K_B, hK_B⟩ := exists_background_ball_bound (stableBaseExtension D) h2ρc hballE
  set Sr : ℝ := ∑ l, |stableRatioCoeff A l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Y2 := Yb.restrict (2 * stableChartRadius A) h2ρc with hY2
  -- children and the transition as parent minus children
  have hchild : ∀ c ∈ terms,
      ¬ labelAbsent (stableTree X C A word) t.sign (PacketLabel.child t.band α c) := fun c hc =>
    not_labelAbsent_child _ t.sign t.band α c
      ((((stableRequestPlan X C hC A word R').truncation t ht).exact_terms c).mp hc).1
  have hκc : ∀ c : ℝ, stableCharge A (Fin.snoc α c : Space (jn + 1)) = κ := fun c =>
    stableCharge_snoc_of_lead_lt A α c hlj
  have htr : ∀ x, stableTransitionFun X C A word t terms x =
      stablePrefixValue X C word (stableChartData A) jn hjn.le α x -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
          stablePrefixValue X C word (stableChartData A) (jn + 1) hj1.le (Fin.snoc α c) x := by
    intro x
    unfold stableTransitionFun
    rw [stableRawFun_of_later_parent X C A word t hpres hj]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [stableRawFun_of_later_child X C A word t c (hchild c hc) hj (by omega)]
  -- weights and the Gevrey sum
  set pκ : ℝ := stableProportion X C word κ with hpκ
  obtain ⟨hp0, hpG⟩ := stableProportion_pos X C word κ
  set Gg : ℝ := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose with hGg
  have hGg0 : 0 < Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  obtain ⟨S₀, hS₀0, hS₀⟩ := gevrey_step_sum Gg pκ 1 0 hGg0 hp0 hpG one_pos
  -- motion of the leading scale
  obtain ⟨C₁, hC₁, hlead⟩ := stableLeadScale_motion_rel A (stableBaseExtension D) jn hσle
  obtain ⟨C₀', hC₀', hmot'⟩ := stableLatePoint_motion (D := D) A
  have hpA : 0 < pκ * stableLeadCoeff A := mul_pos hp0 hA0
  have hden2 : 0 < 12 * (pκ * stableLeadCoeff A + 1) * C₁ :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hC₁
  set ε₂ : ℝ := min 1 (min (1 / C₁) (Real.pi / (12 * (pκ * stableLeadCoeff A + 1) * C₁))) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min one_pos (lt_min (div_pos one_pos hC₁) (div_pos Real.pi_pos hden2))
  have hε₂1 : ε₂ ≤ 1 := min_le_left _ _
  have hε₂C : ε₂ * C₁ ≤ 1 := by
    have h : ε₂ ≤ 1 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    calc ε₂ * C₁ ≤ 1 / C₁ * C₁ := mul_le_mul_of_nonneg_right h hC₁.le
      _ = 1 := one_div_mul_cancel hC₁.ne'
  set El : ℝ := C₁ * ε₂ with hEl
  have hEl0 : 0 ≤ El := (mul_pos hC₁ hε₂pos).le
  have hEl1 : El ≤ 1 := by rw [hEl, mul_comm]; exact hε₂C
  have hElπ : 3 * (pκ * stableLeadCoeff A) * El ≤ Real.pi / 4 := by
    have h : ε₂ ≤ Real.pi / (12 * (pκ * stableLeadCoeff A + 1) * C₁) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : El ≤ Real.pi / (12 * (pκ * stableLeadCoeff A + 1)) := by
      calc El = C₁ * ε₂ := rfl
        _ ≤ C₁ * (Real.pi / (12 * (pκ * stableLeadCoeff A + 1) * C₁)) :=
            mul_le_mul_of_nonneg_left h hC₁.le
        _ = Real.pi / (12 * (pκ * stableLeadCoeff A + 1)) := by
            rw [mul_div_assoc', mul_comm C₁ Real.pi, mul_div_mul_right _ _ hC₁.ne']
    have hd : (0 : ℝ) < 12 * (pκ * stableLeadCoeff A + 1) := by linarith
    have h2 : 3 * (pκ * stableLeadCoeff A) * (Real.pi / (12 * (pκ * stableLeadCoeff A + 1))) ≤
        Real.pi / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hd]
      linarith only [Real.pi_pos]
    calc 3 * (pκ * stableLeadCoeff A) * El ≤
        3 * (pκ * stableLeadCoeff A) * (Real.pi / (12 * (pκ * stableLeadCoeff A + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Real.pi / 4 := h2
  -- the frozen room and the one-degree constant
  have hr₀den : 0 < 16 * (Sr + K₀' + 1) := by linarith
  set r₀ : ℝ := 1 / (16 * (Sr + K₀' + 1)) with hr₀
  have hr₀pos : 0 < r₀ := div_pos one_pos hr₀den
  have hr₀Θ : (Sr + K₀') * r₀ ≤ 1 / 16 := by
    have hne : Sr + K₀' + 1 ≠ 0 := ne_of_gt (by linarith)
    have h1 : (Sr + K₀') * r₀ ≤ (Sr + K₀' + 1) * r₀ := mul_le_mul_of_nonneg_right (by linarith) hr₀pos.le
    have h2 : (Sr + K₀' + 1) * r₀ = 1 / 16 := by rw [hr₀]; field_simp
    linarith
  have hr₀1 : r₀ ≤ 1 / 16 := by
    rw [hr₀, div_le_div_iff₀ hr₀den (by norm_num)]
    linarith
  set P₀ := stableBasePres X C word A κ 0 with hP₀
  set U : Set ((Fin P₀.count → ℂ) × ComplexSpace n) := {y | y ∈ P₀.room ∧
    y.2 ∈ Metric.ball (complexify b) (2 * stableChartRadius A) ∧ ∀ t, ‖y.1 t‖ < r₀} with hUdef
  have hUopen : IsOpen U := by
    have h2 : IsOpen {y : (Fin P₀.count → ℂ) × ComplexSpace n |
        y.2 ∈ Metric.ball (complexify b) (2 * stableChartRadius A)} :=
      Metric.isOpen_ball.preimage continuous_snd
    have h3 : IsOpen {y : (Fin P₀.count → ℂ) × ComplexSpace n | ∀ t, ‖y.1 t‖ < r₀} := by
      have he : {y : (Fin P₀.count → ℂ) × ComplexSpace n | ∀ t, ‖y.1 t‖ < r₀} =
          ⋂ t, {y : (Fin P₀.count → ℂ) × ComplexSpace n | ‖y.1 t‖ < r₀} := by
        ext y
        simp
      rw [he]
      exact isOpen_iInter_of_finite fun t =>
        isOpen_lt ((continuous_apply t).comp continuous_fst).norm continuous_const
    exact P₀.room_open.inter (h2.inter h3)
  obtain ⟨Cst, hCst0, hfroz⟩ := P₀.extract_transition_bound_frozen jn hjn α cut U hUopen
  set ρ : ℝ := r₀ / 4 with hρ
  have hρpos : 0 < ρ := div_pos hr₀pos (by norm_num)
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith
  have hden3 : 0 < 24 * stableLeadCoeff A * (El + 1) := mul_pos (mul_pos (by norm_num) hA0) (by linarith)
  set δ : ℝ := min (ρ / 4) (1 / (24 * stableLeadCoeff A * (El + 1))) with hδ
  have hδpos : 0 < δ := lt_min (div_pos hρpos (by norm_num)) (div_pos one_pos hden3)
  have hδρ : δ ≤ ρ / 4 := min_le_left _ _
  have hδZ : δ ≤ 1 / (24 * stableLeadCoeff A * (El + 1)) := min_le_right _ _
  have hδr₀ : δ ≤ r₀ := by linarith
  have hδΘ : (Sr + K₀') * δ ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left hδr₀ (by linarith : (0 : ℝ) ≤ Sr + K₀')
    linarith
  -- the fringe ball and the thresholds
  obtain ⟨C₀, ε₁, Rr, ε, Kc, Wc, hC₀, hε₁, hε₁1, hRr2, hε, hKc, hWc, hballF⟩ :=
    stable_fringeBall X C hC A word R' t.band δ hδpos
  obtain ⟨H₀, hH₀, hfr⟩ := stable_bandFringe X C hC A word R' T seed t.sign t.band Rr ε hε
  -- bidisk constants of the parent and of the children
  obtain ⟨C₀p, ε₀p, Mp, cp, hC₀p, hε₀p, -, -, hbP⟩ :=
    stablePrefixWeighted_bidisk X C word A t.band α hlj hσle (η := 1) one_pos
  have hbidC := fun c : ℝ => stablePrefixWeighted_bidisk X C word A ⟨jn + 1, hj1⟩
    (Fin.snoc α c : Space (jn + 1)) (show (stableLeadNode A).val < jn + 1 by omega) hσ (η := 1) one_pos
  choose C₀c ε₀c Mc cc hC₀c hε₀c hMc hcc hbC using hbidC
  set Eset : Finset ℝ := insert ε₀p (terms.image ε₀c) with hEset
  have hEne : Eset.Nonempty := Finset.insert_nonempty _ _
  set Emin : ℝ := Eset.min' hEne with hEmin
  have hEmin_pos : 0 < Emin := by
    rw [hEmin, Finset.lt_min'_iff]
    intro e he
    rw [hEset, Finset.mem_insert, Finset.mem_image] at he
    rcases he with rfl | ⟨c, _, rfl⟩
    · exact hε₀p
    · exact hε₀c c
  have hEmin_p : Emin ≤ ε₀p := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hEmin_c : ∀ c ∈ terms, Emin ≤ ε₀c c := fun c hc =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  set Cset : Finset ℝ := insert C₀p (terms.image C₀c) with hCset
  have hCne : Cset.Nonempty := Finset.insert_nonempty _ _
  set Cmax : ℝ := Cset.max' hCne with hCmax
  have hCmax_p : C₀p ≤ Cmax := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hCmax_c : ∀ c ∈ terms, C₀c c ≤ Cmax := fun c hc =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  set εall : ℝ := min (min ε₁ ε₂) Emin with hεall
  have hεall_pos : 0 < εall := lt_min (lt_min hε₁ hε₂pos) hEmin_pos
  have hεall1 : εall ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεall2 : εall ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεallE : εall ≤ Emin := min_le_right _ _
  set Call : ℝ := max (max C₀ C₀') Cmax with hCall
  have hCall0 : C₀ ≤ Call := (le_max_left _ _).trans (le_max_left _ _)
  have hCall0' : C₀' ≤ Call := (le_max_right _ _).trans (le_max_left _ _)
  have hCallM : Cmax ≤ Call := le_max_right _ _
  have hCall1 : 1 ≤ Call := hC₀.trans hCall0
  -- weighted extraction bounds (summability)
  obtain ⟨CbP, NbP, hCbP0, hextP⟩ := stableExtract_weighted_bound X C word Y2 κ jn hlj hσle hjn.le α hK₀
  have hextC := fun c : ℝ => stableExtract_weighted_bound X C word Y2 κ (jn + 1) (by omega) hσ hj1.le
    (Fin.snoc α c : Space (jn + 1)) hK₀
  choose CbC NbC hCbC0 hextC' using hextC
  obtain ⟨SP, -, hSP⟩ := gevrey_step_sum Gg pκ 1 NbP hGg0 hp0 hpG one_pos
  have hSC := fun c : ℝ => gevrey_step_sum Gg pκ 1 (NbC c) hGg0 hp0 hpG one_pos
  choose SC hSC0 hSC' using hSC
  -- the exponent count and the side weights
  set mass : ℝ := ∑ s : Fin (m + 3), ∑ l, |stableExponent A s l| with hmass
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set sWp : ℝ := (stableRequestPlan X C hC A word R').working.minimumSideWeight with hsWp
  have hsWp : 0 < sWp := (stableRequestPlan X C hC A word R').working.minimumSideWeight_positive
  set θ : ℝ := mass / sWp with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hmass0 hsWp.le
  set Nw : ℕ := P₀.matchDegree jn hjn.le α + P₀.transitionDegree jn hjn α cut + 1 with hNw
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
    have hNm : 0 ≤ (Nw : ℝ) * mass := mul_nonneg hN0 hmass0
    linarith only [hbig, hN0, hmass0, hNm]
  set nmax : ℕ := (stableRequestPlan X C hC A word R').working.derivatives.sup List.length with hnmax
  have hnmass : (nmax : ℝ) * θ ≤ 1 / 4 := by
    have hb := stableRequestPlan_budgetSideWeight X C hC A word R'
    unfold stableBudgetSideWeight at hb
    have hDL : maxDerivativeLength W0 = nmax := rfl
    rw [hDL] at hb
    have h1 := maxTransitionBudget_nonneg W0
    have h2 := maxPrefixMass_nonneg W0
    have h3 := stablePlanSideWeight_nonneg A
    have h4 := stablePresentationSideWeight_nonneg A
    have hp5 := prod_five_lower (2 + 2 * maxTransitionBudget W0) (1 + (nmax : ℝ)) (1 + maxPrefixMass W0)
      ((m : ℝ) + 3) (stablePlanSideWeight A + stablePresentationSideWeight A + mass) (by linarith)
      (by positivity) (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have hsix : 6 * ((nmax : ℝ) * mass) ≤ sWp := by
      have e1 : (nmax : ℝ) * mass ≤ (1 + (nmax : ℝ)) * (stablePlanSideWeight A +
          stablePresentationSideWeight A + mass) := by
        apply mul_le_mul (by linarith) (by linarith) hmass0 (by positivity)
      linarith
    rw [hθ, ← mul_div_assoc, div_le_iff₀ hsWp]
    linarith
  -- constants of the final bound
  set card₀ : ℝ := ((P₀.droppedPairs jn hjn α cut (P₀.transitionDegree jn hjn α cut)).card : ℝ) with hcard₀
  have hcard₀0 : 0 ≤ card₀ := Nat.cast_nonneg _
  set Qc : ℝ := ((κ : ℝ) + 1) * (1 + 2 * stableLeadCoeff A) ^ κ with hQc
  have hQc0 : 0 ≤ Qc := mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  set Cw : ℝ := (Wc / ρ) ^ Nw with hCw
  have hCw0 : 0 ≤ Cw := pow_nonneg (div_nonneg (by linarith) hρpos.le) _
  set Kp : ℝ := Cst * Qc * Cw * card₀ * Real.exp cut * S₀ with hKp
  have hKp0 : 0 ≤ Kp := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCst0 hQc0) hCw0)
    hcard₀0) (Real.exp_pos _).le) hS₀0
  set Pexp : ℕ := 2 * ((m + 1) * nmax) with hPexp
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_pow_mul_exp_neg_bound Pexp (by norm_num : (0 : ℝ) < 1 / 4)
  set Cr : ℝ := (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * Call ^ ((m + 1) * nmax) *
    (2 * Real.exp K_B) ^ nmax with hCr
  have hCr0 : 0 ≤ Cr := mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)
    (pow_nonneg (by linarith) _)) (pow_nonneg (by positivity) _)
  set Kfin : ℝ := Kp * Cr * Kabs with hKfin
  have hcover : ∀ d a, a < cut →
      (∃ β, (stableBasePres X C word A κ d).Matches (jn + 1) hjn (Fin.snoc α a) β) → a ∈ terms :=
    fun d a ha hβ => stable_term_of_match X C hC word R' t ht κ d a ha hβ
  have htermsLt : ∀ a ∈ terms, a < cut := fun a ha =>
    (stableRequestPlan X C hC A word R').truncation_terms t ht a ha
  have hexp2 : stableExponent A (2 : Fin (m + 3)) = F.coefficient (stableLeadNode A) := stableLaterExponent_two
  have hfi2 : flagFirstIndex (stableExponent A (2 : Fin (m + 3))) = stableInverseIndex A := by
    rw [hexp2]
    rfl
  -- the inverse leading clock and the leading scale
  set Zl : ComplexSpace (n + k) → ℂ := fun y => flagScales (stableChartExtension A) y (stableLeadNode A) with hZl
  have hh0ne : ∀ y, (stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y ≠ 0 := by
    intro y
    unfold FlagPresentation.argument
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    show stableFactor Yb (2 : Fin (m + 3)) (complexOrdinaryPart y) ≠ 0
    rw [stableLaterFactor_two]
    exact div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast hA0.ne')
  have hh0 : ∀ y, ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖ =
      1 / (stableLeadCoeff A * ‖Zl y‖) := by
    intro y
    have h := stableArgument_two_eq X C word Yb y
    rw [h, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
    rfl
  have hZlpos : ∀ y, 0 < ‖Zl y‖ := by
    intro y
    have h1 := norm_pos_iff.mpr (hh0ne y)
    rw [hh0 y] at h1
    by_contra hle
    have h0 : ‖Zl y‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero, div_zero] at h1
    exact lt_irrefl _ h1
  have hZh : ∀ y, ‖Zl y‖ = 1 / (stableLeadCoeff A * ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) y‖) := by
    intro y
    rw [hh0 y]
    have h1 := (hZlpos y).ne'
    have h2 := hA0.ne'
    first | (field_simp; ring) | field_simp
  refine ⟨Kfin, H₀, hH₀, ?_⟩
  intro Knew H hKnew hHH i word' hword z hz hready
  have hready₀ : H₀.Ready (T.test i).path z.re := fun e he => hready e (hHH e he)
  obtain ⟨hscale, hReGe, hside, hsw, hratio, hnorm, hplan⟩ := hfr i z hz hready₀
  set x₀ : ComplexSpace (n + k) := (T.test i).input z with hx₀
  set Rej : ℝ := (flagScales (stableChartExtension A) x₀ t.band).re with hRej
  have hRej2 : 2 ≤ Rej := hRr2.trans (hReGe t.band le_rfl)
  have hRej0 : 0 ≤ Rej := by linarith
  have hW1 : 1 ≤ Rej ^ 2 := by nlinarith only [hRej2]
  have hCR0 : 0 < C₀ * Rej ^ 2 := mul_pos (by linarith only [hC₀]) (pow_pos (by linarith only [hRej2]) 2)
  have hfacts := hballF x₀ (T.test i).geometry.sideWeight hsw hReGe hside hratio hnorm hplan
  have hbox0 : complexOrdinaryPart x₀ ∈ stableBoxRoom B (stableChartData A) := hplan.1
  have hdom0r := (StableChartData.restrict_ordinaryDomain (stableBaseChartData A) (stableChartRadius A) hρc) hbox0.1
  -- the inverse leading clock at `x₀`
  have hx₀b : ‖x₀ - x₀‖ < ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) := by
    rw [sub_self, norm_zero]
    exact div_pos hε₁ (pow_pos hCR0 _)
  obtain ⟨hdom0, hb20, hbox032, -, -, hargs0, -⟩ := hfacts x₀ hx₀b
  have hcl0 : ‖Yb.clock.value (complexOrdinaryPart x₀)‖ ≤ K₀' :=
    (hK₀ _ (StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom0 hb20)).trans (le_max_left _ _)
  have hh0x₀ : ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ ≤ δ :=
    hargs0 2 (by rw [hfi2]; exact hσle)
  set Z0 : ℝ := ‖Zl x₀‖ with hZ0
  have hZ0pos : 0 < Z0 := hZlpos x₀
  have hAZ : 1 / δ ≤ stableLeadCoeff A * Z0 := by
    have h := hh0 x₀
    rw [← hZ0] at h
    rw [h] at hh0x₀
    have hpos : 0 < stableLeadCoeff A * Z0 := mul_pos hA0 hZ0pos
    rw [div_le_iff₀ hpos] at hh0x₀
    rw [div_le_iff₀ hδpos]
    linarith
  have hδhalf : δ ≤ 1 / 2 := by linarith
  have hAZ2 : 2 ≤ stableLeadCoeff A * Z0 := by
    have : (2 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
    linarith
  have hZ0big : 24 * (El + 1) ≤ Z0 := by
    have h1 : 24 * stableLeadCoeff A * (El + 1) ≤ 1 / δ := by
      rw [le_one_div hden3 hδpos]
      exact hδZ
    have h2 : stableLeadCoeff A * (24 * (El + 1)) ≤ stableLeadCoeff A * Z0 := by
      linarith only [h1, hAZ]
    exact le_of_mul_le_mul_left h2 hA0
  have hZ0one : 1 ≤ Z0 := by linarith only [hZ0big, hEl0]
  -- an upper bound of the leading scale through the side buffer
  have hZ0up : Z0 ≤ Real.exp K_B * Real.exp (θ * Rej) := by
    have hsplus : ∀ l : Fin m, jn < l.val →
        0 ≤ (flagScales (stableChartExtension A) x₀ l).re ∧
          (flagScales (stableChartExtension A) x₀ l).re ≤ Rej / sWp := by
      intro l hl
      have hlt : t.band < l := Fin.lt_def.mpr hl
      have h0 : 0 ≤ (flagScales (stableChartExtension A) x₀ l).re :=
        le_trans (by linarith) (hReGe l hlt.le)
      refine ⟨h0, ?_⟩
      have hsum0 : ∀ q ∈ Finset.univ.filter (t.band < ·),
          0 ≤ (flagScales (stableChartExtension A) x₀ q).re :=
        fun q hq => le_trans (by linarith) (hReGe q (le_of_lt (Finset.mem_filter.mp hq).2))
      have hle : (flagScales (stableChartExtension A) x₀ l).re ≤
          ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (stableChartExtension A) x₀ q).re :=
        Finset.single_le_sum hsum0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hsWt : 0 < (T.test i).geometry.sideWeight := lt_of_lt_of_le hsWp hsw
      rw [le_div_iff₀ hsWp]
      have h1 : (flagScales (stableChartExtension A) x₀ l).re * sWp ≤
          (flagScales (stableChartExtension A) x₀ l).re * (T.test i).geometry.sideWeight :=
        mul_le_mul_of_nonneg_left hsw h0
      have h2 : (flagScales (stableChartExtension A) x₀ l).re * (T.test i).geometry.sideWeight ≤
          (T.test i).geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (t.band < ·), (flagScales (stableChartExtension A) x₀ q).re := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hle hsWt.le
      linarith
    have hexpsum : ∑ l : Fin m, stableExponent A (2 : Fin (m + 3)) l *
        (flagScales (stableBaseExtension D) x₀ l).re ≤ θ * Rej := by
      have hpt : ∀ l : Fin m, stableExponent A (2 : Fin (m + 3)) l *
          (flagScales (stableBaseExtension D) x₀ l).re ≤ |stableExponent A (2 : Fin (m + 3)) l| * (Rej / sWp) := by
        intro l
        by_cases hl : jn < l.val
        · obtain ⟨h0, h1⟩ := hsplus l hl
          have h2 : stableExponent A (2 : Fin (m + 3)) l * (flagScales (stableBaseExtension D) x₀ l).re ≤
              |stableExponent A (2 : Fin (m + 3)) l| * (flagScales (stableBaseExtension D) x₀ l).re :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
          exact h2.trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        · have hzero : stableExponent A (2 : Fin (m + 3)) l = 0 :=
            exponent_eq_zero_of_lt_flagFirstIndex l (by rw [hfi2]; omega)
          rw [hzero, zero_mul, abs_zero, zero_mul]
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hpt l
      rw [← Finset.sum_mul] at hsum
      have hmass2 : ∑ l, |stableExponent A (2 : Fin (m + 3)) l| ≤ mass :=
        Finset.single_le_sum (f := fun t => ∑ l, |stableExponent A t l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      have h3 : (∑ l, |stableExponent A (2 : Fin (m + 3)) l|) * (Rej / sWp) ≤ mass * (Rej / sWp) :=
        mul_le_mul_of_nonneg_right hmass2 (div_nonneg hRej0 hsWp.le)
      have h4 : mass * (Rej / sWp) = θ * Rej := by rw [hθ]; ring
      linarith
    have hfac2 : Real.exp (-K_B) / stableLeadCoeff A ≤
        ‖stableFactor Yb (2 : Fin (m + 3)) (complexOrdinaryPart x₀)‖ := by
      rw [stableLaterFactor_two, norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
      apply div_le_div_of_nonneg_right _ hA0.le
      apply Real.exp_le_exp.mpr
      have hB := hK_B (complexOrdinaryPart x₀) (Metric.ball_subset_ball (by linarith) hdom0r.2) (stableLeadNode A)
      have hre := Complex.abs_re_le_norm ((stableBaseExtension D).background (complexOrdinaryPart x₀) (stableLeadNode A))
      rw [Complex.neg_re]
      linarith [(abs_le.mp (hre.trans hB)).2]
    have hlow : Real.exp (-K_B) / stableLeadCoeff A * Real.exp (-(θ * Rej)) ≤
        ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖ := by
      unfold FlagPresentation.argument
      rw [norm_mul, norm_flagShiftFrom_eq]
      have hs : (∑ l : Fin m, if 0 ≤ l.val then (stableBasePres X C word A 0 0).exponent (2 : Fin (m + 3)) l *
          (flagScales (stableBaseExtension D) x₀ l).re else 0) =
          ∑ l : Fin m, stableExponent A (2 : Fin (m + 3)) l * (flagScales (stableBaseExtension D) x₀ l).re :=
        Finset.sum_congr rfl fun l _ => if_pos (Nat.zero_le _)
      rw [hs, mul_comm (Real.exp (-K_B) / stableLeadCoeff A)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hfac2
        (div_nonneg (Real.exp_pos _).le hA0.le) (Real.exp_pos _).le
    have hZ0eq := hZh x₀
    rw [← hZ0] at hZ0eq
    rw [hZ0eq]
    have hden : 0 < stableLeadCoeff A * (Real.exp (-K_B) / stableLeadCoeff A * Real.exp (-(θ * Rej))) :=
      mul_pos hA0 (mul_pos (div_pos (Real.exp_pos _) hA0) (Real.exp_pos _))
    calc 1 / (stableLeadCoeff A * ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) x₀‖)
        ≤ 1 / (stableLeadCoeff A * (Real.exp (-K_B) / stableLeadCoeff A * Real.exp (-(θ * Rej)))) :=
          one_div_le_one_div_of_le hden (mul_le_mul_of_nonneg_left hlow hA0.le)
      _ = Real.exp K_B * Real.exp (θ * Rej) := by
          rw [Real.exp_neg, Real.exp_neg]
          have h1 := hA0.ne'
          have h2 := (Real.exp_pos K_B).ne'
          have h3 := (Real.exp_pos (θ * Rej)).ne'
          first | (field_simp; ring) | field_simp
  -- the radius of the bidisk
  have hCW1 : 1 ≤ Call * Rej ^ 2 := one_le_mul_of_one_le_of_one_le hCall1 hW1
  set Rb : ℝ := εall / ((Call * Rej ^ 2) ^ (m + 1) * (1 + Z0)) with hRb
  have hRbden : 0 < (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have hRbpos : 0 < Rb := div_pos hεall_pos hRbden
  have hRbF : Rb ≤ ε₁ / (C₀ * Rej ^ 2) ^ (m + 1) :=
    (polRadius_mono (m + 1) hεall_pos.le hεall1 hC₀ hCall0 hW1 hZ0pos.le).trans
      (polRadius_le_of_one (m + 1) hε₁.le hC₀ hW1 hZ0pos.le)
  have hRb1 : Rb ≤ 1 := by
    refine hRbF.trans ?_
    rw [div_le_one (pow_pos hCR0 _)]
    exact hε₁1.trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC₀ hW1))
  have hRbM : Rb ≤ (ε₂ / (1 + Z0)) / (C₀' * Rej ^ 2) ^ (m + 1) := by
    have h := polRadius_mono (m + 1) hεall_pos.le hεall2 hC₀' hCall0' hW1 hZ0pos.le
    rw [div_div, mul_comm (1 + Z0)]
    exact h
  have hRbP : Rb ≤ ε₀p / ((C₀p * Rej ^ 2) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) :=
    polRadius_mono (m + 1) hεall_pos.le (hεallE.trans hEmin_p) hC₀p (hCmax_p.trans hCallM) hW1 hZ0pos.le
  have hRbC : ∀ c ∈ terms, Rb ≤ ε₀c c / ((C₀c c * Rej ^ 2) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) := fun c hc =>
    polRadius_mono (m + 1) hεall_pos.le (hεallE.trans (hEmin_c c hc)) (hC₀c c)
      ((hCmax_c c hc).trans hCallM) hW1 hZ0pos.le
  -- facts at the points of the ball
  set Wsh : ℝ := Wc * Real.exp (θ * Rej) with hWsh
  have hWsh1 : 1 ≤ Wsh := by
    have h1 : 1 ≤ Real.exp (θ * Rej) := Real.one_le_exp (mul_nonneg hθ0 hRej0)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Wc * Real.exp (θ * Rej) := mul_le_mul hWc h1 zero_le_one (by linarith)
  set Wj : ℝ := max 1 (Kf' * Real.exp ((Rej ^ 2 + 1) * mass)) with hWj
  have hWj1 : 1 ≤ Wj := le_max_left _ _
  have hpt : ∀ y, ‖y - x₀‖ < Rb →
      complexOrdinaryPart y ∈ Yb.ordinaryDomain ∧
      complexOrdinaryPart y ∈ Metric.ball (complexify b) (2 * stableChartRadius A) ∧
      stableBoundedPointAt Yb (complexOrdinaryPart y) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖Yb.clock.value (complexOrdinaryPart y)‖ ≤ K₀' ∧
      Rej - 1 ≤ (flagScales (stableBaseExtension D) y t.band).re ∧
      (∀ s : Fin (m + 3), jn ≤ flagFirstIndex (stableExponent A s) →
        ‖(stableBasePres X C word A 0 0).argument s y‖ ≤ δ) ∧
      (∀ s : Fin (m + 3), ‖(stableBasePres X C word A 0 0).shifted (jn + 1) s y‖ ≤ Wsh) ∧
      (∀ s : Fin (m + 3), ‖(stableBasePres X C word A 0 0).shifted jn s y‖ ≤ Wj) ∧
      ‖Zl y - Zl x₀‖ ≤ El := by
    intro y hy
    obtain ⟨hdom, hball2, hbox, -, hsmove, hargs, hsh⟩ := hfacts y (lt_of_lt_of_le hy hRbF)
    have hordR : complexOrdinaryPart y ∈ (Yb.restrict (2 * stableChartRadius A) h2ρc).ordinaryDomain :=
      StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom hball2
    have hclock : ‖Yb.clock.value (complexOrdinaryPart y)‖ ≤ K₀' := (hK₀ _ hordR).trans (le_max_left _ _)
    have hRex : Rej - 1 ≤ (flagScales (stableBaseExtension D) y t.band).re := by
      have h := hsmove t.band le_rfl
      have h' : |(flagScales (stableBaseExtension D) y t.band).re -
          (flagScales (stableBaseExtension D) x₀ t.band).re| ≤ ε₁ := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans h
      have := (abs_le.mp h').1
      have hEq : (flagScales (stableBaseExtension D) x₀ t.band).re = Rej := rfl
      linarith
    have hreB : ∀ l : Fin m, jn ≤ l.val → |(flagScales (stableBaseExtension D) y l).re| ≤ Rej ^ 2 + 1 := by
      intro l hl
      have hl' : t.band ≤ l := Fin.le_def.mpr hl
      have h1 := hsmove l hl'
      have h2 := hnorm l hl'
      have h3 := norm_le_insert' (flagScales (stableBaseExtension D) y l) (flagScales (stableBaseExtension D) x₀ l)
      have h4 := Complex.abs_re_le_norm (flagScales (stableBaseExtension D) y l)
      have h2' : ‖flagScales (stableBaseExtension D) x₀ l‖ ≤ Rej ^ 2 := h2
      linarith
    have hshj : ∀ s : Fin (m + 3), ‖(stableBasePres X C word A 0 0).shifted jn s y‖ ≤ Wj := by
      intro s
      have hfs : ‖(stableBasePres X C word A 0 0).factor s (complexOrdinaryPart y)‖ ≤ Kf' :=
        (hKfac _ hordR s).trans (le_max_left _ _)
      have h := FlagPresentation.norm_shifted_le_crude (stableBasePres X C word A 0 0) jn s y Kf'
        (Rej ^ 2 + 1) (by positivity) hfs hreB
      have hm : ∑ l, |(stableBasePres X C word A 0 0).exponent s l| ≤ mass :=
        Finset.single_le_sum (f := fun t => ∑ l, |stableExponent A t l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hm (by positivity))) hKf'0).trans (le_max_right _ _))
    -- the leading scale moves by at most `El`
    have hy' : ‖y - x₀‖ < (ε₂ / (1 + Z0)) / (C₀' * Rej ^ 2) ^ (m + 1) := lt_of_lt_of_le hy hRbM
    have hεZ : 0 < ε₂ / (1 + Z0) := div_pos hε₂pos (by linarith)
    have hεZ1 : ε₂ / (1 + Z0) ≤ ε₂ := div_le_self hε₂pos.le (by linarith)
    obtain ⟨-, -, -, hbg, -, hsc, -⟩ := hmot' t.band (Rej ^ 2) (ε₂ / (1 + Z0)) hW1 hεZ
      (hεZ1.trans hε₂1) x₀ y hdom0r.2 (fun l hl => hnorm l hl) hy'
    have hZ := hlead (ε₂ / (1 + Z0)) x₀ y hεZ.le
      ((mul_le_mul_of_nonneg_right hεZ1 hC₁.le).trans hε₂C) hbg (fun l hl => hsc l (Fin.le_def.mpr hl))
    have hZle : C₁ * (ε₂ / (1 + Z0)) * ‖flagScales (stableBaseExtension D) x₀ (stableLeadNode A)‖ ≤ El := by
      have hZ0' : ‖flagScales (stableBaseExtension D) x₀ (stableLeadNode A)‖ = Z0 := rfl
      rw [hZ0', hEl]
      have hq : ε₂ / (1 + Z0) * Z0 ≤ ε₂ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hZ0pos])]
        exact mul_le_mul_of_nonneg_left (by linarith only []) hε₂pos.le
      calc C₁ * (ε₂ / (1 + Z0)) * Z0 = C₁ * (ε₂ / (1 + Z0) * Z0) := by ring
        _ ≤ C₁ * ε₂ := mul_le_mul_of_nonneg_left hq hC₁.le
    exact ⟨hdom, hball2, hbox, hclock, hRex, hargs, hsh, hshj, hZ.trans hZle⟩
  -- `x₀` lies in the prefix domains of the bands from `j` on
  have hcoords0 : ∀ (Y' : StableChartData A (stableChartExtension A)) (j' : ℕ), jn ≤ j' →
      Y' = stableChartData A →
      ∀ s, ‖((stablePresentation X C word Y' 0 0).pointAt j' x₀).1 s‖ ≤ δ := by
    intro Y' j' hj' hY' s
    subst hY'
    unfold FlagPresentation.pointAt
    by_cases hE : (stablePresentation X C word (stableChartData A) 0 0).Early j' s
    · simp only [hE, if_true, norm_zero]
      exact hδpos.le
    · simp only [hE, if_false]
      have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
        have : ¬ flagFirstIndex (stableExponent A s) < j' := hE
        omega
      exact hargs0 s hfi
  have hdomX : ∀ j' : ℕ, jn ≤ j' → x₀ ∈ stablePrefixDomain X C word (stableChartData A) j' := by
    intro j' hj'
    have hm0 : 0 ≤ stableBoxMargin B A := le_max_left 0 _
    obtain ⟨g1, g2⟩ := hbox0.2
    have := B.input_positive
    have := B.parameter_positive
    refine ⟨⟨hbox0.1, hbox0.1, ?_, ?_⟩, ?_⟩
    · show stableBoundedPointAt (stableChartData A) (complexOrdinaryPart x₀) ∈
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
      refine ⟨?_, ?_⟩ <;> linarith
    · have hΘ := norm_stableTheta_le (stableChartData A)
        ((stablePresentation X C word (stableChartData A) 0 0).pointAt j' x₀) δ K₀'
        (hcoords0 (stableChartData A) j' hj' rfl) hcl0
      rw [← hSr] at hΘ
      linarith
    · show stableBoundedPointAt (stableChartData A) (complexOrdinaryPart x₀) ∈
        stableBoundedBox S B.inputRadius B.parameterRadius
      refine ⟨?_, ?_⟩ <;> linarith
  have hearly0 : ∀ j' : ℕ, jn ≤ j' → ∀ s, ¬ (stablePresentation X C word (stableChartData A) 0 0).Early j' s →
      ‖((stablePresentation X C word (stableChartData A) 0 0).pointAt j' x₀).1 s‖ ≤ Rej ^ 2 := fun j' hj' s _ =>
    (hcoords0 (stableChartData A) j' hj' rfl s).trans (by linarith)
  -- the bidisk facts of the parent and of the children
  obtain ⟨hPana, hPdiag, -⟩ := hbP (Rej ^ 2) (Rej ^ 2) hW1 (by positivity) x₀ (hdomX jn le_rfl)
    (fun l hl => hnorm l hl) (fun l hl => (Complex.abs_re_le_norm _).trans (hnorm l hl)) hZ0one
    (hearly0 jn le_rfl)
  have hCfacts : ∀ c ∈ terms,
      AnalyticOnNhd ℂ (stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c))
        (Metric.ball (x₀, star x₀) Rb) ∧
      ∀ x ∈ Metric.ball x₀ Rb, stablePrefixValue X C word (stableChartData A) (jn + 1) hj1.le (Fin.snoc α c) x =
        stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) (x, star x) := by
    intro c hc
    obtain ⟨hA, hD, -⟩ := hbC c (Rej ^ 2) (Rej ^ 2) hW1 (by positivity) x₀ (hdomX (jn + 1) (by omega))
      (fun l hl => hnorm l (le_trans (Fin.le_def.mpr (Nat.le_succ jn)) hl))
      (fun l hl => (Complex.abs_re_le_norm _).trans (hnorm l (le_trans (Fin.le_def.mpr (Nat.le_succ jn)) hl)))
      hZ0one (hearly0 (jn + 1) (by omega))
    exact ⟨hA.mono (Metric.ball_subset_ball (hRbC c hc)),
      fun x hx => hD x (Metric.ball_subset_ball (hRbC c hc) hx)⟩
  -- the polarized transition
  set Gf : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ := fun p =>
    stablePolarizedPrefix X C word A jn hjn.le α p - ∑ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) p.1 t.band) *
        stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) p with hGf
  have hbid : ∀ p ∈ Metric.ball (x₀, star x₀) Rb, ‖p.1 - x₀‖ < Rb ∧ ‖star p.2 - x₀‖ < Rb := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    refine ⟨by simpa [dist_eq_norm] using hp.1, ?_⟩
    have h2 := hp.2
    rw [dist_eq_norm] at h2
    have he : star p.2 - x₀ = star (p.2 - star x₀) := by rw [star_sub, star_star]
    rw [he, norm_star]
    exact h2
  have hGana : AnalyticOnNhd ℂ Gf (Metric.ball (x₀, star x₀) Rb) := by
    intro p hp
    have hEdom : complexOrdinaryPart p.1 ∈ (stableBaseExtension D).domain :=
      ((hpt p.1 (hbid p hp).1).1).1.1
    show AnalyticAt ℂ (fun p => stablePolarizedPrefix X C word A jn hjn.le α p - ∑ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) p.1 t.band) *
        stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) p) p
    apply AnalyticAt.sub (hPana p (Metric.ball_subset_ball hRbP hp))
    refine Finset.analyticAt_fun_sum _ fun c hc => ?_
    apply AnalyticAt.mul
    · apply AnalyticAt.cexp
      apply AnalyticAt.mul
      · exact analyticAt_const
      · exact AnalyticAt.comp (g := fun x => flagScales (stableBaseExtension D) x t.band) (f := Prod.fst)
          (analyticOnNhd_flagScales (stableBaseExtension D) t.band p.1 hEdom) analyticAt_fst
    · exact (hCfacts c hc).1 p hp
  have hdiag : ∀ x ∈ Metric.ball x₀ Rb, stableTransitionFun X C A word t terms x = Gf (x, star x) := by
    intro x hx
    rw [htr x]
    show _ = stablePolarizedPrefix X C word A jn hjn.le α (x, star x) - ∑ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
        stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) (x, star x)
    rw [← hPdiag x (Metric.ball_subset_ball hRbP hx)]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(hCfacts c hc).2 x hx]
  -- the bound on the bidisk
  have hGbound : ∀ p ∈ Metric.ball (x₀, star x₀) Rb,
      ‖Gf p‖ ≤ Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hbid p hp
    obtain ⟨hdom1, hball1, hbox1, hcl1, hRe1, hargs1, hsh1, hshj1, hZ1⟩ := hpt p.1 hp1
    have hZ2 := (hpt (star p.2) hp2).2.2.2.2.2.2.2.2
    set w : ℂ := (Zl p.1 * star (Zl (star p.2))) ^ (1 / 2 : ℂ) with hw
    have hsq : ‖w - (Z0 : ℂ)‖ ≤ 3 * El :=
      polarized_sqrt_close (Zl p.1) (Zl (star p.2)) (Zl x₀) Z0 El rfl hZ0pos hEl0 (by linarith) hZ1 hZ2
    set v : ℂ := (pκ : ℂ) * ((stableLeadCoeff A : ℂ) * w) with hv
    have hvim : v.im = pκ * stableLeadCoeff A * w.im := by
      rw [hv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hvre : v.re = pκ * stableLeadCoeff A * w.re := by
      rw [hv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hwim : |w.im| ≤ 3 * El := by
      have h := Complex.abs_im_le_norm (w - (Z0 : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
      exact h.trans hsq
    have hwre : w.re ≤ Z0 + 3 * El := by
      have h := Complex.abs_re_le_norm (w - (Z0 : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at h
      linarith [(abs_le.mp (h.trans hsq)).2]
    have hpA0 : 0 ≤ pκ * stableLeadCoeff A := hpA.le
    have hvim' : |v.im| ≤ Real.pi / 4 := by
      rw [hvim, abs_mul, abs_of_nonneg hpA0]
      calc pκ * stableLeadCoeff A * |w.im| ≤ pκ * stableLeadCoeff A * (3 * El) :=
            mul_le_mul_of_nonneg_left hwim hpA0
        _ = 3 * (pκ * stableLeadCoeff A) * El := by ring
        _ ≤ Real.pi / 4 := hElπ
    set Λ : ℝ := 3 / 2 * stableLeadCoeff A * ‖Zl p.1‖ with hΛ
    have hZp1 : Z0 - El ≤ ‖Zl p.1‖ := by
      have h1 := norm_le_insert' (Zl x₀) (Zl p.1)
      have h2 : ‖Zl x₀ - Zl p.1‖ ≤ El := by rw [norm_sub_rev]; exact hZ1
      have h3 : ‖Zl x₀‖ = Z0 := rfl
      linarith
    have hΛ1 : 1 ≤ Λ := by
      have h1 : stableLeadCoeff A * (Z0 - El) ≤ stableLeadCoeff A * ‖Zl p.1‖ :=
        mul_le_mul_of_nonneg_left hZp1 hA0.le
      have h2 : El ≤ Z0 / 24 := by linarith
      have h3 : stableLeadCoeff A * El ≤ stableLeadCoeff A * (Z0 / 24) := mul_le_mul_of_nonneg_left h2 hA0.le
      rw [hΛ]
      linarith only [h1, h3, hAZ2]
    have hvre' : v.re ≤ 9 / 8 * pκ * Λ := by
      rw [hvre, hΛ]
      have h3 : w.re ≤ 27 / 16 * ‖Zl p.1‖ := by linarith only [hwre, hZp1, hZ0big, hEl0]
      have h4 := mul_le_mul_of_nonneg_left h3 hpA0
      linarith only [h4]
    have h2Λ : (4 / 3) * ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1‖ = 2 / Λ := by
      have hz := hZlpos p.1
      rw [hh0 p.1, hΛ]
      have h1 := hz.ne'
      have h2 := hA0.ne'
      first | (field_simp; ring) | field_simp
    -- the extraction domains at `p.1`
    have hcoordsP : ∀ j' : ℕ, jn ≤ j' → ∀ (κ' d' : ℕ) (s : Fin (m + 3)),
        ‖((stableBasePres X C word A κ' d').pointAt j' p.1).1 s‖ ≤ δ := by
      intro j' hj' κ' d' s
      unfold FlagPresentation.pointAt
      by_cases hE : (stableBasePres X C word A κ' d').Early j' s
      · simp only [hE, if_true, norm_zero]
        exact hδpos.le
      · simp only [hE, if_false]
        have hfi : jn ≤ flagFirstIndex (stableExponent A s) := by
          have : ¬ flagFirstIndex (stableExponent A s) < j' := hE
          omega
        exact hargs1 s hfi
    have hbox12 : stableBoundedPointAt Yb (complexOrdinaryPart p.1) ∈
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) := by
      obtain ⟨g1, g2⟩ := hbox1
      refine ⟨?_, ?_⟩
      · linarith [norm_nonneg (stableBoundedPointAt Yb (complexOrdinaryPart p.1)).1]
      · linarith [norm_nonneg ((stableBoundedPointAt Yb (complexOrdinaryPart p.1)).2 -
          complexify S.parameterCenter)]
    have hxjP : ∀ j' : ℕ, jn ≤ j' → p.1 ∈ P₀.extractDomain j' := by
      intro j' hj'
      refine ⟨hdom1, hdom1, hbox12, ?_⟩
      have hΘ := norm_stableTheta_le Yb (P₀.pointAt j' p.1) δ K₀' (hcoordsP j' hj' κ 0) hcl1
      rw [← hSr] at hΘ
      linarith
    have hRe1' : 0 ≤ (flagScales (stableBaseExtension D) p.1 t.band).re := by linarith
    -- one degree of the transition at `p.1`
    have hTd : ∀ d, ‖stableDegreeTransition X C word A t terms d p.1‖ ≤
        Cst * Qc * Cw * card₀ * Real.exp cut * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) *
          (Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d) := by
      intro d
      set c₀ := (P₀.pointAt (jn + 1) p.1).1 with hc₀
      have hcoords1 : ∀ s, ‖c₀ s‖ ≤ δ := hcoordsP (jn + 1) (Nat.le_succ jn) κ 0
      have hmap : ∀ y ∈ U, freezeArgs (P₀.Early (jn + 1)) c₀ y ∈ P₀.room := by
        intro y hy
        obtain ⟨hyroom, hyball, hysmall⟩ := hy
        have hfz : ∀ s : Fin (m + 3), ‖(freezeArgs (P₀.Early (jn + 1)) c₀ y).1 s‖ ≤ r₀ := by
          intro s
          by_cases hE : P₀.Early (jn + 1) s
          · have he : (freezeArgs (P₀.Early (jn + 1)) c₀ y).1 s = y.1 s := by simp [freezeArgs, hE]
            rw [he]
            exact (hysmall s).le
          · have he : (freezeArgs (P₀.Early (jn + 1)) c₀ y).1 s = c₀ s := by simp [freezeArgs, hE]
            rw [he]
            exact (hcoords1 s).trans hδr₀
        have h2 : (freezeArgs (P₀.Early (jn + 1)) c₀ y).2 = y.2 := by simp [freezeArgs]
        have hyR : y.2 ∈ (Yb.restrict (2 * stableChartRadius A) h2ρc).ordinaryDomain :=
          StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hyroom.1 hyball
        have hcly : ‖Yb.clock.value y.2‖ ≤ K₀' := (hK₀ _ hyR).trans (le_max_left _ _)
        refine ⟨by rw [h2]; exact hyroom.1, by rw [h2]; exact hyroom.2.1, ?_⟩
        have hΘ := norm_stableTheta_le Yb (freezeArgs (P₀.Early (jn + 1)) c₀ y) r₀ K₀' hfz hcly
        rw [← hSr] at hΘ
        exact lt_of_le_of_lt hΘ (by linarith)
      have hρδ : ρ + δ < r₀ := by linarith
      have hpolyd : ∀ y : (Fin P₀.count → ℂ) × ComplexSpace n, y.2 = (P₀.pointAt (jn + 1) p.1).2 →
          (∀ s, ‖y.1 s - (P₀.pointAt (jn + 1) p.1).1 s‖ ≤ ρ) →
          y ∈ U ∧ ‖stableValue X C word Yb κ d (freezeArgs (P₀.Early (jn + 1)) c₀ y)‖ ≤
            Qc * (Gg ^ (d + 1) * (d.factorial : ℝ)) *
              ((4 / 3) * ‖(stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1‖) ^ d := by
        intro y hy2 hy1
        have hy2' : y.2 = complexOrdinaryPart p.1 := hy2
        have hyt : ∀ s : Fin (m + 3), ‖y.1 s‖ ≤ ρ + δ := fun s => by
          have := norm_le_insert' (y.1 s) (c₀ s)
          linarith [hy1 s, hcoords1 s]
        have hcly : ‖Yb.clock.value y.2‖ ≤ K₀' := by rw [hy2']; exact hcl1
        refine ⟨⟨⟨by rw [hy2']; exact hdom1, by rw [hy2']; exact hbox12, ?_⟩, by rw [hy2']; exact hball1,
          fun s => lt_of_le_of_lt (hyt s) hρδ⟩, ?_⟩
        · have hΘ := norm_stableTheta_le Yb y (ρ + δ) K₀' hyt hcly
          rw [← hSr] at hΘ
          have : (Sr + K₀') * (ρ + δ) ≤ (Sr + K₀') * r₀ :=
            mul_le_mul_of_nonneg_left hρδ.le (by linarith)
          linarith
        · set y' := freezeArgs (P₀.Early (jn + 1)) c₀ y with hy'
          have hy'2 : y'.2 = complexOrdinaryPart p.1 := by
            rw [hy']
            simp only [freezeArgs]
            exact hy2'
          have hy't : ∀ s : Fin (m + 3), ‖y'.1 s‖ ≤ ρ + δ := by
            intro s
            by_cases hE : P₀.Early (jn + 1) s
            · have he : y'.1 s = y.1 s := by rw [hy']; simp [freezeArgs, hE]
              rw [he]
              exact hyt s
            · have he : y'.1 s = c₀ s := by rw [hy']; simp [freezeArgs, hE]
              rw [he]
              linarith [hcoords1 s]
          have hne2 : ¬ P₀.Early (jn + 1) (2 : Fin (m + 3)) := by
            show ¬ flagFirstIndex (stableExponent A (2 : Fin (m + 3))) < jn + 1
            rw [hfi2]
            omega
          have hy'slot : y'.1 (2 : Fin (m + 3)) =
              (stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1 := by
            have he : y'.1 (2 : Fin (m + 3)) = c₀ (2 : Fin (m + 3)) := by
              rw [hy']
              simp [freezeArgs, hne2]
            rw [he, hc₀]
            exact stableLaterPointAt_fst X C word Yb κ 0 (jn + 1) p.1 2 hne2
          have hΘ := norm_stableTheta_le Yb y' (ρ + δ) K₀' hy't (by rw [hy'2]; exact hcl1)
          rw [← hSr] at hΘ
          have hΘ' : ‖stableTheta Yb y'‖ ≤ 1 / 4 := by
            have : (Sr + K₀') * (ρ + δ) ≤ (Sr + K₀') * r₀ :=
              mul_le_mul_of_nonneg_left hρδ.le (by linarith)
            linarith
          have hval := stableValue_norm_le X C word Yb κ d y' (by rw [hy'2]; exact hbox1)
            ((hy't 0).trans (by linarith)) ((hy't 1).trans (by linarith)) hΘ'
          rw [hy'slot] at hval
          exact hval
      have hcur : ∀ s, P₀.Current jn s → ‖P₀.argument s p.1‖ ≤ ρ / 4 := fun s hs =>
        (hargs1 s (by have : flagFirstIndex (stableExponent A s) = jn := hs; omega)).trans hδρ
      have hfz := hfroz (stableValue X C word Yb κ d) (analyticOnNhd_stableValue X C word Yb κ d) terms
        htermsLt (hcover 0) p.1 _ ρ Wsh hρpos hρ1 hWsh1 (hxjP jn le_rfl) (hxjP (jn + 1) (Nat.le_succ jn))
        hmap hpolyd hcur hsh1
      rw [stableDegreeTransition_eq_base]
      refine hfz.trans ?_
      rw [h2Λ]
      have hdrop : ∑ p' ∈ P₀.droppedPairs jn hjn α cut (P₀.transitionDegree jn hjn α cut),
          ‖Complex.exp (-(P₀.nodeExponent jn hjn (p'.1 + p'.2) : ℂ) *
            flagScales (stableBaseExtension D) p.1 ⟨jn, hjn⟩)‖ ≤ card₀ * (Real.exp cut * Real.exp (-(cut * Rej))) := by
        have hb : ∀ p' ∈ P₀.droppedPairs jn hjn α cut (P₀.transitionDegree jn hjn α cut),
            ‖Complex.exp (-(P₀.nodeExponent jn hjn (p'.1 + p'.2) : ℂ) *
              flagScales (stableBaseExtension D) p.1 ⟨jn, hjn⟩)‖ ≤ Real.exp cut * Real.exp (-(cut * Rej)) := by
          intro p' hp'
          have hc := (FlagPresentation.extract_transition_bound P₀ jn hjn α cut).1 p' hp'
          rw [show (⟨jn, hjn⟩ : Fin m) = t.band from rfl, Complex.norm_exp]
          have hre : (-(P₀.nodeExponent jn hjn (p'.1 + p'.2) : ℂ) *
              flagScales (stableBaseExtension D) p.1 t.band).re =
              -(P₀.nodeExponent jn hjn (p'.1 + p'.2)) * (flagScales (stableBaseExtension D) p.1 t.band).re := by
            simp [Complex.mul_re]
          rw [hre, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : cut * (flagScales (stableBaseExtension D) p.1 t.band).re ≤
              P₀.nodeExponent jn hjn (p'.1 + p'.2) * (flagScales (stableBaseExtension D) p.1 t.band).re :=
            mul_le_mul_of_nonneg_right hc hRe1'
          have h2 : cut * (Rej - 1) ≤ cut * (flagScales (stableBaseExtension D) p.1 t.band).re :=
            mul_le_mul_of_nonneg_left hRe1 (by linarith only [hcut1])
          linarith only [h1, h2]
        refine (Finset.sum_le_sum hb).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      have hpow : (Wsh / ρ) ^ Nw = Cw * Real.exp (θ * Nw * Rej) := by
        rw [hWsh, hCw, mul_div_right_comm, mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      rw [hpow]
      have hs0 : 0 ≤ ∑ p' ∈ P₀.droppedPairs jn hjn α cut (P₀.transitionDegree jn hjn α cut),
          ‖Complex.exp (-(P₀.nodeExponent jn hjn (p'.1 + p'.2) : ℂ) *
            flagScales (stableBaseExtension D) p.1 ⟨jn, hjn⟩)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hM0 : 0 ≤ Cst * (Qc * (Gg ^ (d + 1) * (d.factorial : ℝ)) * (2 / Λ) ^ d) * (Cw * Real.exp (θ * Nw * Rej)) :=
        mul_nonneg (mul_nonneg hCst0 (mul_nonneg (mul_nonneg hQc0 (mul_nonneg (pow_nonneg hGg0.le _)
          (Nat.cast_nonneg _))) (pow_nonneg (div_nonneg (by norm_num) (by linarith)) _)))
          (mul_nonneg hCw0 (Real.exp_pos _).le)
      calc Cst * (Qc * (Gg ^ (d + 1) * (d.factorial : ℝ)) * (2 / Λ) ^ d) * (Cw * Real.exp (θ * Nw * Rej)) *
            ∑ p' ∈ P₀.droppedPairs jn hjn α cut (P₀.transitionDegree jn hjn α cut),
              ‖Complex.exp (-(P₀.nodeExponent jn hjn (p'.1 + p'.2) : ℂ) *
                flagScales (stableBaseExtension D) p.1 ⟨jn, hjn⟩)‖
          ≤ Cst * (Qc * (Gg ^ (d + 1) * (d.factorial : ℝ)) * (2 / Λ) ^ d) * (Cw * Real.exp (θ * Nw * Rej)) *
              (card₀ * (Real.exp cut * Real.exp (-(cut * Rej)))) := mul_le_mul_of_nonneg_left hdrop hM0
        _ = Cst * Qc * Cw * card₀ * Real.exp cut * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) *
              (Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d) := by ring
    -- summability of the parent and children series
    have hord2 : complexOrdinaryPart p.1 ∈ Y2.ordinaryDomain :=
      StableChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom1 hball1
    have hΘ2 : ∀ (κ' d' j' : ℕ), jn ≤ j' →
        ‖stableTheta Y2 ((stablePresentation X C word Y2 κ' d').pointAt j' p.1)‖ ≤ 1 / 4 := by
      intro κ' d' j' hj'
      have hΘ := norm_stableTheta_le Y2 ((stablePresentation X C word Y2 κ' d').pointAt j' p.1) δ K₀'
        (hcoordsP j' hj' κ' d') hcl1
      rw [← hSr] at hΘ
      linarith
    have hslot : ∀ j' : ℕ, j' ≤ stableInverseIndex A →
        ((stablePresentation X C word Y2 0 0).pointAt j' p.1).1 (2 : Fin (m + 3)) =
          (stableBasePres X C word A 0 0).argument (2 : Fin (m + 3)) p.1 := by
      intro j' hj'
      exact stableLaterPointAt_fst X C word Y2 0 0 j' p.1 2 (by rw [hfi2]; omega)
    have hextPd : ∀ d : ℕ, ‖analyticStepC (v - d) *
        (stablePresentation X C word (stableChartData A) κ d).extract jn hjn.le α p.1‖ ≤
        CbP * Wj ^ NbP * ((1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
          ‖analyticStepC (v - d)‖) := by
      intro d
      have h := hextP d p.1 Wj hWj1 hord2 hbox1 (hΘ2 κ d jn le_rfl) (fun s => hshj1 s)
      rw [hslot jn hσle, h2Λ] at h
      rw [norm_mul]
      calc ‖analyticStepC (v - d)‖ *
            ‖(stablePresentation X C word (stableChartData A) κ d).extract jn hjn.le α p.1‖
          ≤ ‖analyticStepC (v - d)‖ * (CbP * Wj ^ NbP * (1 + d : ℝ) ^ NbP * Gg ^ (d + 1) *
              (d.factorial : ℝ) * (2 / Λ) ^ d) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = CbP * Wj ^ NbP * ((1 + d : ℝ) ^ NbP * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
              ‖analyticStepC (v - d)‖) := by ring
    have hsumP : Summable fun d : ℕ => analyticStepC (v - d) *
        (stablePresentation X C word (stableChartData A) κ d).extract jn hjn.le α p.1 :=
      Summable.of_norm_bounded (((hSP Λ v hΛ1 hvim' hvre').1).mul_left (CbP * Wj ^ NbP)) hextPd
    have hsumC : ∀ c ∈ terms, Summable fun d : ℕ => analyticStepC (v - d) *
        (stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1 := by
      intro c hc
      have hb : ∀ d : ℕ, ‖analyticStepC (v - d) *
          (stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1‖ ≤
          CbC c * Wsh ^ NbC c * ((1 + d : ℝ) ^ NbC c * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
            ‖analyticStepC (v - d)‖) := by
        intro d
        have h := hextC' c d p.1 Wsh hWsh1 hord2 hbox1 (hΘ2 κ d (jn + 1) (Nat.le_succ jn)) (fun s => hsh1 s)
        rw [hslot (jn + 1) hσ, h2Λ] at h
        rw [norm_mul]
        calc ‖analyticStepC (v - d)‖ *
              ‖(stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1‖
            ≤ ‖analyticStepC (v - d)‖ * (CbC c * Wsh ^ NbC c * (1 + d : ℝ) ^ NbC c * Gg ^ (d + 1) *
                (d.factorial : ℝ) * (2 / Λ) ^ d) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ = CbC c * Wsh ^ NbC c * ((1 + d : ℝ) ^ NbC c * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
                ‖analyticStepC (v - d)‖) := by ring
      exact Summable.of_norm_bounded (((hSC' c Λ v hΛ1 hvim' hvre').1).mul_left (CbC c * Wsh ^ NbC c)) hb
    -- the series of the polarized transition
    have hPser : stablePolarizedPrefix X C word A jn hjn.le α p = ∑' d : ℕ, analyticStepC (v - d) *
        (stablePresentation X C word (stableChartData A) κ d).extract jn hjn.le α p.1 := rfl
    have hCser : ∀ c, stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) p =
        ∑' d : ℕ, analyticStepC (v - d) *
          (stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1 := by
      intro c
      unfold stablePolarizedPrefix
      rw [hκc c]
    have hGs : HasSum (fun d : ℕ => analyticStepC (v - d) * stableDegreeTransition X C word A t terms d p.1)
        (Gf p) := by
      have h1 := hsumP.hasSum
      rw [← hPser] at h1
      have h2 : ∀ c ∈ terms, HasSum (fun d : ℕ =>
          Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) p.1 t.band) * (analyticStepC (v - d) *
            (stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1))
          (Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) p.1 t.band) *
            stablePolarizedPrefix X C word A (jn + 1) hj1.le (Fin.snoc α c) p) := by
        intro c hc
        have h := (hsumC c hc).hasSum
        rw [← hCser c] at h
        exact h.mul_left _
      have h3 := h1.sub (hasSum_sum h2)
      convert h3 using 1
      funext d
      show analyticStepC (v - d) * ((stablePresentation X C word (stableChartData A) κ d).extract jn
          hjn.le α p.1 - ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) p.1 t.band) *
            (stablePresentation X C word (stableChartData A) κ d).extract (jn + 1) hj1.le (Fin.snoc α c) p.1) = _
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    set Kc' : ℝ := Cst * Qc * Cw * card₀ * Real.exp cut * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej))
      with hKc'
    have hKc'0 : 0 ≤ Kc' := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hCst0 hQc0) hCw0) hcard₀0) (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
    obtain ⟨hs0, hle0⟩ := hS₀ Λ v hΛ1 hvim' hvre'
    have hgs : HasSum (fun d : ℕ => Kc' * ((1 + d : ℝ) ^ 0 * Gg ^ (d + 1) * (d.factorial : ℝ) *
        (2 / Λ) ^ d * ‖analyticStepC (v - d)‖)) (Kc' * ∑' d : ℕ, (1 + d : ℝ) ^ 0 * Gg ^ (d + 1) *
          (d.factorial : ℝ) * (2 / Λ) ^ d * ‖analyticStepC (v - d)‖) := hs0.hasSum.mul_left Kc'
    have hpt' : ∀ d : ℕ, ‖analyticStepC (v - d) * stableDegreeTransition X C word A t terms d p.1‖ ≤
        Kc' * ((1 + d : ℝ) ^ 0 * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * ‖analyticStepC (v - d)‖) := by
      intro d
      rw [norm_mul]
      calc ‖analyticStepC (v - d)‖ * ‖stableDegreeTransition X C word A t terms d p.1‖
          ≤ ‖analyticStepC (v - d)‖ * (Kc' * (Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d)) :=
            mul_le_mul_of_nonneg_left (hTd d) (norm_nonneg _)
        _ = Kc' * ((1 + d : ℝ) ^ 0 * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
              ‖analyticStepC (v - d)‖) := by ring
    have hnorm' := hGs.norm_le_of_bounded hgs hpt'
    calc ‖Gf p‖ ≤ Kc' * ∑' d : ℕ, (1 + d : ℝ) ^ 0 * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d *
          ‖analyticStepC (v - d)‖ := hnorm'
      _ ≤ Kc' * S₀ := mul_le_mul_of_nonneg_left hle0 hKc'0
      _ = Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) := by rw [hKc', hKp]; ring
  -- Cauchy estimates through the polarization
  have hlen : word'.length ≤ nmax := Finset.le_sup hword
  set δc : ℝ := Rb / ((nmax : ℝ) + 1) with hδc
  have hδcpos : 0 < δc := div_pos hRbpos (by positivity)
  have hNδ : (word'.length : ℝ) * δc < Rb := by
    have hprod : (word'.length : ℝ) * δc ≤ (nmax : ℝ) * δc :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hδcpos.le
    have hlt : (nmax : ℝ) * δc < Rb := by
      rw [hδc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hpol := complexIndependentJet_bound_of_polarization (f := stableTransitionFun X C A word t terms)
    (G := Gf) (x₀ := x₀) (R := Rb) (M := Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)))
    hGana hdiag hGbound word' hδcpos hNδ
  have hMb0 : 0 ≤ Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) :=
    mul_nonneg (mul_nonneg hKp0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hloss : (2 / δc) ^ word'.length ≤ Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * θ * Rej) := by
    have hq1 : 1 ≤ 2 / δc := by
      rw [hδc, div_div_eq_mul_div, le_div_iff₀ hRbpos]
      have : (1 : ℝ) ≤ 2 * ((nmax : ℝ) + 1) := by have := (Nat.cast_nonneg nmax : (0 : ℝ) ≤ nmax); linarith
      linarith
    have h2 : (2 / δc) ^ word'.length ≤ (2 / δc) ^ nmax := pow_le_pow_right₀ hq1 hlen
    have h3 : 2 / δc = 2 * ((nmax : ℝ) + 1) / εall * (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0) := by
      rw [hδc, hRb, div_div_eq_mul_div, div_div_eq_mul_div]
      ring
    have hZ1 : (1 + Z0) ^ nmax ≤ (2 * Real.exp K_B) ^ nmax * Real.exp (nmax * θ * Rej) := by
      have h4 : 1 + Z0 ≤ 2 * Real.exp K_B * Real.exp (θ * Rej) := by
        have := hZ0up
        have h5 : 1 ≤ Real.exp K_B * Real.exp (θ * Rej) := by linarith
        linarith
      calc (1 + Z0) ^ nmax ≤ (2 * Real.exp K_B * Real.exp (θ * Rej)) ^ nmax :=
            pow_le_pow_left₀ (by linarith) h4 nmax
        _ = (2 * Real.exp K_B) ^ nmax * Real.exp (nmax * θ * Rej) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            ring
    have h5 : Rej ^ (2 * ((m + 1) * nmax)) ≤ (1 + Rej) ^ Pexp := by
      rw [hPexp]
      exact pow_le_pow_left₀ hRej0 (by linarith) _
    rw [h3] at h2 ⊢
    refine h2.trans ?_
    have hX : (2 * ((nmax : ℝ) + 1) / εall * (Call * Rej ^ 2) ^ (m + 1) * (1 + Z0)) ^ nmax =
        (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * Rej ^ (2 * ((m + 1) * nmax))) *
          (1 + Z0) ^ nmax := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul]
    rw [hX]
    calc (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * Rej ^ (2 * ((m + 1) * nmax))) *
          (1 + Z0) ^ nmax
        ≤ (2 * ((nmax : ℝ) + 1) / εall) ^ nmax * (Call ^ ((m + 1) * nmax) * (1 + Rej) ^ Pexp) *
            ((2 * Real.exp K_B) ^ nmax * Real.exp (nmax * θ * Rej)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
            (pow_nonneg (by linarith) _)) (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)) hZ1
            (pow_nonneg (by linarith) _)
          exact mul_nonneg (pow_nonneg (div_nonneg (by positivity) hεall_pos.le) _)
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      _ = Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * θ * Rej) := by rw [hCr]; ring
  have habs := hKabs Rej hRej0
  have hfinal : ‖complexIndependentJet word' (stableTransitionFun X C A word t terms) x₀‖ ≤
      Kfin * Real.exp (-t.budget * Rej) := by
    have hstep1 := hpol.trans (mul_le_mul_of_nonneg_left hloss hMb0)
    have hE : 0 < Real.exp (-(1 / 4 * Rej)) := Real.exp_pos _
    have hpos1 : (1 + Rej) ^ Pexp ≤ Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹ := by
      rw [le_mul_inv_iff₀ hE]
      exact habs
    have hexp : Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) * Real.exp (nmax * θ * Rej) *
        (Real.exp (-(1 / 4 * Rej)))⁻¹ ≤ Real.exp (-t.budget * Rej) := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hθNR : θ * Nw * Rej ≤ 1 / 4 * Rej := mul_le_mul_of_nonneg_right hθN hRej0
      have hnR : nmax * θ * Rej ≤ 1 / 4 * Rej := mul_le_mul_of_nonneg_right hnmass hRej0
      have hb : t.budget * Rej ≤ (cut - 3 / 4) * Rej := by
        apply mul_le_mul_of_nonneg_right _ hRej0
        rw [hcut]
        linarith [le_max_right 0 t.budget]
      linarith only [hθNR, hnR, hb]
    calc ‖complexIndependentJet word' (stableTransitionFun X C A word t terms) x₀‖
        ≤ Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) *
            (Cr * (1 + Rej) ^ Pexp * Real.exp (nmax * θ * Rej)) := hstep1
      _ ≤ Kp * Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) *
            (Cr * (Kabs * (Real.exp (-(1 / 4 * Rej)))⁻¹) * Real.exp (nmax * θ * Rej)) := by
          apply mul_le_mul_of_nonneg_left _ hMb0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpos1 hCr0) (Real.exp_pos _).le
      _ = Kfin * (Real.exp (θ * Nw * Rej) * Real.exp (-(cut * Rej)) * Real.exp (nmax * θ * Rej) *
            (Real.exp (-(1 / 4 * Rej)))⁻¹) := by rw [hKfin]; ring
      _ ≤ Kfin * Real.exp (-t.budget * Rej) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hKp0 hCr0) hKabs0)
  have hscaleRe : (((T.test i).geometry.determination t.sign t.band).scale t.band z).re = Rej := by
    rw [← hscale t.band]
  rw [hscaleRe]
  exact hfinal.trans (mul_le_mul_of_nonneg_right hKnew (Real.exp_pos _).le)

end Hilbert16.OneRateLayers
