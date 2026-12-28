import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.TerminalRawJet
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.ExponentialBallJetBound
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate.NormalizationDomainJet
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-!
# Background, normalization and terminal raw jet bounds on weighted chart overlays

Source: `08-mixed.tex:1138–1225,1240–1246,1381–1405`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–354`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma normBg_ordinaryPart_input {R' : PacketRequest m n k b}
    (T : PacketTest F n b R') (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

private lemma normBg_logPlusNorm_le {z : ℂ} {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (h : ‖z‖ ≤ M₀) :
    logPlusNorm z ≤ Real.log M₀ := by
  have h1 : max 1 ‖z‖ ≤ M₀ := max_le hM₀ h
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact Real.log_le_log hp h1

private lemma normBg_jet_zero (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun _ : ComplexSpace (n + k) => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    funext x
    rw [complexIndependentJet, ih]
    simp

/-- Uniform logarithmic bounds for chart background and background-raw evaluations on every band
room of a weighted chart frame overlay.
Source: `03-separation.tex:91–112,149–204`; `04-calculus.tex:141–158,245–313`. -/
theorem MixedWeightedChart.overlay_background_logBound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) :
    ∃ Kbg : ℝ, 0 ≤ Kbg ∧ ∀ {ι : Type} (T : ControlledPacketTests F b O ι)
      (seed Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)),
      (∀ i, ChartReevaluation (X.jet array) X.nodes_pos
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (Ev i)) →
      ∀ i sign (j : Fin m) z,
        z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
          sign j).domain →
        (∀ l w, w ∈ ((X.plan array R).working.frameOverlay O).derivatives →
          logPlusNorm (((Ev i).background sign j l).jet w z) ≤ Kbg) ∧
        (∀ l sign' (j' : Fin m) (α : Space j'.val) w,
          w ∈ ((X.plan array R).working.frameOverlay O).derivatives →
          logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet w z) ≤ Kbg) := by
  let P := (X.plan array R).working.frameOverlay O
  have hroom : P.ordinary.larger ⊆ X.extension.domain := (X.overlay_room_controls array hO).2.2.2
  obtain ⟨M, hM⟩ := X.overlay_background_bounded array hO
  let M₀ : ℝ := max 1 M
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  refine ⟨Real.log M₀, Real.log_nonneg hM₀, ?_⟩
  intro ι T seed Ev hE i sign j z hz
  let Te := (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i
  have hfull := Te.room_ordinary_range hz
  have hp : z ∈ chartPreimage Te X.extension.domain := ⟨hfull.1, hroom hfull.2⟩
  have hord : complexOrdinaryPart (Te.input z) ∈ P.ordinary.larger := by
    rw [normBg_ordinaryPart_input Te z]
    exact hfull.2
  refine ⟨?_, ?_⟩
  · intro l w hw
    apply normBg_logPlusNorm_le hM₀
    rw [(hE i).background_jet sign j l w z hp]
    exact (hM l w hw (Te.input z) hord).trans (le_max_right 1 M)
  · intro l sign' j' α w hw
    apply normBg_logPlusNorm_le hM₀
    rw [(hE i).backgroundRaw_jet l sign' ⟨j'.castSucc, α⟩ w z hp]
    by_cases hα : α = 0
    · subst hα
      have hval : (flagBackgroundRaw X.extension l
          ⟨j'.castSucc, (0 : Space j'.val)⟩).value none =
          fun x => X.extension.background (complexOrdinaryPart x) l := by
        funext x
        exact FlagRawJet.flagBackgroundRaw_zero l j'.castSucc none x
      rw [hval]
      exact (hM l w hw (Te.input z) hord).trans (le_max_right 1 M)
    · have hval : (flagBackgroundRaw X.extension l ⟨j'.castSucc, α⟩).value none =
          fun _ => (0 : ℂ) := by
        funext x
        change (if α = 0 then X.extension.background (complexOrdinaryPart x) l else 0) = 0
        simp [hα]
      rw [hval, normBg_jet_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hM₀

/-- Affine logarithmic jet bound for the exponential normalization function of `r` on the inner
ordinary chart ball.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
theorem MixedWeightedChart.normalization_logJetBound (X : MixedWeightedChart word A)
    (r : NormalizationRequest m) (Nw : ℕ) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (fun j => (b j : ℂ)) X.radius →
      (∀ l, r.band ≤ l → |(flagScales X.extension x₀ l).re| +
        logPlusNorm (flagScales X.extension x₀ l) ≤ s) →
      ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ Nw →
        logPlusNorm (complexIndependentJet wd
          (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l)) x₀) ≤
          Kn * s + Kn := by
  classical
  obtain ⟨C₀, hC₀, hmot⟩ := X.point_motion
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  set dAbs : ℝ := ∑ l : Fin m, |r.exponent l|
  have hdAbs0 : 0 ≤ dAbs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c : ℝ := (m + 1 : ℝ) + dAbs with hcdef
  have hc0 : 0 ≤ c := by positivity
  set ε : ℝ := (C₀ ^ (m + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (pow_pos hC₀pos _)
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  set M : ℝ := Real.exp dAbs with hMdef
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  obtain ⟨Kn, hKn, hjet⟩ :=
    exists_expBall_logJetBound (d := n + k) Nw ε M c hε hε₁ hM0 hc0
  refine ⟨Kn, hKn, ?_⟩
  intro s hs x₀ hx₀ hscale wd hwd
  have hW : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hnorm : ∀ l, r.band ≤ l → ‖flagScales X.extension x₀ l‖ ≤ Real.exp s := fun l hl => by
    have hlog : logPlusNorm (flagScales X.extension x₀ l) ≤ s := by
      linarith [hscale l hl, abs_nonneg (flagScales X.extension x₀ l).re]
    calc ‖flagScales X.extension x₀ l‖ ≤ max 1 ‖flagScales X.extension x₀ l‖ := le_max_right _ _
      _ = Real.exp (logPlusNorm (flagScales X.extension x₀ l)) := by
          rw [logPlusNorm, Real.exp_log (by positivity)]
      _ ≤ Real.exp s := Real.exp_le_exp.mpr hlog
  have hbase : 1 / (C₀ * Real.exp s) ^ (m + 1) = ε * Real.exp (-((m + 1 : ℕ) * s)) := by
    rw [Real.exp_neg, Real.exp_nat_mul]; simp only [ε, mul_pow, one_div, mul_inv]
  have hcs : c * s = ((m + 1 : ℕ) : ℝ) * s + dAbs * s := by
    have hcoe : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by norm_cast
    simp only [c, hcoe]; ring
  have hrad : ε * Real.exp (-(c * s)) ≤ 1 / (C₀ * Real.exp s) ^ (m + 1) := by
    rw [hcs, neg_add, Real.exp_add, ← mul_assoc, ← hbase]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hdAbs0 hs)))
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))),
      complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
      ∀ l, r.band ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨hord, -, -, -, hsc⟩ :=
      hmot r.band (Real.exp s) 1 hW one_pos le_rfl x₀ x hx₀ hnorm (lt_of_lt_of_le hx hrad)
    exact ⟨hord, hsc⟩
  let f : ComplexSpace (n + k) → ℂ :=
    fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l)
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ (ε * Real.exp (-(c * s)))) := fun x hx => by
    have hord := (hfacts x hx).1
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at hord
    exact AnalyticAt.cexp (Finset.analyticAt_fun_sum Finset.univ fun l _ =>
      (analyticAt_const (v := (r.exponent l : ℂ))).mul
        (analyticOnNhd_flagScales X.baseExtension l x hord.1.1.1))
  have hbnd : ∀ x ∈ Metric.ball x₀ (ε * Real.exp (-(c * s))), ‖f x‖ ≤ M * Real.exp (c * s) := by
    intro x hx
    have hterm : ∀ l, ((r.exponent l : ℂ) * flagScales X.extension x l).re ≤
        |r.exponent l| * (s + 1) := fun l => by
      by_cases hl : r.band ≤ l
      · have hreDiff : |(flagScales X.extension x l).re - (flagScales X.extension x₀ l).re| ≤ 1 := by
          rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans ((hfacts x hx).2 l hl)
        have hre0 : |(flagScales X.extension x₀ l).re| ≤ s := by
          have hlog0 : 0 ≤ logPlusNorm (flagScales X.extension x₀ l) := Real.log_nonneg (le_max_left 1 _)
          linarith [hscale l hl]
        have habs : |(flagScales X.extension x l).re| ≤ s + 1 := by
          have h := abs_add_le (flagScales X.extension x₀ l).re
            ((flagScales X.extension x l).re - (flagScales X.extension x₀ l).re)
          rw [add_sub_cancel] at h; linarith
        rw [Complex.re_ofReal_mul]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))
      · rw [r.no_earlier l (not_le.mp hl)]; simp
    have hRe : (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l).re ≤ dAbs + c * s := by
      calc (∑ l, (r.exponent l : ℂ) * flagScales X.extension x l).re
          = ∑ l, ((r.exponent l : ℂ) * flagScales X.extension x l).re := Complex.re_sum _ _
        _ ≤ ∑ l, |r.exponent l| * (s + 1) := Finset.sum_le_sum fun l _ => hterm l
        _ = dAbs * s + dAbs := by rw [← Finset.sum_mul]; ring
        _ ≤ dAbs + c * s := by
            have hdle : dAbs ≤ c := by rw [hcdef]; linarith
            linarith [mul_le_mul_of_nonneg_right hdle hs]
    simp only [f]; rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hRe).trans_eq (by rw [Real.exp_add, hMdef])
  exact hjet s hs f x₀ hana hbnd wd hwd

/-- Uniform affine bound for all requested normalization formula evaluations on the frame overlay.
Source: `04-calculus.tex:95–109,245–313,315–354`. -/
theorem MixedWeightedChart.overlay_normalization_logBound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) :
    ∃ Kn : ℝ, 0 ≤ Kn ∧ ∀ {ι : Type} (T : ControlledPacketTests F b O ι)
      (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
      (Norm : ∀ i sign r, r ∈ ((X.plan array R).working.frameOverlay O).normalizations →
        FormulaEvaluation (Ev i) (PacketFormula.normalization sign r.band r.exponent)
          ((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
            sign r.band).domain))
      i sign (r : NormalizationRequest m)
      (hr : r ∈ ((X.plan array R).working.frameOverlay O).normalizations) (z : ℂ) (s : ℝ),
      0 ≤ s →
      z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
        sign r.band).domain →
      (∀ l, r.band ≤ l →
        |((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.determination
            sign r.band).scale l z).re| +
          logPlusNorm ((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.determination
            sign r.band).scale l z) ≤ s) →
      ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
        logPlusNorm ((Norm i sign r hr).jet w z) ≤ Kn * s + Kn := by
  classical
  let P := (X.plan array R).working.frameOverlay O
  let Nw := P.derivatives.sup List.length
  let Cn : NormalizationRequest m → ℝ := fun r => (X.normalization_logJetBound r Nw).choose
  let vals : Finset ℝ := insert 0 (P.normalizations.image Cn)
  let Kn : ℝ := vals.max' (Finset.insert_nonempty _ _)
  have hKn0 : 0 ≤ Kn := Finset.le_max' vals 0 (Finset.mem_insert_self _ _)
  have hoverBox := (X.overlay_room_controls array hO).2.2.1
  refine ⟨Kn, hKn0, ?_⟩
  intro ι T Ev Norm i sign r hr z s hs hz hscale w hw
  let Te := (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i
  rw [chartNormalization_formula_jet_eq (X.jet array) X.nodes_pos (Ev i) sign r
    (Norm i sign r hr) w hz]
  have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos (Ev i) sign r.band z hz
  have hin := flagScales_input_eq_scale X.extension Te hz hbg
  have hord : complexOrdinaryPart (Te.input z) ∈ Metric.ball (fun j => (b j : ℂ)) X.radius := by
    rw [normBg_ordinaryPart_input Te z]
    exact (X.boxRoom_sub (hoverBox (Te.room_ordinary_range hz).2)).2
  have hbd := (X.normalization_logJetBound r Nw).choose_spec.2 s hs (Te.input z) hord
    (fun l hl => by rw [hin l]; exact hscale l hl) w (Finset.le_sup (f := List.length) hw)
  have hCr : Cn r ≤ Kn :=
    Finset.le_max' vals (Cn r)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr, rfl⟩))
  exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_right hCr hs) hCr)

/-- Uniform jet bound for the terminal raw functions of a weighted charge chart on the larger
ordinary room of a plan's working request.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
private theorem weighted_terminal_rawJet_bound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (X.plan array R).working.RequestedMainLabel sign α →
      ∀ wd ∈ (X.plan array R).working.derivatives,
      ∀ (r : ((X.jet array).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw sign α).domain r →
        complexOrdinaryPart x ∈ (X.plan array R).working.ordinary.larger →
        ‖complexIndependentJet wd (((X.jet array).raw sign α).value r) x‖ ≤ Kt := by
  exact X.terminal_rawJet_bound array harray R

/-- Transfer the terminal representative bound to an evaluation on a retained frame overlay.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
theorem MixedWeightedChart.overlay_terminal_logBound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    {R O : PacketRequest m n k b} (hO : (X.plan array R).working.Refines O) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ {ι : Type} (T : ControlledPacketTests F b O ι)
      (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
        ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i)),
      (∀ i sign α z, z ∈ (Ev i).domain sign α →
        ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
          z ∈ ((T.test i).geometry.room sign' j).domain) →
      ∀ i sign α, α.1 = Fin.last m →
        ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign α →
        ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
        ∀ z, z ∈ (Ev i).domain sign α →
          logPlusNorm (((Ev i).raw sign α).jet w z) ≤ Kt := by
  obtain ⟨Kraw, _, hraw⟩ := weighted_terminal_rawJet_bound X array harray R
  let M₀ : ℝ := max 1 Kraw
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  refine ⟨Real.log M₀, Real.log_nonneg hM₀, ?_⟩
  intro ι T Ev hdom i sign α hlast hlabel w hw z hz
  have hlarge : O.ordinary.larger ⊆ (X.plan array R).working.ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sign', j, _, hzroom⟩ := hdom i sign α z hz
  let href : ((X.plan array R).working.frameOverlay O).Refines O :=
    PacketRequest.frameOverlay_refines_right hO
  let Te := (T.weaken href rfl).test i
  obtain ⟨_, r, _, hzW, _, hloc⟩ := ((Ev i).raw sign α).locally_represented z hz
  have hpoint := hloc z ⟨hzW, hz⟩
  have hord : complexOrdinaryPart (Te.input z) ∈ (X.plan array R).working.ordinary.larger := by
    have hval : complexOrdinaryPart (Te.input z) = (T.test i).ordinary.value z := by
      rw [show Te.input = (T.test i).input from PacketTest.weaken_input (T.test i) href]
      exact normBg_ordinaryPart_input (T.test i) z
    rw [hval]
    exact hlarge ((T.test i).room_ordinary_range hzroom).2
  apply normBg_logPlusNorm_le hM₀
  rw [hpoint.2 w]
  exact (hraw sign α hlast hlabel w hw r (Te.input z) hpoint.1 hord).trans (le_max_right 1 Kraw)

end Hilbert16.MixedLayers
