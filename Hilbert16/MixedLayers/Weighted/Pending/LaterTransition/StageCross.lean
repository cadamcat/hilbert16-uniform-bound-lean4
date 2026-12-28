import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.FringeCos
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Stage-crossing jet bounds and local germ readiness on bands with bins

On an active band `t.band` with `X.lead < t.band` and `t.band.val < X.binLimit`:
- `stageDiff_jets` proves that for each active bin `q` with `binModulus x₀ ∈ [2^{q-1}, 2^{q+1}]`,
  the weighted stage-crossing difference `(X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x`
  has all requested independent jets bounded by `K_cross * exp (-t.budget * Re Z_j)` beyond a
  threshold `H_cross`. Away from `X.binNode` the stage difference vanishes identically; at
  `t.band = X.binNode`, `X.pole_crossing` and `X.stage_close` give the exponential bin decay
  `exp (-a 2^q)`, which dominates every multiple of `Re Z_k` on the fringe of `X.binNode` by
  `fringe_scale_re_le_mul_norm`.
- `laterTransition_germ_ready` provides a rate threshold `H_germ` beyond which the hypotheses of
  `laterTransition_germ` hold at `x₀ = (T.test i).input z` on the fringe of `t.band`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Finite enumeration of all derivative words of exact length `d`. -/
private def stageCross_wordsOfLength (d : ℕ) : Finset (List (ComplexDerivativeSlot (n + k))) :=
  match d with
  | 0 => {[]}
  | d + 1 =>
    (Finset.univ : Finset (ComplexDerivativeSlot (n + k))).biUnion fun s =>
      (stageCross_wordsOfLength d).image (s :: ·)

private theorem stageCross_mem_wordsOfLength (v : List (ComplexDerivativeSlot (n + k))) :
    v ∈ stageCross_wordsOfLength (n := n) (k := k) v.length := by
  induction v with
  | nil => simp [stageCross_wordsOfLength]
  | cons s rest ih =>
    simp only [List.length_cons, stageCross_wordsOfLength, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨s, rest, ih, rfl⟩

/-- Finite enumeration of all derivative words of length at most `D`. -/
private def stageCross_wordsUpTo (D : ℕ) : Finset (List (ComplexDerivativeSlot (n + k))) :=
  (Finset.range (D + 1)).biUnion (stageCross_wordsOfLength (n := n) (k := k))

private theorem stageCross_mem_wordsUpTo {D : ℕ} {v : List (ComplexDerivativeSlot (n + k))}
    (hv : v.length ≤ D) : v ∈ stageCross_wordsUpTo (n := n) (k := k) D := by
  simp only [stageCross_wordsUpTo, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨v.length, Nat.lt_succ_of_le hv, stageCross_mem_wordsOfLength v⟩

/-- Uniform Leibniz factor over all derivative words of length at most `Dmax`. -/
private theorem stageCross_jet_mul_uniform (Dmax : ℕ) :
    ∃ Bmax : ℝ, 0 ≤ Bmax ∧
      ∀ (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ Dmax →
      ∀ (f g : ComplexSpace (n + k) → ℂ) (x₀ : ComplexSpace (n + k))
        (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
        0 ≤ Mf → 0 ≤ Mg →
        IsOpen U → x₀ ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
          ‖complexIndependentJet v f x₀‖ ≤ Mf) →
        (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
          ‖complexIndependentJet v g x₀‖ ≤ Mg) →
        ‖complexIndependentJet w (fun x => f x * g x) x₀‖ ≤ Bmax * Mf * Mg := by
  classical
  choose Bf hBf0 hBf using fun w : List (ComplexDerivativeSlot (n + k)) =>
    MixedWeightedChart.jet_mul_bound w
  let Bmax : ℝ := ∑ u ∈ stageCross_wordsUpTo (n := n) (k := k) Dmax, Bf u
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun u _ => hBf0 u
  refine ⟨Bmax, hBmax0, ?_⟩
  intro w hw f g x₀ U Mf Mg hMf0 hMg0 hU hx₀ hf hg hfB hgB
  have h1 := hBf w f g x₀ U Mf Mg hU hx₀ hf hg
    (fun v hv => hfB v (hv.trans hw)) (fun v hv => hgB v (hv.trans hw))
  have hBw : Bf w ≤ Bmax :=
    Finset.single_le_sum (fun u _ => hBf0 u) (stageCross_mem_wordsUpTo hw)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hBw hMf0) hMg0)

/-- Smoothness and Leibniz-sum jet bound for `w_fn x * ∑ c ∈ terms, exp_fn c x * diff_fn c x`. -/
private theorem stageCross_product_sum_jet_bound (Dmax : ℕ) (Bmax : ℝ) (hBmax0 : 0 ≤ Bmax)
    (hBmax : ∀ (w : List (ComplexDerivativeSlot (n + k))), w.length ≤ Dmax →
      ∀ (f g : ComplexSpace (n + k) → ℂ) (x₀ : ComplexSpace (n + k))
        (U : Set (ComplexSpace (n + k))) (Mf Mg : ℝ),
        0 ≤ Mf → 0 ≤ Mg →
        IsOpen U → x₀ ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
        (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
          ‖complexIndependentJet v f x₀‖ ≤ Mf) →
        (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
          ‖complexIndependentJet v g x₀‖ ≤ Mg) →
        ‖complexIndependentJet w (fun x => f x * g x) x₀‖ ≤ Bmax * Mf * Mg)
    (V : Set (ComplexSpace (n + k))) (x₀ : ComplexSpace (n + k)) (hV : IsOpen V) (hx₀ : x₀ ∈ V)
    (w_fn : ComplexSpace (n + k) → ℂ) (hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) w_fn V)
    (terms : Finset ℝ)
    (exp_fn diff_fn : ℝ → ComplexSpace (n + k) → ℂ)
    (hexp_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (exp_fn c) V)
    (hdiff_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (diff_fn c) V)
    (Mw Mexp Mdiff : ℝ) (hMw0 : 0 ≤ Mw) (hMexp0 : 0 ≤ Mexp) (hMdiff0 : 0 ≤ Mdiff)
    (hw_jet : ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
      ‖complexIndependentJet u w_fn x₀‖ ≤ Mw)
    (hexp_jet : ∀ c ∈ terms, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
      ‖complexIndependentJet u (exp_fn c) x₀‖ ≤ Mexp)
    (hdiff_jet : ∀ c ∈ terms, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
      ‖complexIndependentJet u (diff_fn c) x₀‖ ≤ Mdiff) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => w_fn x * ∑ c ∈ terms, exp_fn c x * diff_fn c x) V ∧
    ∀ word' : List (ComplexDerivativeSlot (n + k)), word'.length ≤ Dmax →
      ‖complexIndependentJet word' (fun x => w_fn x * ∑ c ∈ terms, exp_fn c x * diff_fn c x) x₀‖ ≤
        Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp * Mdiff)) := by
  classical
  have hterm_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => exp_fn c x * diff_fn c x) V :=
    fun c hc => (hexp_smooth c hc).mul (hdiff_smooth c hc)
  have hsum_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ c ∈ terms, exp_fn c x * diff_fn c x) V :=
    ContDiffOn.sum hterm_smooth
  refine ⟨hw_smooth.mul hsum_smooth, ?_⟩
  intro word' hword'
  have hMsum0 : 0 ≤ (terms.card : ℝ) * (Bmax * Mexp * Mdiff) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hBmax0 hMexp0) hMdiff0)
  have hsum_jet : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
      ‖complexIndependentJet v (fun x => ∑ c ∈ terms, exp_fn c x * diff_fn c x) x₀‖ ≤
        (terms.card : ℝ) * (Bmax * Mexp * Mdiff) := by
    intro v hv
    have heq := laterJet_finset_sum hV terms (fun c x => exp_fn c x * diff_fn c x)
      hterm_smooth v hx₀
    rw [heq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ terms, ‖complexIndependentJet v (fun x => exp_fn c x * diff_fn c x) x₀‖
        ≤ ∑ _c ∈ terms, (Bmax * Mexp * Mdiff) := by
          refine Finset.sum_le_sum fun c hc => ?_
          exact hBmax v hv (exp_fn c) (diff_fn c) x₀ V Mexp Mdiff hMexp0 hMdiff0 hV hx₀
            (hexp_smooth c hc) (hdiff_smooth c hc) (hexp_jet c hc) (hdiff_jet c hc)
      _ = (terms.card : ℝ) * (Bmax * Mexp * Mdiff) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact hBmax word' hword' w_fn (fun x => ∑ c ∈ terms, exp_fn c x * diff_fn c x) x₀ V
    Mw ((terms.card : ℝ) * (Bmax * Mexp * Mdiff)) hMw0 hMsum0 hV hx₀ hw_smooth hsum_smooth
    hw_jet hsum_jet

/-- Cauchy jet bound and smoothness on `Metric.ball x₀ r_w` for `exp (-(c : ℂ) * flagScales x j)`. -/
private theorem stageCross_exp_jet_bound (X : MixedWeightedChart word A) (j : Fin m)
    (Dmax : ℕ) (terms : Finset ℝ) (x₀ : ComplexSpace (n + k)) (r_w Rej : ℝ)
    (hr_w_pos : 0 < r_w) (hr_w1 : r_w ≤ 1) (hr_w_rad : r_w ≤ X.radius)
    (hordBall : complexOrdinaryPart x₀ ∈ Metric.ball (fun l => (b l : ℂ)) X.radius)
    (hsc_osc : ∀ x ∈ Metric.ball x₀ r_w,
      ‖flagScales X.baseExtension x j - flagScales X.baseExtension x₀ j‖ ≤ 1)
    (hRej0 : 0 ≤ Rej) (hRe_eq : (flagScales X.baseExtension x₀ j).re = Rej) :
    ∀ c ∈ terms,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp (-(c : ℂ) * flagScales X.baseExtension x j)) (Metric.ball x₀ r_w) ∧
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
        ‖complexIndependentJet u
            (fun x => Complex.exp (-(c : ℂ) * flagScales X.baseExtension x j)) x₀‖ ≤
          (Real.exp (∑ c' ∈ terms, |c'|) * ((Dmax : ℝ) + 1) ^ Dmax / r_w ^ Dmax) *
            Real.exp ((∑ c' ∈ terms, |c'|) * Rej) := by
  intro c hc
  let C_terms : ℝ := ∑ c' ∈ terms, |c'|
  have hC_terms0 : 0 ≤ C_terms := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc_le : |c| ≤ C_terms :=
    Finset.single_le_sum (f := fun c' => |c'|) (fun _ _ => abs_nonneg _) hc
  have hdom_ball : ∀ x ∈ Metric.ball x₀ r_w, complexOrdinaryPart x ∈ X.baseExtension.domain := by
    intro x hx
    have hnormOrd : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => ?_
      exact norm_le_pi_norm (x - x₀) (Fin.castAdd k l)
    have hx_dist : ‖x - x₀‖ < r_w := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hx₀_dist : ‖complexOrdinaryPart x₀ - (fun l => (b l : ℂ))‖ < X.radius := by
      simpa [Metric.mem_ball, dist_eq_norm] using hordBall
    have hx4 : complexOrdinaryPart x ∈ Metric.ball (fun l => (b l : ℂ)) (4 * X.radius) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub (complexOrdinaryPart x)
        (complexOrdinaryPart x₀) (fun l => (b l : ℂ))
      linarith [X.radius_pos]
    exact (X.ball_inside hx4).1.1.1
  have hana : AnalyticOnNhd ℂ
      (fun x => Complex.exp (-(c : ℂ) * flagScales X.baseExtension x j))
      (Metric.ball x₀ r_w) := by
    intro x hx
    apply AnalyticAt.cexp'
    exact analyticAt_const.mul (analyticOnNhd_flagScales X.baseExtension j x (hdom_ball x hx))
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp (-(c : ℂ) * flagScales X.baseExtension x j))
      (Metric.ball x₀ r_w) :=
    ContDiffOn.restrict_scalars ℝ (hana.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
  let M_exp : ℝ := Real.exp C_terms * Real.exp (C_terms * Rej)
  have hM_exp0 : 0 ≤ M_exp := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hbound : ∀ x ∈ Metric.ball x₀ r_w,
      ‖Complex.exp (-(c : ℂ) * flagScales X.baseExtension x j)‖ ≤ M_exp := by
    intro x hx
    rw [sameStage_exp_neg_mul_norm]
    dsimp only [M_exp]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hosc := hsc_osc x hx
    have hre_diff : |(flagScales X.baseExtension x j).re - Rej| ≤ 1 := by
      rw [← hRe_eq, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hosc
    have habs_re : |(flagScales X.baseExtension x j).re| ≤ 1 + Rej := by
      have h1 := (abs_sub_le_iff.mp hre_diff).1
      have h2 := (abs_sub_le_iff.mp hre_diff).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc -c * (flagScales X.baseExtension x j).re
        ≤ |-c * (flagScales X.baseExtension x j).re| := le_abs_self _
      _ = |c| * |(flagScales X.baseExtension x j).re| := by rw [abs_mul, abs_neg]
      _ ≤ C_terms * (1 + Rej) :=
          mul_le_mul hc_le habs_re (abs_nonneg _) hC_terms0
      _ = C_terms + C_terms * Rej := by ring
  refine ⟨hsmooth, ?_⟩
  intro u hu
  have hD1 : (0 : ℝ) < (Dmax : ℝ) + 1 := by positivity
  let δ : ℝ := r_w / ((Dmax : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr_w_pos hD1
  have hlt_rad : (u.length : ℝ) * δ < r_w := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_iff₀ hD1]
    have hlen : (u.length : ℝ) ≤ (Dmax : ℝ) := Nat.cast_le.mpr hu
    nlinarith
  have hy : x₀ ∈ Metric.ball x₀ (r_w - (u.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    linarith
  have hcauchy := ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbound u hδ hy
  have hpow := MixedWeightedChart.laterCauchy_pow_le hM_exp0 hr_w_pos hr_w1 hu
  refine hcauchy.trans (hpow.trans ?_)
  dsimp only [M_exp, C_terms]
  exact le_of_eq (by ring)

/-- `X.pole_crossing` transported along `hj_eq : j = X.binNode` with `eps := 1`. -/
private theorem stageCross_pole_crossing_band (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (W_req : PacketRequest m n k b)
    (hside : 2 + X.extraWeight ≤ W_req.minimumSideWeight)
    (M_ctrl : ℝ) (pw_ctrl : ℕ) (εm_ctrl : VanishingModulus)
    {j : Fin m} (hj_eq : j = X.binNode) :
    ∃ (Ka_cr e₀_cr : ℝ) (H_cr : RateThreshold m),
      0 ≤ Ka_cr ∧ 0 < e₀_cr ∧ (∀ e ∈ H_cr.comparisons, ChartComparison e) ∧
      ∀ T' : PacketTest F n b W_req,
        ChartControlledTest X.extension X.boxRoom M_ctrl pw_ctrl εm_ctrl T' →
        ChartTestRooms X.extension T' →
        ∀ sign z, z ∈ (T'.geometry.room sign j).fringe → H_cr.Ready T'.path z.re →
        ∀ q : ℤ, binModulus X.baseExtension X.binNode (T'.input z) ∈ binRange q →
          (∀ s, ¬ (X.basePres ν hν).Early (j.val + 1) s →
            ‖(X.basePres ν hν).argument s (T'.input z)‖ ≤ e₀_cr) →
          T'.input z ∈ (X.pres ν hν (bandStage X.binNode j.val) q).extractDomain (j.val + 1) ∧
          (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt (j.val + 1) (T'.input z)) ∧
          poleRatioSector (X.poleInverseRadius ν hν)
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) (T'.input z))) ∧
          poleRatioTransverse
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) (T'.input z))) ∧
          ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
            (X.poleLattices ν hν (j.val + 1)).Separated
              ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) (T'.input z))) delta ∧
            delta⁻¹ ≤ Real.exp Ka_cr *
              Real.exp (max 0 ((T'.geometry.determination sign j).scale j z).re) := by
  subst hj_eq
  obtain ⟨Ka_cr, e₀_cr, hKa0, he₀, hcr⟩ :=
    X.pole_crossing ν hν W_req hside M_ctrl pw_ctrl εm_ctrl
  obtain ⟨H_cr, hH_cr, hP_cr⟩ := hcr 1 zero_lt_one
  refine ⟨Ka_cr, e₀_cr, H_cr, hKa0, he₀, hH_cr, ?_⟩
  intro T' hctrl hrooms sign z hz hready q hbm harg
  obtain ⟨hdom, hreg, hsec, htr, delta, hdelta0, hdelta1, hsep, hlog⟩ :=
    hP_cr T' hctrl sign z hz hready (Or.inl hrooms) q hbm harg
  have hstage : bandStage X.binNode X.binNode.val = false := by
    unfold bandStage
    simp
  refine ⟨by simpa [MixedWeightedChart.pres, hstage] using hdom,
    hreg, hsec, htr, delta, hdelta0, hdelta1, hsep, ?_⟩
  have hinv_pos : 0 < delta⁻¹ := inv_pos.mpr hdelta0
  rw [← Real.exp_log hinv_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmax : ((T'.geometry.determination sign X.binNode).scale X.binNode z).re ≤
      max 0 ((T'.geometry.determination sign X.binNode).scale X.binNode z).re :=
    le_max_right _ _
  linarith

/-- `X.stage_close` transported along `hj_eq : j = X.binNode`. -/
private theorem stageCross_stage_close_band (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) {j : Fin m} (hj_eq : j = X.binNode)
    (α : Space (j.val + 1)) (v : List (ComplexDerivativeSlot (n + k))) :
    ∃ (Kc ac : ℝ) (N : ℕ), 0 ≤ Kc ∧ 0 < ac ∧
      ∀ (q : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ W → 0 < delta → delta ≤ 1 →
        ((X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt (j.val + 1) x) ∧
          poleRatioSector (X.poleInverseRadius ν hν)
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) ∧
          (X.poleLattices ν hν (j.val + 1)).Separated
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) delta) →
        poleRatioTransverse
          ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) →
        complexOrdinaryPart x ∈ X.boxRoom →
        x ∈ (X.pres ν hν (bandStage X.binNode j.val) q).extractDomain (j.val + 1) →
        x ∈ (X.pres ν hν (bandStage X.binNode (j.val + 1)) q).extractDomain (j.val + 1) →
        binModulus X.baseExtension X.binNode x ∈ binRange q →
        (∀ l : Fin m, j.val + 1 ≤ l.val → ‖flagScales X.baseExtension x l‖ ≤ W) →
        (∀ s, ‖(X.basePres ν hν).shifted (j.val + 1) s x‖ ≤ W) →
        ‖complexIndependentJet v (fun y =>
          (X.pres ν hν (bandStage X.binNode j.val) q).extract (j.val + 1) j.isLt α y -
            (X.pres ν hν (bandStage X.binNode (j.val + 1)) q).extract (j.val + 1) j.isLt α y) x‖ ≤
          Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q)) := by
  subst hj_eq
  obtain ⟨Kc, ac, N, hac, hsc⟩ := X.stage_close ν hν α v
  have hst0 : bandStage X.binNode X.binNode.val = false := by unfold bandStage; simp
  have hst1 : bandStage X.binNode (X.binNode.val + 1) = true := by unfold bandStage; simp
  refine ⟨max 0 Kc, ac, N, le_max_left _ _, hac, ?_⟩
  intro q W delta x hW1 hdelta0 hdelta1 hpole htr hbox hdom0 hdom1 hbm hscales hshift
  rw [hst0] at hdom0 ⊢
  rw [hst1] at hdom1 ⊢
  have h1 := hsc q W delta x hW1 hdelta0 hdelta1 hpole htr hbox hdom0 hdom1 hbm hscales hshift
  have hle : Kc ≤ max 0 Kc := le_max_right _ _
  have hpos : 0 ≤ delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q)) :=
    mul_nonneg (mul_nonneg (pow_nonneg (inv_pos.mpr hdelta0).le _)
      (pow_nonneg (zero_le_one.trans hW1) _)) (Real.exp_pos _).le
  have h1' : ‖complexIndependentJet v (fun y =>
      (X.pres ν hν false q).extract (X.binNode.val + 1) X.binNode.isLt α y -
        (X.pres ν hν true q).extract (X.binNode.val + 1) X.binNode.isLt α y) x‖ ≤
      Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q)) := h1
  refine h1'.trans ?_
  calc Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q))
      = Kc * (delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q))) := by ring
    _ ≤ max 0 Kc * (delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q))) :=
        mul_le_mul_of_nonneg_right hle hpos
    _ = max 0 Kc * delta⁻¹ ^ N * W ^ N * Real.exp (-(ac * (2 : ℝ) ^ q)) := by ring

/-- Uniform `(Kc_max, ac_min, N_max)` across all `c ∈ terms` and all words `v` of length `≤ Dmax`. -/
private theorem stageCross_stage_close_uniform (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) {j : Fin m} (hj_eq : j = X.binNode)
    (α : Space j.val) (terms : Finset ℝ) (Dmax : ℕ) :
    ∃ (Kc_max ac_min : ℝ) (N_max : ℕ), 0 ≤ Kc_max ∧ 0 < ac_min ∧
      ∀ c ∈ terms, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ Dmax →
      ∀ (q : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ W → 0 < delta → delta ≤ 1 →
        ((X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt (j.val + 1) x) ∧
          poleRatioSector (X.poleInverseRadius ν hν)
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) ∧
          (X.poleLattices ν hν (j.val + 1)).Separated
            ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) delta) →
        poleRatioTransverse
          ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt (j.val + 1) x)) →
        complexOrdinaryPart x ∈ X.boxRoom →
        x ∈ (X.pres ν hν (bandStage X.binNode j.val) q).extractDomain (j.val + 1) →
        x ∈ (X.pres ν hν (bandStage X.binNode (j.val + 1)) q).extractDomain (j.val + 1) →
        binModulus X.baseExtension X.binNode x ∈ binRange q →
        (∀ l : Fin m, j.val + 1 ≤ l.val → ‖flagScales X.baseExtension x l‖ ≤ W) →
        (∀ s, ‖(X.basePres ν hν).shifted (j.val + 1) s x‖ ≤ W) →
        ‖complexIndependentJet v (fun y =>
          (X.pres ν hν (bandStage X.binNode j.val) q).extract
              (j.val + 1) j.isLt (Fin.snoc α c) y -
            (X.pres ν hν (bandStage X.binNode (j.val + 1)) q).extract
              (j.val + 1) j.isLt (Fin.snoc α c) y) x‖ ≤
          Kc_max * delta⁻¹ ^ N_max * W ^ N_max * Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
  classical
  choose Kc_fn ac_fn N_fn hKc0 hac_pos hsc_fn using
    fun (c : ℝ) (v : List (ComplexDerivativeSlot (n + k))) =>
      stageCross_stage_close_band X ν hν hj_eq (Fin.snoc α c) v
  let S_pairs : Finset (ℝ × List (ComplexDerivativeSlot (n + k))) :=
    terms ×ˢ stageCross_wordsUpTo (n := n) (k := k) Dmax
  let N_max : ℕ := S_pairs.sup (fun p => N_fn p.1 p.2)
  let Kc_max : ℝ := ∑ p ∈ S_pairs, Kc_fn p.1 p.2
  have hKc_max0 : 0 ≤ Kc_max := Finset.sum_nonneg fun p _ => hKc0 p.1 p.2
  let ac_min : ℝ := if h : S_pairs.Nonempty then S_pairs.inf' h (fun p => ac_fn p.1 p.2) else 1
  have hac_min_pos : 0 < ac_min := by
    by_cases h : S_pairs.Nonempty
    · dsimp only [ac_min]
      rw [dif_pos h]
      exact (Finset.lt_inf'_iff h).mpr fun p _ => hac_pos p.1 p.2
    · simp [ac_min, h]
  refine ⟨Kc_max, ac_min, N_max, hKc_max0, hac_min_pos, ?_⟩
  intro c hc v hv q W delta x hW1 hdelta0 hdelta1 hpole htr hbox hdom0 hdom1 hbm hscales hshift
  have hmem_pair : (c, v) ∈ S_pairs :=
    Finset.mem_product.mpr ⟨hc, stageCross_mem_wordsUpTo hv⟩
  have hne : S_pairs.Nonempty := ⟨(c, v), hmem_pair⟩
  have h1 := hsc_fn c v q W delta x hW1 hdelta0 hdelta1 hpole htr hbox hdom0 hdom1 hbm hscales hshift
  have hKc_le : Kc_fn c v ≤ Kc_max :=
    Finset.single_le_sum (f := fun p => Kc_fn p.1 p.2) (fun p _ => hKc0 p.1 p.2) hmem_pair
  have hac_le : ac_min ≤ ac_fn c v := by
    dsimp only [ac_min]
    rw [dif_pos hne]
    exact Finset.inf'_le (fun p => ac_fn p.1 p.2) hmem_pair
  have hN_le : N_fn c v ≤ N_max := Finset.le_sup (f := fun p => N_fn p.1 p.2) hmem_pair
  have hinv1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta0).mpr hdelta1
  have hpow_d : delta⁻¹ ^ N_fn c v ≤ delta⁻¹ ^ N_max := pow_le_pow_right₀ hinv1 hN_le
  have hpow_W : W ^ N_fn c v ≤ W ^ N_max := pow_le_pow_right₀ hW1 hN_le
  have hexp_le : Real.exp (-(ac_fn c v * (2 : ℝ) ^ q)) ≤ Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right hac_le (zpow_pos (by norm_num) q).le)
  refine h1.trans ?_
  have hmul1 : Kc_fn c v * delta⁻¹ ^ N_fn c v ≤ Kc_max * delta⁻¹ ^ N_max :=
    mul_le_mul hKc_le hpow_d (pow_nonneg (zero_le_one.trans hinv1) _) hKc_max0
  have hmul2 : Kc_fn c v * delta⁻¹ ^ N_fn c v * W ^ N_fn c v ≤ Kc_max * delta⁻¹ ^ N_max * W ^ N_max :=
    mul_le_mul hmul1 hpow_W (pow_nonneg (zero_le_one.trans hW1) _)
      (mul_nonneg hKc_max0 (pow_nonneg (zero_le_one.trans hinv1) _))
  exact mul_le_mul hmul2 hexp_le (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg hKc_max0 (pow_nonneg (zero_le_one.trans hinv1) _))
      (pow_nonneg (zero_le_one.trans hW1) _))

set_option maxHeartbeats 1600000 in
/-- On the fringe of a band `t.band` with `X.lead < t.band` and `t.band.val < X.binLimit`, for any
bin `q` whose dyadic range `[2^{q-1}, 2^{q+1}]` contains the bin modulus of the test input, the
product `(X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x` is smooth on an open
neighbourhood of the test input and its requested independent jets decay at rate `t.budget`. -/
theorem MixedWeightedChart.stageDiff_jets (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (hj : X.lead < t.band) (hb : t.band.val < X.binLimit)
    (hν : 0 ≤ X.charge t.prefixValues) :
    ∃ (K_cross : ℝ) (H_cross : RateThreshold m),
      0 ≤ K_cross ∧
      (∀ e ∈ H_cross.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i word', word' ∈ (X.plan array R').working.derivatives →
        ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
          H_cross.Ready (T.test i).path z.re →
          ∀ q : ℤ, binModulus X.extension X.binNode ((T.test i).input z) ∈
              Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)) →
            (∃ V : Set (ComplexSpace (n + k)), IsOpen V ∧ (T.test i).input z ∈ V ∧
              ContDiffOn ℝ (⊤ : ℕ∞)
                (fun x => (X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x) V) ∧
            ‖complexIndependentJet word'
                (fun x => (X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x)
                ((T.test i).input z)‖ ≤
              K_cross * Real.exp (-t.budget *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  by_cases heq_bin : t.band = X.binNode
  · let ν : ℝ := X.charge t.prefixValues
    let P : FlagPresentation X.baseExtension := X.basePres ν hν
    let jn : ℕ := t.band.val
    let terms : Finset ℝ := ((X.plan array R').truncation t ht).terms
    let Dmax : ℕ := maxDerivativeLength (X.plan array R').working
    let mass : ℝ := ∑ s, ∑ l, |P.exponent s l|
    have hmass0 : 0 ≤ mass :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    let SW : ℝ := (X.plan array R').working.minimumSideWeight
    obtain ⟨hside_min, M_ctrl, pw_ctrl, εm_ctrl, hctrl⟩ := X.plan_chartControlled array R' T E'
    have hSWpos : 0 < SW := by linarith [X.extraWeight_nonneg]
    let theta : ℝ := mass / SW
    have htheta0 : 0 ≤ theta := div_nonneg hmass0 hSWpos.le
    -- Crossing and stage-close constants at `t.band = X.binNode`
    obtain ⟨Ka_cr, e₀_cr, H_cr, hKa_cr0, he₀_cr, hH_cr, hP_cr⟩ :=
      stageCross_pole_crossing_band X ν hν (X.plan array R').working hside_min
        M_ctrl pw_ctrl εm_ctrl heq_bin
    obtain ⟨eps_ext, heps_ext, hext_small⟩ := X.extract_small ν hν
    let e_min : ℝ := min e₀_cr eps_ext
    have he_min : 0 < e_min := lt_min he₀_cr heps_ext
    have he_min_cr : e_min ≤ e₀_cr := min_le_left _ _
    have he_min_ext : e_min ≤ eps_ext := min_le_right _ _
    obtain ⟨Kc_max, ac_min, N_max, hKc_max0, hac_min_pos, hsc_unif⟩ :=
      stageCross_stage_close_uniform X ν hν heq_bin t.prefixValues terms Dmax
    -- Factor bound, bin log radius, weight jet bound, and Leibniz uniform bound
    obtain ⟨Kf, hKf0, hKf⟩ := X.laterFactor_bound ν hν
    obtain ⟨C₁, hC₁pos, hbl⟩ := X.laterBinLog_radius t.band hb
    obtain ⟨Cw, hCw0, hCwU⟩ := X.laterWeightJet_uniform Dmax
    obtain ⟨Bmax, hBmax0, hBmax⟩ := stageCross_jet_mul_uniform (n := n) (k := k) Dmax
    let CW : ℝ := max 1 Kf
    have hCW1 : 1 ≤ CW := le_max_left _ _
    have hCW_Kf : Kf ≤ CW := le_max_right _ _
    -- Minimum first coordinate of the presentation exponents
    let coord : Fin P.count → ℝ := fun s =>
      P.exponent s ⟨flagFirstIndex (P.exponent s), sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩
    have hcoord_pos : ∀ s, 0 < coord s := fun s =>
      sameStage_flagFirstIndex_pos (P.exponent_positive s)
    have hne_P : (h : P.count ≠ 0) → (Finset.univ : Finset (Fin P.count)).Nonempty :=
      fun h => ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
    let muMin : ℝ := if h : P.count = 0 then 1 else
      (Finset.univ : Finset (Fin P.count)).inf' (hne_P h) coord
    have hmu : 0 < muMin := by
      by_cases h0 : P.count = 0
      · simp [muMin, h0]
      · dsimp only [muMin]
        rw [dif_neg h0]
        exact (Finset.lt_inf'_iff (hne_P h0)).mpr fun s _ => hcoord_pos s
    have hmu_le : ∀ s : Fin P.count, muMin ≤ coord s := by
      intro s
      have h0 : P.count ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) s.isLt)
      dsimp only [muMin]
      rw [dif_neg h0]
      exact Finset.inf'_le coord (Finset.mem_univ s)
    -- Logarithm absorption for `E_Wv := 2 * (m + 1) * Dmax + N_max`
    let E_Wv : ℕ := 2 * (m + 1) * Dmax + N_max
    obtain ⟨Tabs_cr, hTabs_cr1, habs_cr⟩ :=
      sameStage_exists_exp_over_buffer (E_Wv : ℝ) T.commonBound 1
        T.commonBound_positive zero_lt_one
    -- Fringe cosine domination for `M_need := R_rate + max 0 t.budget + 1`
    let C_terms : ℝ := ∑ c ∈ terms, |c|
    have hC_terms0 : 0 ≤ C_terms := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let R_rate : ℝ := 1 + C_terms + (N_max : ℝ) * theta + (N_max : ℝ)
    have hR_rate0 : 0 ≤ R_rate := by
      have : (0 : ℝ) ≤ N_max := Nat.cast_nonneg _
      positivity
    let M_need : ℝ := R_rate + max 0 t.budget + 1
    have hM_need_pos : 0 < M_need := by
      have : 0 ≤ max (0 : ℝ) t.budget := le_max_left _ _
      linarith
    let ε_fr : ℝ := (ac_min / 2) / M_need
    have hε_fr_pos : 0 < ε_fr := div_pos (by positivity) hM_need_pos
    obtain ⟨H_fr, hH_fr, hP_fr⟩ :=
      fringe_scale_re_le_mul_norm t.band (X.plan array R').working M_ctrl pw_ctrl εm_ctrl
        ε_fr hε_fr_pos
    -- Real-part floor `Rneed` for late arguments
    let logTerm_emin : ℝ := if Kf = 0 then 0 else max 0 (Real.log (Kf / e_min))
    have hlog_emin : Kf * Real.exp (-logTerm_emin) ≤ e_min :=
      sameStage_logTerm_small Kf e_min logTerm_emin he_min hKf0 rfl
    let Rneed : ℝ := max 1 ((2 / muMin) * logTerm_emin)
    have hRneed1 : 1 ≤ Rneed := le_max_left _ _
    have hRneed0 : 0 ≤ Rneed := zero_le_one.trans hRneed1
    have hRneed_emin : logTerm_emin ≤ (muMin / 2) * Rneed := by
      have h1 : (2 / muMin) * logTerm_emin ≤ Rneed := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ muMin / 2 by positivity)
      have hinv : (muMin / 2) * ((2 / muMin) * logTerm_emin) = logTerm_emin := by
        field_simp [hmu.ne']
      rwa [hinv] at h2
    obtain ⟨Tre, hTre1, hdivPow⟩ := sameStage_exists_exp_div_pow T.bufferBound Rneed
    -- Geometry error threshold
    let epsErr : ℝ := muMin / (2 * (1 + mass))
    have hepsErr : 0 < epsErr := by dsimp only [epsErr]; positivity
    obtain ⟨U_err, hU_err⟩ := Filter.eventually_atTop.1
      (T.geometry_error.tends_zero.eventually (gt_mem_nhds (lt_min hepsErr zero_lt_one)))
    have hm_pos : 0 < m := X.nodes_pos
    let last : Fin m := ⟨m - 1, by omega⟩
    let T₀ : ℝ := max Tre (max Tabs_cr 1)
    have hT₀_Tre : Tre ≤ T₀ := le_max_left _ _
    have hT₀_cr : Tabs_cr ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hT₀1 : 1 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
    -- Combined threshold `H_cross`
    let H_cross : RateThreshold m := ⟨
      ((H_cr.comparisons ++ H_fr.comparisons) ++
        T.threshold.comparisons.map (fun e => (e.1, max e.2 0))) ++
        ((List.finRange m).map (fun q => (.logarithm q, T₀)) ++
          [(.logarithm last, Real.exp U_err)])⟩
    have hH_cross : ∀ e ∈ H_cross.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · have hchart : ChartComparison e := by
            rcases List.mem_append.mp he with he | he
            · exact hH_cr e he
            · exact hH_fr e he
          rcases hchart with ⟨j, hj'⟩ | ⟨a, b', hab, hab'⟩
          · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons j
            exact ⟨t', ht', by rw [hj', h']⟩
          · obtain ⟨t', ht', h'⟩ := T.gap_comparisons a b' hab
            exact ⟨t', ht', by rw [hab', h']⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          exact ⟨q, hq, rfl⟩
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
          obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons q
          exact ⟨r, hr, hre.symm⟩
        · simp only [List.mem_singleton] at he
          subst e
          obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons last
          exact ⟨r, hr, hre.symm⟩
    -- Radii and prefactor `K_cross`
    let ρ_w : ℝ := min (min C₁ 1) X.radius
    have hρ_w_pos : 0 < ρ_w := lt_min (lt_min hC₁pos zero_lt_one) X.radius_pos
    have hρ_w1 : ρ_w ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hρ_w_C₁ : ρ_w ≤ C₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_w_rad : ρ_w ≤ X.radius := min_le_right _ _
    let C_w_const : ℝ := Cw / ρ_w ^ Dmax
    have hC_w_const0 : 0 ≤ C_w_const := div_nonneg hCw0 (pow_pos hρ_w_pos _).le
    let C_exp_const : ℝ := Real.exp C_terms * ((Dmax : ℝ) + 1) ^ Dmax / ρ_w ^ Dmax
    have hC_exp_const0 : 0 ≤ C_exp_const :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
        (pow_pos hρ_w_pos _).le
    let C_diff_const : ℝ := Kc_max * Real.exp ((N_max : ℝ) * Ka_cr) * CW ^ N_max
    have hC_diff_const0 : 0 ≤ C_diff_const :=
      mul_nonneg (mul_nonneg hKc_max0 (Real.exp_pos _).le)
        (pow_nonneg (zero_le_one.trans hCW1) _)
    let K_cross : ℝ :=
      Bmax * C_w_const * ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const)) *
        Real.exp (E_Wv : ℝ)
    have hK_cross0 : 0 ≤ K_cross :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hBmax0 hC_w_const0)
          (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg hBmax0 hC_exp_const0) hC_diff_const0)))
        (Real.exp_pos _).le
    refine ⟨K_cross, H_cross, hK_cross0, hH_cross, ?_⟩
    intro i word' hword z hz hready q hq_mod
    have hword_len : word'.length ≤ Dmax := Finset.le_sup (f := List.length) hword
    let T' := T.test i
    let geom := T'.geometry
    have hzRoom : z ∈ (geom.room t.sign t.band).domain := hz.1
    let x₀ : ComplexSpace (n + k) := T'.input z
    have hctrl_i : ChartControlledTest X.extension X.boxRoom M_ctrl pw_ctrl εm_ctrl T' := hctrl i
    have hrooms_i : ChartTestRooms X.extension T' := hrooms i
    have hOrd : complexOrdinaryPart x₀ = T'.ordinary.value z := by
      funext l
      simp [x₀, complexOrdinaryPart, PacketTest.input, Fin.append_left]
    have hbox : complexOrdinaryPart x₀ ∈ X.boxRoom := by
      rw [hOrd]
      exact hctrl_i.1 t.sign t.band z hzRoom
    have hordBall : complexOrdinaryPart x₀ ∈ Metric.ball (fun l => (b l : ℂ)) X.radius :=
      (X.boxRoom_sub hbox).2
    have hclosed2 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun l => (b l : ℂ)) (2 * X.radius) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [X.radius_pos]) hordBall)
    have hfacX₀ : ∀ s : Fin P.count, ‖P.factor s (complexOrdinaryPart x₀)‖ ≤ Kf :=
      fun s => hKf _ hclosed2 s
    have hbg : ∀ l, (geom.determination t.sign t.band).background z l =
        X.baseExtension.background (T'.ordinary.value z) l :=
      fun l => hctrl_i.2.1 t.sign t.band z hzRoom l
    have hscaleEq : ∀ l, flagScales X.baseExtension x₀ l =
        (geom.determination t.sign t.band).scale l z :=
      fun l => flagScales_input_eq_scale X.baseExtension T' hzRoom hbg l
    -- Unpack `H_cross.Ready`
    have hR_cr : H_cr.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
    have hR_fr : H_fr.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
    have hLog : ∀ r : Fin m, T₀ ≤ T'.path.referenceLog r z.re := by
      intro r
      have hmem0 : (RateExpression.logarithm r, T₀) ∈ H_cross.comparisons :=
        List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
      exact hready _ hmem0
    have hpathStart : T'.path.start < z.re := by
      have hzstart := hzRoom.1
      rw [geom.common_start] at hzstart
      exact lt_of_le_of_lt geom.path_start hzstart
    have hlastEq : T'.path.smallestNode = last := by
      apply Fin.ext
      have hlast := T'.path.smallest_last
      simp only [last]
      omega
    have hreadyLast : Real.exp U_err ≤ T'.path.referenceLog last z.re := by
      have hmem0 : (RateExpression.logarithm last, Real.exp U_err) ∈ H_cross.comparisons :=
        List.mem_append_right _ (List.mem_append_right _ (by simp))
      exact hready _ hmem0
    have hzU : U_err ≤ z.re := by
      rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
      exact hreadyLast
    have herr0 : geom.error.value z.re < min epsErr 1 :=
      lt_of_le_of_lt (T.geometry_error_le_of_mem_room hzRoom) (hU_err z.re hzU)
    have herr : geom.error.value z.re ≤ epsErr := le_trans herr0.le (min_le_left _ _)
    have herr1 : geom.error.value z.re ≤ 1 := le_trans herr0.le (min_le_right _ _)
    have hmassErr : mass * geom.error.value z.re ≤ muMin / 2 := by
      have hle : mass * geom.error.value z.re ≤ mass * epsErr :=
        mul_le_mul_of_nonneg_left herr hmass0
      have hhalf : mass / (2 * (1 + mass)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hmass0]
      calc mass * geom.error.value z.re ≤ mass * epsErr := hle
        _ = muMin * (mass / (2 * (1 + mass))) := by dsimp only [epsErr]; ring
        _ ≤ muMin * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hmu.le
        _ = muMin / 2 := by ring
    let Lj : ℝ := T'.path.referenceLog t.band z.re
    have hLj : T₀ ≤ Lj := hLog t.band
    have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hzRoom.1
    have hReGe : ∀ r : Fin m, t.band ≤ r →
        Rneed ≤ ((geom.determination t.sign t.band).scale r z).re := by
      intro r hr
      have hLr : Tre ≤ T'.path.referenceLog r z.re := le_trans hT₀_Tre (hLog r)
      have hret := geom.retained_buffer t.sign t.band r z hr hzRoom
      have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound i
      have hden : (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower ≤
          (1 + T'.path.referenceLog r z.re) ^ T.bufferBound :=
        pow_le_pow_right₀ (by linarith [hLog r, hT₀1]) hbuf
      have hdiv : Real.exp (T'.path.referenceLog r z.re) /
          (1 + T'.path.referenceLog r z.re) ^ T.bufferBound ≤
          T'.path.scale r z.re / (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower := by
        rw [FreePath.scale]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le
          (pow_pos (by linarith [hLog r, hT₀1]) _) hden
      exact le_trans (hdivPow _ hLr) (hdiv.trans hret)
    let Rej : ℝ := ((geom.determination t.sign t.band).scale t.band z).re
    have hRej : Rneed ≤ Rej := hReGe t.band le_rfl
    have hRej1 : 1 ≤ Rej := le_trans hRneed1 hRej
    have hRej0 : 0 ≤ Rej := zero_le_one.trans hRej1
    let Wv : ℝ := Real.exp (Lj + 1)
    have hWv1 : 1 ≤ Wv := Real.one_le_exp (by linarith)
    have hWv_pos : 0 < Wv := lt_of_lt_of_le zero_lt_one hWv1
    have hscales : ∀ l : Fin m, t.band ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Wv := by
      intro l hjl
      have hgap : 0 ≤ Lj - T'.path.referenceLog l z.re := by
        by_cases heq : t.band = l
        · subst heq; simp [Lj]
        · have hlt : t.band < l := lt_of_le_of_ne hjl heq
          obtain ⟨e, he, heqE⟩ := T.gap_comparisons t.band l hlt
          have hmem0 : (e.1, max e.2 0) ∈ H_cross.comparisons :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
          have h := hready (e.1, max e.2 0) hmem0
          change max e.2 0 ≤ e.1.eval T'.path z.re at h
          have heval : e.1.eval T'.path z.re = Lj - T'.path.referenceLog l z.re := by
            rw [heqE]
            simp [RateExpression.eval, Lj]
            ring
          exact le_trans (le_max_right _ _) (by rwa [heval] at h)
      rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hangular := geom.angular_real t.sign t.band l z hjl hzRoom
      have hlogupper : ((geom.determination t.sign t.band).logarithm l z).re ≤
          T'.path.referenceLog l z.re + geom.error.value z.re := by
        linarith [(abs_le.mp hangular).2]
      linarith [hgap, herr1]
    have hG_buf : Real.exp Lj / (T.commonBound * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
      have hbuf := geom.side_buffer t.sign t.band z hz
      have hSplus0 : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
          ((geom.determination t.sign t.band).scale r z).re :=
        Finset.sum_nonneg fun r hr => le_trans hRneed0 (hReGe r (Finset.mem_filter.mp hr).2.le)
      have hnn : 0 ≤ geom.sideWeight *
          ∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
            ((geom.determination t.sign t.band).scale r z).re :=
        mul_nonneg geom.sideWeight_positive.le hSplus0
      have hleft : Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
        have hbuf' : geom.sideWeight *
            (∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
              ((geom.determination t.sign t.band).scale r z).re) +
            Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
          simpa [FreePath.scale, Lj, Rej] using hbuf
        linarith
      have hden : geom.constant * Real.rpow Lj (geom.sidePower + 1) ≤
          T.commonBound * Real.rpow Lj (geom.sidePower + 1) :=
        mul_le_mul_of_nonneg_right (T.geometry_bound i) (Real.rpow_nonneg (by linarith) _)
      exact (div_le_div_of_nonneg_left (Real.exp_pos Lj).le
        (mul_pos geom.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hden).trans hleft
    have habs_cr_Lj : Real.exp ((E_Wv : ℝ) * Lj) ≤ Real.exp Rej := by
      have h := habs_cr Lj Rej geom.sidePower (le_trans hT₀_cr hLj) geom.sidePower_upper hG_buf
      simpa [one_mul] using h
    -- Argument bounds at `x₀`
    have hSide_pres : P.sideWeight ≤ geom.sideWeight :=
      (sameStage_pres_sideWeight_le X array R' t ht hν).trans T'.side_weight_guard
    obtain ⟨hRe_late, _⟩ :=
      sameStage_re_sum_lower P T' t.sign t.band z hz muMin Rneed hmu hRneed0 hmu_le
        hReGe hmassErr hSide_pres
    have harg_emin : ∀ s : Fin P.count, ¬ P.Early (jn + 1) s → ‖P.argument s x₀‖ ≤ e_min := by
      intro s hs
      have hidx : jn ≤ flagFirstIndex (P.exponent s) := by
        have h1 : jn + 1 ≤ flagFirstIndex (P.exponent s) := not_lt.mp hs
        omega
      have hsum : logTerm_emin ≤ ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x₀ l).re := by
        have h1 := hRe_late s hidx
        simpa [hscaleEq] using hRneed_emin.trans h1
      exact sameStage_argument_small_of_real P s x₀ Kf e_min logTerm_emin hKf0 hlog_emin (hfacX₀ s) hsum
    -- Radius `r_w` and bin logarithm `g_log`
    let r_w : ℝ := ρ_w / Wv ^ (m + 1)
    have hr_w_pos : 0 < r_w := div_pos hρ_w_pos (pow_pos hWv_pos _)
    have hr_w1 : r_w ≤ 1 :=
      (div_le_self hρ_w_pos.le (one_le_pow₀ hWv1)).trans hρ_w1
    have hr_w_rad : r_w ≤ X.radius :=
      (div_le_self hρ_w_pos.le (one_le_pow₀ hWv1)).trans hρ_w_rad
    have hr_w_C₁ : r_w ≤ C₁ / Wv ^ (m + 1) :=
      div_le_div_of_nonneg_right hρ_w_C₁ (pow_pos hWv_pos _).le
    obtain ⟨g_log, hg_ana, hg_mod, hg_osc, hg_bin, hg_sc⟩ :=
      hbl Wv hWv1 x₀ hordBall hscales r_w hr_w_pos hr_w_C₁
    have hbm_q : binModulus X.baseExtension X.binNode x₀ ∈ binRange q :=
      hg_bin q hq_mod x₀ (Metric.mem_ball_self hr_w_pos)
    -- Apply `stageCross_pole_crossing_band` and `X.extract_small` at `jn + 1`
    obtain ⟨hx₀_dom0, hreg, hsec, htr, delta, hdelta0, hdelta1, hsep, hdelta_inv⟩ :=
      hP_cr T' hctrl_i hrooms_i t.sign z hz hR_cr q hbm_q
        (fun s hs => (harg_emin s hs).trans he_min_cr)
    have hdelta_inv' : delta⁻¹ ≤ Real.exp Ka_cr * Real.exp Rej := by
      have hRej0' : 0 ≤ ((T'.geometry.determination t.sign t.band).scale t.band z).re := hRej0
      simpa [Rej, geom, max_eq_right hRej0'] using hdelta_inv
    have hx₀_dom1 : x₀ ∈ (X.pres ν hν (bandStage X.binNode (jn + 1)) q).extractDomain (jn + 1) := by
      apply X.rawPres_extractDomain_sub ν hν (bandStage X.binNode (jn + 1)) q (jn + 1)
      have hl_succ : X.lead.val < jn + 1 := by
        have := Fin.lt_def.mp hj
        omega
      refine hext_small q (jn + 1) x₀ hl_succ hbox hbm_q ?_
        (fun s hs => (harg_emin s hs).trans he_min_ext)
      intro hle_bin
      have hbad : t.band.val + 1 ≤ X.binNode.val := hle_bin
      rw [heq_bin] at hbad
      omega
    -- Shifted weight `W`
    let W : ℝ := CW * Wv * Real.exp (theta * Rej)
    have htheta_Rej : 0 ≤ theta * Rej := mul_nonneg htheta0 hRej0
    have hexp_theta1 : 1 ≤ Real.exp (theta * Rej) := Real.one_le_exp htheta_Rej
    have hW1 : 1 ≤ W :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCW1 hWv1) hexp_theta1
    have hWv_le_W : Wv ≤ W := by
      dsimp only [W]
      calc Wv = 1 * Wv * 1 := by ring
        _ ≤ CW * Wv * Real.exp (theta * Rej) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCW1 hWv_pos.le) hexp_theta1 zero_le_one
              (mul_nonneg (zero_le_one.trans hCW1) hWv_pos.le)
    have hscales_W : ∀ l : Fin m, jn + 1 ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
      intro l hl_le
      have hjl : t.band ≤ l := Fin.le_def.mpr (by omega)
      exact (hscales l hjl).trans hWv_le_W
    have hshift_W : ∀ s : Fin P.count, ‖P.shifted (jn + 1) s x₀‖ ≤ W := by
      intro s
      have hsh := sameStage_shifted_le P T' t.sign t.band z hz SW Kf hSWpos T'.side_weight_guard
        hKf0 (fun r hr => le_trans hRneed0 (hReGe r hr)) hscaleEq hfacX₀ s
      refine hsh.trans ?_
      dsimp only [W, theta, mass]
      calc Kf * Real.exp ((mass / SW) * Rej)
          ≤ (CW * 1) * Real.exp ((mass / SW) * Rej) :=
            mul_le_mul_of_nonneg_right (by linarith [hCW_Kf]) (Real.exp_pos _).le
        _ ≤ (CW * Wv) * Real.exp ((mass / SW) * Rej) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWv1 (zero_le_one.trans hCW1))
              (Real.exp_pos _).le
    -- Open neighbourhood `V` of `x₀`
    let U_dom : Set (ComplexSpace (n + k)) :=
      (X.pres ν hν (bandStage X.binNode jn) q).extractDomain (jn + 1) ∩
        (X.pres ν hν (bandStage X.binNode (jn + 1)) q).extractDomain (jn + 1)
    have hU_dom_open : IsOpen U_dom :=
      ((X.pres ν hν (bandStage X.binNode jn) q).isOpen_extractDomain (jn + 1)).inter
        ((X.pres ν hν (bandStage X.binNode (jn + 1)) q).isOpen_extractDomain (jn + 1))
    let V : Set (ComplexSpace (n + k)) := Metric.ball x₀ r_w ∩ U_dom
    have hV_open : IsOpen V := Metric.isOpen_ball.inter hU_dom_open
    have hx₀_V : x₀ ∈ V := ⟨Metric.mem_ball_self hr_w_pos, hx₀_dom0, hx₀_dom1⟩
    have hw_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) V :=
      (X.laterWeight_contDiffOn q x₀ r_w g_log hg_ana hg_mod).mono Set.inter_subset_left
    let exp_fn : ℝ → ComplexSpace (n + k) → ℂ :=
      fun c x => Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band)
    let diff_fn : ℝ → ComplexSpace (n + k) → ℂ := fun c x =>
      (X.pres ν hν (bandStage X.binNode jn) q).extract (jn + 1) t.band.isLt
          (Fin.snoc t.prefixValues c) x -
        (X.pres ν hν (bandStage X.binNode (jn + 1)) q).extract (jn + 1) t.band.isLt
          (Fin.snoc t.prefixValues c) x
    have hexp_all := stageCross_exp_jet_bound X t.band Dmax terms x₀ r_w Rej hr_w_pos hr_w1
      hr_w_rad hordBall (fun x hx => hg_sc x hx t.band le_rfl) hRej0
      (by rw [hscaleEq t.band])
    have hexp_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (exp_fn c) V :=
      fun c hc => (hexp_all c hc).1.mono Set.inter_subset_left
    have hdiff_smooth : ∀ c ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞) (diff_fn c) V := by
      intro c _
      have hana_diff : AnalyticOnNhd ℂ (diff_fn c) V := by
        intro x hx
        exact ((X.pres ν hν (bandStage X.binNode jn) q).analyticOnNhd_extract
          (jn + 1) t.band.isLt (Fin.snoc t.prefixValues c) x hx.2.1).sub
          ((X.pres ν hν (bandStage X.binNode (jn + 1)) q).analyticOnNhd_extract
            (jn + 1) t.band.isLt (Fin.snoc t.prefixValues c) x hx.2.2)
      exact ContDiffOn.restrict_scalars ℝ (hana_diff.contDiffOn hV_open.uniqueDiffOn)
    -- Jet bounds `Mw`, `Mexp`, `Mdiff` at `x₀`
    let Mw : ℝ := C_w_const * Wv ^ ((m + 1) * Dmax)
    have hMw0 : 0 ≤ Mw := mul_nonneg hC_w_const0 (pow_pos hWv_pos _).le
    have hrw_inv : Cw / r_w ^ Dmax = Mw := by
      dsimp only [r_w, Mw, C_w_const]
      rw [div_pow, div_div_eq_mul_div, ← pow_mul]
      ring
    have hw_jet : ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
        ‖complexIndependentJet u (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Mw := by
      intro u hu
      have h1 := hCwU q x₀ r_w g_log hr_w_pos hr_w1 hg_ana hg_mod hg_osc u hu
      have hden : r_w ^ Dmax ≤ r_w ^ u.length := pow_le_pow_of_le_one hr_w_pos.le hr_w1 hu
      have h2 : Cw / r_w ^ u.length ≤ Cw / r_w ^ Dmax :=
        div_le_div_of_nonneg_left hCw0 (pow_pos hr_w_pos _) hden
      rw [← hrw_inv]
      exact h1.trans h2
    let Mexp : ℝ := C_exp_const * Wv ^ ((m + 1) * Dmax) * Real.exp (C_terms * Rej)
    have hMexp0 : 0 ≤ Mexp :=
      mul_nonneg (mul_nonneg hC_exp_const0 (pow_pos hWv_pos _).le) (Real.exp_pos _).le
    have hexp_jet : ∀ c ∈ terms, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
        ‖complexIndependentJet u (exp_fn c) x₀‖ ≤ Mexp := by
      intro c hc u hu
      have h1 := (hexp_all c hc).2 u hu
      have hrew : (Real.exp C_terms * ((Dmax : ℝ) + 1) ^ Dmax / r_w ^ Dmax) *
          Real.exp (C_terms * Rej) = Mexp := by
        dsimp only [r_w, Mexp, C_exp_const]
        rw [div_pow, div_div_eq_mul_div, ← pow_mul]
        ring
      rwa [← hrew]
    let Mdiff : ℝ := Kc_max * delta⁻¹ ^ N_max * W ^ N_max * Real.exp (-(ac_min * (2 : ℝ) ^ q))
    have hMdiff0 : 0 ≤ Mdiff :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg hKc_max0 (pow_nonneg (inv_pos.mpr hdelta0).le _))
          (pow_nonneg (zero_le_one.trans hW1) _))
        (Real.exp_pos _).le
    have hdiff_jet : ∀ c ∈ terms, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ Dmax →
        ‖complexIndependentJet u (diff_fn c) x₀‖ ≤ Mdiff := fun c hc u hu =>
      hsc_unif c hc u hu q W delta x₀ hW1 hdelta0 hdelta1 ⟨hreg, hsec, hsep⟩ htr hbox
        hx₀_dom0 hx₀_dom1 hbm_q hscales_W hshift_W
    obtain ⟨hprod_smooth, hprod_jet⟩ :=
      stageCross_product_sum_jet_bound Dmax Bmax hBmax0 hBmax V x₀ hV_open hx₀_V
        (fun x => (X.weight q x : ℂ)) hw_smooth terms exp_fn diff_fn hexp_smooth hdiff_smooth
        Mw Mexp Mdiff hMw0 hMexp0 hMdiff0 hw_jet hexp_jet hdiff_jet
    refine ⟨⟨V, hV_open, hx₀_V, hprod_smooth⟩, ?_⟩
    have hjet0 := hprod_jet word' hword_len
    -- Combine `Mw`, `Mexp`, `Mdiff` into `K_cross * Real.exp (R_rate * Rej) * Real.exp (-(ac_min * 2^q))`
    have hd_pow : delta⁻¹ ^ N_max ≤ Real.exp ((N_max : ℝ) * Ka_cr) * Real.exp ((N_max : ℝ) * Rej) := by
      have hpow := pow_le_pow_left₀ (inv_pos.mpr hdelta0).le hdelta_inv' N_max
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow
      exact hpow
    have hW_pow : W ^ N_max =
        CW ^ N_max * Wv ^ N_max * Real.exp ((N_max : ℝ) * theta * Rej) := by
      have h1 : W ^ N_max = (CW * Wv) ^ N_max * (Real.exp (theta * Rej)) ^ N_max :=
        mul_pow (CW * Wv) (Real.exp (theta * Rej)) N_max
      rw [h1, mul_pow CW Wv N_max, ← Real.exp_nat_mul (theta * Rej) N_max, ← mul_assoc (N_max : ℝ)]
    have hMdiff_le : Mdiff ≤
        C_diff_const * Wv ^ N_max *
          (Real.exp ((N_max : ℝ) * Rej) * Real.exp ((N_max : ℝ) * theta * Rej)) *
          Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
      dsimp only [Mdiff, C_diff_const]
      rw [hW_pow]
      have h1 : Kc_max * delta⁻¹ ^ N_max ≤
          Kc_max * (Real.exp ((N_max : ℝ) * Ka_cr) * Real.exp ((N_max : ℝ) * Rej)) :=
        mul_le_mul_of_nonneg_left hd_pow hKc_max0
      have h2 := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ CW ^ N_max * Wv ^ N_max * Real.exp ((N_max : ℝ) * theta * Rej) by
          exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hCW1) _) (pow_pos hWv_pos _).le)
            (Real.exp_pos _).le)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(ac_min * (2 : ℝ) ^ q))).le
      refine h3.trans (le_of_eq ?_)
      ring
    have hWv_tot : Wv ^ ((m + 1) * Dmax) * Wv ^ ((m + 1) * Dmax) * Wv ^ N_max =
        Real.exp (E_Wv : ℝ) * Real.exp ((E_Wv : ℝ) * Lj) := by
      have hadd : (m + 1) * Dmax + (m + 1) * Dmax + N_max = E_Wv := by
        dsimp only [E_Wv]
        ring
      rw [← pow_add, ← pow_add, hadd]
      dsimp only [Wv]
      rw [← Real.exp_nat_mul, mul_add, mul_one, Real.exp_add]
      exact mul_comm _ _
    have hWv_le : Wv ^ ((m + 1) * Dmax) * Wv ^ ((m + 1) * Dmax) * Wv ^ N_max ≤
        Real.exp (E_Wv : ℝ) * Real.exp Rej := by
      rw [hWv_tot]
      exact mul_le_mul_of_nonneg_left habs_cr_Lj (Real.exp_pos _).le
    have hcomb : Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp * Mdiff)) ≤
        K_cross * Real.exp (R_rate * Rej) * Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
      have h1 : Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp * Mdiff)) ≤
          Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp *
            (C_diff_const * Wv ^ N_max *
              (Real.exp ((N_max : ℝ) * Rej) * Real.exp ((N_max : ℝ) * theta * Rej)) *
              Real.exp (-(ac_min * (2 : ℝ) ^ q))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMdiff_le (mul_nonneg hBmax0 hMexp0))
            (Nat.cast_nonneg _))
          (mul_nonneg hBmax0 hMw0)
      refine h1.trans ?_
      have hrew1 : Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp *
            (C_diff_const * Wv ^ N_max *
              (Real.exp ((N_max : ℝ) * Rej) * Real.exp ((N_max : ℝ) * theta * Rej)) *
              Real.exp (-(ac_min * (2 : ℝ) ^ q))))) =
          (Bmax * C_w_const * ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const))) *
            (Wv ^ ((m + 1) * Dmax) * Wv ^ ((m + 1) * Dmax) * Wv ^ N_max) *
            (Real.exp (C_terms * Rej) * Real.exp ((N_max : ℝ) * theta * Rej) *
              Real.exp ((N_max : ℝ) * Rej)) *
            Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
        dsimp only [Mw, Mexp]
        ring
      rw [hrew1]
      have h2 : (Bmax * C_w_const * ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const))) *
            (Wv ^ ((m + 1) * Dmax) * Wv ^ ((m + 1) * Dmax) * Wv ^ N_max) ≤
          K_cross * Real.exp Rej := by
        have hnonneg : 0 ≤ Bmax * C_w_const *
            ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const)) :=
          mul_nonneg (mul_nonneg hBmax0 hC_w_const0)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg hBmax0 hC_exp_const0) hC_diff_const0))
        calc (Bmax * C_w_const * ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const))) *
              (Wv ^ ((m + 1) * Dmax) * Wv ^ ((m + 1) * Dmax) * Wv ^ N_max)
            ≤ (Bmax * C_w_const * ((terms.card : ℝ) * (Bmax * C_exp_const * C_diff_const))) *
                (Real.exp (E_Wv : ℝ) * Real.exp Rej) :=
              mul_le_mul_of_nonneg_left hWv_le hnonneg
          _ = K_cross * Real.exp Rej := by dsimp only [K_cross]; ring
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2
          (mul_nonneg
            (mul_nonneg (Real.exp_pos (C_terms * Rej)).le (Real.exp_pos ((N_max : ℝ) * theta * Rej)).le)
            (Real.exp_pos ((N_max : ℝ) * Rej)).le))
        (Real.exp_pos (-(ac_min * (2 : ℝ) ^ q))).le
      refine h3.trans (le_of_eq ?_)
      have hexp_R : Real.exp Rej * (Real.exp (C_terms * Rej) *
          Real.exp ((N_max : ℝ) * theta * Rej) * Real.exp ((N_max : ℝ) * Rej)) =
          Real.exp (R_rate * Rej) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [R_rate]
        ring
      calc K_cross * Real.exp Rej *
            (Real.exp (C_terms * Rej) * Real.exp ((N_max : ℝ) * theta * Rej) *
              Real.exp ((N_max : ℝ) * Rej)) *
            Real.exp (-(ac_min * (2 : ℝ) ^ q))
          = K_cross * (Real.exp Rej * (Real.exp (C_terms * Rej) *
              Real.exp ((N_max : ℝ) * theta * Rej) * Real.exp ((N_max : ℝ) * Rej))) *
              Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by ring
        _ = K_cross * Real.exp (R_rate * Rej) * Real.exp (-(ac_min * (2 : ℝ) ^ q)) := by
            rw [hexp_R]
    -- Fringe cosine domination: `Real.exp (R_rate * Rej) * Real.exp (-(ac_min * 2^q)) ≤ Real.exp (-t.budget * Rej)`
    have hfr_le : Rej ≤ ε_fr * ‖(geom.determination t.sign t.band).scale t.band z‖ :=
      hP_fr T' hctrl_i.testControls t.sign z hz hR_fr
    have hnorm_bin : ‖(geom.determination t.sign t.band).scale t.band z‖ ≤ (2 : ℝ) ^ q * 2 := by
      have h1 : ‖(geom.determination t.sign t.band).scale t.band z‖ =
          binModulus X.extension X.binNode x₀ := by
        rw [← hscaleEq t.band, heq_bin]
        rfl
      rw [h1, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) q]
      exact hq_mod.2
    have hM_Rej : M_need * Rej ≤ ac_min * (2 : ℝ) ^ q := by
      calc M_need * Rej
          ≤ M_need * (ε_fr * ‖(geom.determination t.sign t.band).scale t.band z‖) :=
            mul_le_mul_of_nonneg_left hfr_le hM_need_pos.le
        _ = (ac_min / 2) * ‖(geom.determination t.sign t.band).scale t.band z‖ := by
            dsimp only [ε_fr]
            field_simp [hM_need_pos.ne']
        _ ≤ (ac_min / 2) * ((2 : ℝ) ^ q * 2) :=
            mul_le_mul_of_nonneg_left hnorm_bin (by positivity)
        _ = ac_min * (2 : ℝ) ^ q := by ring
    have hexp_budget :
        Real.exp (R_rate * Rej) * Real.exp (-(ac_min * (2 : ℝ) ^ q)) ≤
          Real.exp (-t.budget * Rej) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hbud_M : (R_rate + t.budget) * Rej ≤ M_need * Rej := by
        apply mul_le_mul_of_nonneg_right _ hRej0
        dsimp only [M_need]
        linarith [le_max_right (0 : ℝ) t.budget]
      linarith [hM_Rej]
    calc ‖complexIndependentJet word'
            (fun x => (X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x) x₀‖
        ≤ Bmax * Mw * ((terms.card : ℝ) * (Bmax * Mexp * Mdiff)) := hjet0
      _ ≤ K_cross * Real.exp (R_rate * Rej) * Real.exp (-(ac_min * (2 : ℝ) ^ q)) := hcomb
      _ = K_cross * (Real.exp (R_rate * Rej) * Real.exp (-(ac_min * (2 : ℝ) ^ q))) := by ring
      _ ≤ K_cross * Real.exp (-t.budget * Rej) :=
          mul_le_mul_of_nonneg_left hexp_budget hK_cross0
  · refine ⟨0, ⟨[]⟩, le_rfl, fun _ h => by simp at h, ?_⟩
    intro i word' _ z _ _ q _
    have hzero : (fun x => (X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x) =
        fun _ => (0 : ℂ) := by
      funext x
      rw [X.stageDiff_eq_zero_of_ne array R' t ht hν heq_bin q x, mul_zero]
    rw [hzero]
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, contDiffOn_const⟩, ?_⟩
    rw [laterJet_zero word', zero_mul, norm_zero]

set_option maxHeartbeats 1600000 in
/-- Beyond a rate threshold `H_germ`, at every fringe point `z` of `t.band` the hypotheses of
`laterTransition_germ` hold at `x₀ = (T.test i).input z`, giving an open neighbourhood `U` of `x₀`
and a set `Q` of at most `3` active bins on which `transitionFun` decomposes into `sameStageRem`
and `stageDiff`. -/
theorem MixedWeightedChart.laterTransition_germ_ready (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (hj : X.lead < t.band) (hb : t.band.val < X.binLimit)
    (hν : 0 ≤ X.charge t.prefixValues) :
    ∃ H_germ : RateThreshold m,
      (∀ e ∈ H_germ.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H_germ.Ready (T.test i).path z.re →
        ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (T.test i).input z ∈ U ∧
          ∃ Q : Finset ℤ, Q.card ≤ 3 ∧
            (∀ q ∈ Q, binModulus X.extension X.binNode ((T.test i).input z) ∈
              Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1))) ∧
            Set.EqOn (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
              (fun x => ∑ q ∈ Q, (X.weight q x : ℂ) *
                (X.sameStageRem array R' t ht hν q x + X.stageDiff array R' t ht hν q x)) U := by
  classical
  let ν : ℝ := X.charge t.prefixValues
  let P : FlagPresentation X.baseExtension := X.basePres ν hν
  let jn : ℕ := t.band.val
  let terms : Finset ℝ := ((X.plan array R').truncation t ht).terms
  let mass : ℝ := ∑ s, ∑ l, |P.exponent s l|
  have hmass0 : 0 ≤ mass :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨_, M_ctrl, pw_ctrl, εm_ctrl, hctrl⟩ := X.plan_chartControlled array R' T E'
  obtain ⟨C₁, hC₁pos, hbl⟩ := X.laterBinLog_radius t.band hb
  obtain ⟨Kf, hKf0, hKf⟩ := X.laterFactor_bound ν hν
  obtain ⟨eps_ext, heps_ext, hext_small⟩ := X.extract_small ν hν
  -- Final small constants for `c ∈ terms`
  choose δ_fn hδ_pos hδ_small using fun c : ℝ =>
    X.final_small ν hν (X.finalBin (Fin.snoc t.prefixValues c))
  let δ_min : ℝ := if h : terms.Nonempty then terms.inf' h δ_fn else 1
  have hδ_min_pos : 0 < δ_min := by
    by_cases h : terms.Nonempty
    · dsimp only [δ_min]
      rw [dif_pos h]
      exact (Finset.lt_inf'_iff h).mpr fun c _ => hδ_pos c
    · simp [δ_min, h]
  have hδ_min_le : ∀ c ∈ terms, δ_min ≤ δ_fn c := by
    intro c hc
    have h : terms.Nonempty := ⟨c, hc⟩
    dsimp only [δ_min]
    rw [dif_pos h]
    exact Finset.inf'_le δ_fn hc
  let e_min : ℝ := min eps_ext δ_min
  have he_min : 0 < e_min := lt_min heps_ext hδ_min_pos
  have he_min_ext : e_min ≤ eps_ext := min_le_left _ _
  have he_min_δ : e_min ≤ δ_min := min_le_right _ _
  -- Far bins threshold for `R₀ := 2 ^ (B_fin + 2)`
  let B_fin : ℕ := ∑ c ∈ terms, (X.finalBin (Fin.snoc t.prefixValues c)).natAbs
  let R₀ : ℝ := (2 : ℝ) ^ ((B_fin : ℤ) + 2)
  have hR₀_pos : 0 < R₀ := zpow_pos (by norm_num) _
  obtain ⟨H_far, hH_far, hP_far⟩ :=
    X.far_bins (X.plan array R').working M_ctrl pw_ctrl εm_ctrl R₀
  -- Minimum first coordinate of the presentation exponents
  let coord : Fin P.count → ℝ := fun s =>
    P.exponent s ⟨flagFirstIndex (P.exponent s), sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩
  have hcoord_pos : ∀ s, 0 < coord s := fun s =>
    sameStage_flagFirstIndex_pos (P.exponent_positive s)
  have hne_P : (h : P.count ≠ 0) → (Finset.univ : Finset (Fin P.count)).Nonempty :=
    fun h => ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
  let muMin : ℝ := if h : P.count = 0 then 1 else
    (Finset.univ : Finset (Fin P.count)).inf' (hne_P h) coord
  have hmu : 0 < muMin := by
    by_cases h0 : P.count = 0
    · simp [muMin, h0]
    · dsimp only [muMin]
      rw [dif_neg h0]
      exact (Finset.lt_inf'_iff (hne_P h0)).mpr fun s _ => hcoord_pos s
  have hmu_le : ∀ s : Fin P.count, muMin ≤ coord s := by
    intro s
    have h0 : P.count ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) s.isLt)
    dsimp only [muMin]
    rw [dif_neg h0]
    exact Finset.inf'_le coord (Finset.mem_univ s)
  -- Real-part floor `Rneed` for late arguments
  let logTerm_emin : ℝ := if Kf = 0 then 0 else max 0 (Real.log (Kf / e_min))
  have hlog_emin : Kf * Real.exp (-logTerm_emin) ≤ e_min :=
    sameStage_logTerm_small Kf e_min logTerm_emin he_min hKf0 rfl
  let Rneed : ℝ := max 1 ((2 / muMin) * logTerm_emin)
  have hRneed1 : 1 ≤ Rneed := le_max_left _ _
  have hRneed0 : 0 ≤ Rneed := zero_le_one.trans hRneed1
  have hRneed_emin : logTerm_emin ≤ (muMin / 2) * Rneed := by
    have h1 : (2 / muMin) * logTerm_emin ≤ Rneed := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ muMin / 2 by positivity)
    have hinv : (muMin / 2) * ((2 / muMin) * logTerm_emin) = logTerm_emin := by
      field_simp [hmu.ne']
    rwa [hinv] at h2
  obtain ⟨Tre, hTre1, hdivPow⟩ := sameStage_exists_exp_div_pow T.bufferBound Rneed
  -- Geometry error threshold
  let epsErr : ℝ := muMin / (2 * (1 + mass))
  have hepsErr : 0 < epsErr := by dsimp only [epsErr]; positivity
  obtain ⟨U_err, hU_err⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds (lt_min hepsErr (by norm_num : (0 : ℝ) < 1 / 10))))
  have hm_pos : 0 < m := X.nodes_pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let H_germ : RateThreshold m := ⟨
    (H_far.comparisons ++ T.threshold.comparisons.map (fun e => (e.1, max e.2 0))) ++
      ((List.finRange m).map (fun q => (.logarithm q, Tre)) ++
        [(.logarithm last, Real.exp U_err)])⟩
  have hH_germ : ∀ e ∈ H_germ.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases hH_far e he with ⟨j, hj'⟩ | ⟨a, b', hab, hab'⟩
        · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons j
          exact ⟨t', ht', by rw [hj', h']⟩
        · obtain ⟨t', ht', h'⟩ := T.gap_comparisons a b' hab
          exact ⟨t', ht', by rw [hab', h']⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨q, hq, rfl⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons q
        exact ⟨r, hr, hre.symm⟩
      · simp only [List.mem_singleton] at he
        subst e
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons last
        exact ⟨r, hr, hre.symm⟩
  refine ⟨H_germ, hH_germ, ?_⟩
  intro i z hz hready
  let T' := T.test i
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room t.sign t.band).domain := hz.1
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hctrl_i : ChartControlledTest X.extension X.boxRoom M_ctrl pw_ctrl εm_ctrl T' := hctrl i
  have hrooms_i : ChartTestRooms X.extension T' := hrooms i
  have hOrd : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext l
    simp [x₀, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hbox : complexOrdinaryPart x₀ ∈ X.boxRoom := by
    rw [hOrd]
    exact hctrl_i.1 t.sign t.band z hzRoom
  have hordBall : complexOrdinaryPart x₀ ∈ Metric.ball (fun l => (b l : ℂ)) X.radius :=
    (X.boxRoom_sub hbox).2
  have hclosed2 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun l => (b l : ℂ)) (2 * X.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [X.radius_pos]) hordBall)
  have hfacX₀ : ∀ s : Fin P.count, ‖P.factor s (complexOrdinaryPart x₀)‖ ≤ Kf :=
    fun s => hKf _ hclosed2 s
  have hbg : ∀ l, (geom.determination t.sign t.band).background z l =
      X.baseExtension.background (T'.ordinary.value z) l :=
    fun l => hctrl_i.2.1 t.sign t.band z hzRoom l
  have hscaleEq : ∀ l, flagScales X.baseExtension x₀ l =
      (geom.determination t.sign t.band).scale l z :=
    fun l => flagScales_input_eq_scale X.baseExtension T' hzRoom hbg l
  -- Plan room membership of `complexOrdinaryPart x₀`
  have hord_plan : complexOrdinaryPart x₀ ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working := by
    rw [hOrd]
    let P_init := raisePlanJetOrder
      ((buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest) 2
    have hrange := T'.room_ordinary_range hzRoom
    have hinside : (X.plan array R').working.ordinary.larger ⊆ X.planRoom array P_init.working :=
      fitPlanRoom_inside P_init (X.planRoom array P_init.working)
        (X.isOpen_planRoom array P_init.working) (X.germ_mem_planRoom array P_init.working)
    exact hinside hrange.2
  -- Unpack `H_germ.Ready`
  have hR_far : H_far.Ready T'.path z.re := fun e he =>
    hready e (List.mem_append_left _ (List.mem_append_left _ he))
  have hLog : ∀ r : Fin m, Tre ≤ T'.path.referenceLog r z.re := by
    intro r
    have hmem0 : (RateExpression.logarithm r, Tre) ∈ H_germ.comparisons :=
      List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
    exact hready _ hmem0
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [geom.common_start] at hzstart
    exact lt_of_le_of_lt geom.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U_err ≤ T'.path.referenceLog last z.re := by
    have hmem0 : (RateExpression.logarithm last, Real.exp U_err) ∈ H_germ.comparisons :=
      List.mem_append_right _ (List.mem_append_right _ (by simp))
    exact hready _ hmem0
  have hzU : U_err ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr0 : geom.error.value z.re < min epsErr (1 / 10) :=
    lt_of_le_of_lt (T.geometry_error_le_of_mem_room hzRoom) (hU_err z.re hzU)
  have herr : geom.error.value z.re ≤ epsErr := le_trans herr0.le (min_le_left _ _)
  have herr10 : geom.error.value z.re ≤ 1 / 10 := le_trans herr0.le (min_le_right _ _)
  have herr1 : geom.error.value z.re ≤ 1 := by linarith
  have hmassErr : mass * geom.error.value z.re ≤ muMin / 2 := by
    have hle : mass * geom.error.value z.re ≤ mass * epsErr :=
      mul_le_mul_of_nonneg_left herr hmass0
    have hhalf : mass / (2 * (1 + mass)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hmass0]
    calc mass * geom.error.value z.re ≤ mass * epsErr := hle
      _ = muMin * (mass / (2 * (1 + mass))) := by dsimp only [epsErr]; ring
      _ ≤ muMin * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hmu.le
      _ = muMin / 2 := by ring
  let Lj : ℝ := T'.path.referenceLog t.band z.re
  have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hzRoom.1
  have hReGe : ∀ r : Fin m, t.band ≤ r →
      Rneed ≤ ((geom.determination t.sign t.band).scale r z).re := by
    intro r hr
    have hLr : Tre ≤ T'.path.referenceLog r z.re := hLog r
    have hret := geom.retained_buffer t.sign t.band r z hr hzRoom
    have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound i
    have hden : (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower ≤
        (1 + T'.path.referenceLog r z.re) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith [hLog r, hTre1]) hbuf
    have hdiv : Real.exp (T'.path.referenceLog r z.re) /
        (1 + T'.path.referenceLog r z.re) ^ T.bufferBound ≤
        T'.path.scale r z.re / (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower := by
      rw [FreePath.scale]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (pow_pos (by linarith [hLog r, hTre1]) _) hden
    exact le_trans (hdivPow _ hLr) (hdiv.trans hret)
  let Wv : ℝ := Real.exp (Lj + 1)
  have hWv1 : 1 ≤ Wv := Real.one_le_exp (by linarith)
  have hWv_pos : 0 < Wv := lt_of_lt_of_le zero_lt_one hWv1
  have hscales : ∀ l : Fin m, t.band ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Wv := by
    intro l hjl
    have hgap : 0 ≤ Lj - T'.path.referenceLog l z.re := by
      by_cases heq : t.band = l
      · subst heq; simp [Lj]
      · have hlt : t.band < l := lt_of_le_of_ne hjl heq
        obtain ⟨e, he, heqE⟩ := T.gap_comparisons t.band l hlt
        have hmem0 : (e.1, max e.2 0) ∈ H_germ.comparisons :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have h := hready (e.1, max e.2 0) hmem0
        change max e.2 0 ≤ e.1.eval T'.path z.re at h
        have heval : e.1.eval T'.path z.re = Lj - T'.path.referenceLog l z.re := by
          rw [heqE]
          simp [RateExpression.eval, Lj]
          ring
        exact le_trans (le_max_right _ _) (by rwa [heval] at h)
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := geom.angular_real t.sign t.band l z hjl hzRoom
    have hlogupper : ((geom.determination t.sign t.band).logarithm l z).re ≤
        T'.path.referenceLog l z.re + geom.error.value z.re := by
      linarith [(abs_le.mp hangular).2]
    linarith [hgap, herr1]
  have hSide_pres : P.sideWeight ≤ geom.sideWeight :=
    (sameStage_pres_sideWeight_le X array R' t ht hν).trans T'.side_weight_guard
  obtain ⟨hRe_late, _⟩ :=
    sameStage_re_sum_lower P T' t.sign t.band z hz muMin Rneed hmu hRneed0 hmu_le
      hReGe hmassErr hSide_pres
  have harg_emin : ∀ s : Fin P.count, ¬ P.Early (jn + 1) s → ‖P.argument s x₀‖ ≤ e_min := by
    intro s hs
    have hidx : jn ≤ flagFirstIndex (P.exponent s) := by
      have h1 : jn + 1 ≤ flagFirstIndex (P.exponent s) := not_lt.mp hs
      omega
    have hsum : logTerm_emin ≤ ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x₀ l).re := by
      have h1 := hRe_late s hidx
      simpa [hscaleEq] using hRneed_emin.trans h1
    exact sameStage_argument_small_of_real P s x₀ Kf e_min logTerm_emin hKf0 hlog_emin (hfacX₀ s) hsum
  -- Far bins lower bound at `x₀`
  have hbm_ge_R₀ : R₀ ≤ binModulus X.extension X.binNode x₀ := by
    have hord_val : T'.ordinary.value z ∈ Metric.ball (fun l => (b l : ℂ)) X.radius := by
      rw [← hOrd]
      exact hordBall
    exact hP_far T' hrooms_i hctrl_i.2.2.2.2.2.2.2.1 hctrl_i.2.2.2.2.2.2.2.2.1
      hctrl_i.2.2.2.2.2.2.2.2.2.1 hctrl_i.2.2.2.2.2.2.2.2.2.2.1
      t.sign t.band z hb hzRoom hord_val herr10 hR_far
  have hpos_bm : 0 < binModulus X.extension X.binNode x₀ := hR₀_pos.trans_le hbm_ge_R₀
  let r_w : ℝ := min C₁ 1 / Wv ^ (m + 1)
  have hr_w_pos : 0 < r_w := div_pos (lt_min hC₁pos zero_lt_one) (pow_pos hWv_pos _)
  have hr_w_C₁ : r_w ≤ C₁ / Wv ^ (m + 1) :=
    div_le_div_of_nonneg_right (min_le_left _ _) (pow_pos hWv_pos _).le
  obtain ⟨g_log, hg_ana, hg_mod, _, hg_bin, _⟩ :=
    hbl Wv hWv1 x₀ hordBall hscales r_w hr_w_pos hr_w_C₁
  -- Apply `X.laterTransition_germ`
  obtain ⟨U, hU_open, hx₀_U, _, Q, hQ_card, hQ_mem, hU_eq⟩ :=
    X.laterTransition_germ array harray R' t ht hpres hj hb hν x₀ r_w hr_w_pos
      g_log hg_ana hg_mod hpos_bm hord_plan (by
        intro hbleq
        refine ⟨?_, ?_⟩
        · intro q hq_mod
          refine ⟨?_, ?_⟩
          · intro c hc
            have hpow_le : (2 : ℝ) ^ ((B_fin : ℤ) + 2) ≤ (2 : ℝ) ^ (q + 1) :=
              hbm_ge_R₀.trans hq_mod.2
            have hexp_le : (B_fin : ℤ) + 2 ≤ q + 1 :=
              (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow_le
            have hB_le_q : (B_fin : ℤ) ≤ q := by omega
            have hc_abs : (X.finalBin (Fin.snoc t.prefixValues c)).natAbs ≤ B_fin :=
              Finset.single_le_sum (f := fun c' => (X.finalBin (Fin.snoc t.prefixValues c')).natAbs)
                (fun _ _ => Nat.zero_le _) hc
            have hc_int : X.finalBin (Fin.snoc t.prefixValues c) ≤ (B_fin : ℤ) :=
              Int.le_natAbs.trans (Int.ofNat_le.mpr hc_abs)
            exact hc_int.trans hB_le_q
          · have hbm_q : binModulus X.baseExtension X.binNode x₀ ∈ binRange q :=
              hg_bin q hq_mod x₀ (Metric.mem_ball_self hr_w_pos)
            have hstage_true : bandStage X.binNode (jn + 1) = true := by
              unfold bandStage
              have : X.binNode.val < jn + 1 := by
                have := X.binNode_lt_binLimit
                omega
              simp [this]
            rw [← hstage_true]
            apply X.rawPres_extractDomain_sub ν hν (bandStage X.binNode (jn + 1)) q (jn + 1)
            have hl_succ : X.lead.val < jn + 1 := by
              have := Fin.lt_def.mp hj
              omega
            refine hext_small q (jn + 1) x₀ hl_succ hbox hbm_q ?_
              (fun s hs => (harg_emin s hs).trans he_min_ext)
            intro hle_bin
            have := X.binNode_lt_binLimit
            omega
        · intro c hc
          apply X.rawPres_extractDomain_sub ν hν true (X.finalBin (Fin.snoc t.prefixValues c)) (jn + 1)
          exact hδ_small c (jn + 1) x₀ (le_of_eq hbleq.symm) hbox
            (fun s hs => (harg_emin s hs).trans (he_min_δ.trans (hδ_min_le c hc))))
  exact ⟨U, hU_open, hx₀_U, Q, hQ_card, hQ_mem, hU_eq⟩

end Hilbert16.MixedLayers
