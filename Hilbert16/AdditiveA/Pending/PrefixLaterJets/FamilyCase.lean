import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FamilyTransition
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.JetsOfBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ShiftNorm
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TermCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.WithRoom
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # Later transition jets from a finite family of prefactor terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 16000000 in
/-- Later transition jets from a finite family of prefactor terms without bins: if, on the points of
the ordinary ball whose band-`j` and band-`(j+1)` evaluation points lie in the wide room, the
transition function is the family transition of the terms `e ∈ S` (ordinary factor `o e`, shift `ν e`,
kernel `kf e` without parameter), with kernels holomorphic on the wide room and polynomially bounded
on the middle room, and the side weight pays the loss of every term, the jets decay at the budget.
Source: `06-additive.tex:1366–1434`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_of_family_fun (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hlast : t.band.val + 1 ≤ m) (f : ComplexSpace (n + k) → ℂ)
    {κ : Type*} (S : Finset κ) (νf : κ → Space m) (o : κ → ComplexSpace n → ℂ)
    (kf : κ → (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hν : ∀ e ∈ S, exponentOfCoordinates m (νf e) ∈ additivePrefactorShifts hmodel X G word)
    (hoan : ∀ e, AnalyticOnNhd ℂ (o e) (additiveGeomOrdDomain X G))
    (hkan : ∀ e, AnalyticOnNhd ℂ (kf e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G})
    (hkbd₀ : ∀ e, ∃ Mk ck : ℝ, 0 ≤ Mk ∧ 0 ≤ ck ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G → ‖kf e y‖ ≤ Mk * (1 + ‖y.1‖) ^ ck)
    (hloss : ∀ e ∈ S, 4 * laterTermLoss hmodel X G t
        ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).cutoff
        (νf e) ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight)
    (hid : ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
        additiveGeomWideRoom hmodel X G →
      (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1, complexOrdinaryPart x) ∈
        additiveGeomWideRoom hmodel X G →
      f x =
        (∑ e ∈ S, o e (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
              paramExtract (additiveGeomPresentation hmodel X G) (kf e) (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)) -
          ∑ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms,
            Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
            ∑ e ∈ S, o e (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (νf e) x *
                paramExtract (additiveGeomPresentation hmodel X G) (kf e) (fun _ => 0) (t.band.val + 1)
                  t.band.isLt ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) x)) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (f)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hWopen : IsOpen (additiveGeomWideRoom hmodel X G) :=
    isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)
  set P' := presentationWithRoom P (additiveGeomWideRoom hmodel X G) hWopen with hP'def
  have hcount : 0 < P'.count := by show 0 < 5 + 6 * m; omega
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set cut := tr.cutoff with hcutdef
  have hcut_eq : cut = max 0 t.budget + 1 := rfl
  have hcut0 : 0 ≤ cut := by rw [hcut_eq]; have := le_max_left 0 t.budget; linarith
  have hcutB : t.budget + 1 ≤ cut := by rw [hcut_eq]; have := le_max_right 0 t.budget; linarith
  -- the family constants
  obtain ⟨Cst, hCst0, hfam⟩ := paramExtract_family_transition P' hcount t.band.val t.band.isLt
    t.prefixValues cut S νf
  -- the kernel and prefactor bounds
  choose Mk ck hMk0 hck0 hkbd using hkbd₀
  have hob : ∀ e : κ, ∃ Ko : ℝ, 0 ≤ Ko ∧
      ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G), ‖o e w‖ ≤ Ko := by
    intro e
    have hρo := additiveOrdRadius_pos X G
    have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆ additiveGeomOrdDomain X G :=
      Metric.closedBall_subset_ball (by linarith)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
      ((hoan e).continuousOn.mono hsub)
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
  choose Ko hKo0 hKo using hob
  -- the balls of the fringe
  obtain ⟨ρ, Kf, Cp, Pw, H₀, hρ, hρ1, hKf1, hH₀, hball⟩ :=
    additive_fringe_ball_le hmodel X G word R' T hrooms t.sign t.band hlast 1 1 one_pos
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  set Nf : κ → ℕ := fun e =>
    P'.matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) +
      P'.transitionDegree t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
        (cut - νf e ⟨t.band.val, t.band.isLt⟩) + 1 with hNf
  set cardf : κ → ℝ := fun e =>
    ((P'.droppedPairs t.band.val t.band.isLt
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
        (cut - νf e ⟨t.band.val, t.band.isLt⟩)
        (P'.transitionDegree t.band.val t.band.isLt
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
          (cut - νf e ⟨t.band.val, t.band.isLt⟩))).card : ℝ) with hcardf
  set Lf : κ → ℝ := fun e =>
    laterTermLoss hmodel X G t cut (νf e) with hLf
  set Mk' : κ → ℝ := fun e =>
    Mk e * (1 + (Kf + 2)) ^ ck e with hMk'
  set A : ℝ := ∑ e ∈ S, Ko e * Cst e * Mk' e * cardf e * (Kf / ρ) ^ (Nf e) * Real.exp (Lf e + cut)
    with hAdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ => by
    have := hKo0 e; have := hCst0 e; have := hMk0 e
    have : 0 ≤ Mk' e := by rw [hMk']; positivity
    have : 0 ≤ cardf e := by rw [hcardf]; positivity
    have : 0 ≤ (Kf / ρ) ^ (Nf e) := pow_nonneg (div_nonneg (by linarith) hρ.le) _
    positivity
  refine later_jets_of_ball_bounds hmodel X G word R' T t
    f H₀ hH₀ A (max Cp 0) (1 / 2) Pw hA0
    (le_max_right _ _) (by norm_num) ?_
  intro i' z hz hready
  obtain ⟨hscale, hr1, ρx, hρx, hρx1, hρxC, hy⟩ := hball i' z hz hready
  set r : ℝ := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hrdef
  set sw : ℝ := (T.test i').geometry.sideWeight with hswdef
  have hsw0 : 0 < sw := (T.test i').geometry.sideWeight_positive
  have hswmin : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight ≤ sw :=
    (T.test i').side_weight_guard
  have hr0 : 0 ≤ r := by linarith
  set W : ℝ := Kf * Real.exp (em * (r / sw + 1)) with hWdef
  have hW1 : 1 ≤ W := by
    rw [hWdef]
    have : 0 ≤ em * (r / sw + 1) := mul_nonneg hem0 (by positivity)
    exact one_le_mul_of_one_le_of_one_le hKf1 (Real.one_le_exp this)
  -- the transition as a function near the test input
  set g : ComplexSpace (n + k) → ℂ := fun x =>
    (∑ e ∈ S, o e (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
          paramExtract P (kf e) (fun _ => 0) t.band.val t.band.isLt.le
            (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)) -
      ∑ c ∈ tr.terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
          ⟨t.band.val, t.band.isLt⟩) *
        ∑ e ∈ S, o e (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (νf e) x *
            paramExtract P (kf e) (fun _ => 0) (t.band.val + 1) t.band.isLt
              ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) x) with hgdef
  have hterms : ∀ c ∈ tr.terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues := fun c hc' => ((tr.exact_terms c).mp hc').1
  -- the rooms at the points of the ball
  have hrooms01 : ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
      ((P.pointAt t.band.val y).1, complexOrdinaryPart y) ∈ additiveGeomWideRoom hmodel X G ∧
      ((P.pointAt (t.band.val + 1) y).1, complexOrdinaryPart y) ∈ additiveGeomWideRoom hmodel X G := by
    intro y hyb
    obtain ⟨-, hpoly, hcur, -, -, -⟩ := hy y hyb
    refine ⟨?_, ?_⟩
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_).1
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_).1
      rw [sub_self, norm_zero]; exact hρ.le
  have hfg : ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
      f y = g y := by
    intro y hyb
    obtain ⟨h0, h1⟩ := hrooms01 y hyb
    exact hid y (hy y hyb).1 h0 h1
  have hUopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    hWopen.preimage (continuous_fst.prodMk continuous_snd.snd)
  -- analyticity of the transition near the test input
  have hgan : ∀ y ∈ Metric.ball ((T.test i').input z) ρx, AnalyticAt ℂ g y := by
    intro y hyb
    obtain ⟨hy32, -⟩ := hy y hyb
    obtain ⟨h0, h1⟩ := hrooms01 y hyb
    have hρo := additiveOrdRadius_pos X G
    have hgeom : complexOrdinaryPart y ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hy32
    have hE : complexOrdinaryPart y ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    have hord : ∀ e : κ,
        AnalyticAt ℂ (fun x => o e (complexOrdinaryPart x)) y :=
      fun e => analyticAt_comp_of (analyticAt_complexOrdinaryPart_local y) (hoan e _ hgeom)
    have hscl : AnalyticAt ℂ (fun x => flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) y :=
      (analyticAt_pi_iff.mp (analyticAt_flagScales_local (additiveChartExtension G) y hE)) _
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun e _ => ?_)
      (Finset.analyticAt_fun_sum _ fun c _ => ?_)
    · refine (hord e).mul ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P (hkan e) _ _ _ hgeom analyticAt_const h0
    · refine (analyticAt_const.mul hscl).cexp.mul (Finset.analyticAt_fun_sum _ fun e _ => ?_)
      refine (hord e).mul ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
      exact analyticAt_paramExtract P (hkan e) _ _ _ hgeom analyticAt_const h1
  have hfan : AnalyticOnNhd ℂ f
      (Metric.ball ((T.test i').input z) ρx) := by
    intro y hyb
    refine (hgan y hyb).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with y' hy'
    exact (hfg y' hy').symm
  refine ⟨hr0, ρx, hρx, hρx1,
    hρxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hfan, ?_⟩
  intro y hyb
  rw [hfg y hyb]
  obtain ⟨hy32, hpoly, hcur, hlat, hRj, hfac, -⟩ := hy y hyb
  have hRj0 : 0 ≤ (flagScales (additiveChartExtension G) y ⟨t.band.val, t.band.isLt⟩).re := by
    have : r - 1 ≤ (flagScales (additiveChartExtension G) y t.band).re := hRj
    change 0 ≤ (flagScales (additiveChartExtension G) y t.band).re; linarith
  -- the shift bound of the late scales
  have hshift_le : ∀ ν : Space m, ‖flagShiftFrom (additiveChartExtension G) (t.band.val + 1) ν y‖ ≤
      Real.exp ((∑ l : Fin m, |ν l|) * (r / sw + 1)) := by
    intro ν
    rw [norm_flagShiftFrom]
    apply Real.exp_le_exp.mpr
    refine later_shift_succ_neg_le ν (fun l => (flagScales (additiveChartExtension G) y l).re) t.band.val
      (r / sw + 1) (by positivity) fun l hl => hlat l (Fin.lt_def.mpr hl)
  have hbound := hfam kf (fun e => o e (complexOrdinaryPart y))
    (fun _ => 0) y (fun _ => {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G})
    (fun e _ => ⟨hUopen, hkan e, fun y' hy' => hy'⟩) tr.terms Mk' ρ W
    (fun c hc' => ((tr.exact_terms c).mp hc').2)
    (fun e he a ha hβ => prefactor_term_coverage hmodel X G word R' t ht (νf e) (hν e he) a ha hβ)
    hρ hρ1 hW1
    (fun e _ y' hy'2 hy'd => by
      obtain ⟨hmid, hnorm⟩ := hpoly y' hy'2 hy'd
      refine ⟨additiveGeomMidRoom_subset_wideRoom hmodel X G hmid, ?_⟩
      have h1 := hkbd e (y'.1, (0, y'.2)) hmid
      refine h1.trans ?_
      rw [hMk']
      refine mul_le_mul_of_nonneg_left ?_ (hMk0 e)
      exact Real.rpow_le_rpow (by positivity) (by simp only; linarith) (hck0 e))
    hcur
    (fun u => by
      simp only [FlagPresentation.shifted, norm_mul]
      have h1 := hshift_le (P.exponent u)
      have h2 := hfac u
      have h3 : (∑ l : Fin m, |P.exponent u l|) ≤ em := by
        rw [hemdef, additivePrefixExponentMass]
        have hs : (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤
            ∑ t' : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l| :=
          Finset.single_le_sum (f := fun t' => ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        have hc' : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤ _
        linarith
      have h4 : Real.exp ((∑ l : Fin m, |P.exponent u l|) * (r / sw + 1)) ≤ Real.exp (em * (r / sw + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3 (by positivity))
      rw [hWdef, mul_comm Kf]
      exact mul_le_mul (h1.trans h4) h2 (norm_nonneg _) (Real.exp_pos _).le)
    hRj0
  have hpe : ∀ (e : κ) (j : ℕ) (hj : j ≤ m) (α : Space j),
      paramExtract P' (kf e) (fun _ => 0) j hj α y = paramExtract P (kf e) (fun _ => 0) j hj α y :=
    fun e j hj α => paramExtract_presentationWithRoom P _ hWopen (kf e) (fun _ => 0) j hj α y
  simp only [hpe] at hbound
  refine hbound.trans ?_
  rw [hAdef, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have hL : Lf e = (∑ l : Fin m, |νf e l|) + em * ((Nf e : ℕ) : ℝ) := by
    simp only [hLf, hNf, laterTermLoss]
    push_cast
    rfl
  have hMk'0 : 0 ≤ Mk' e := by rw [hMk']; have := hMk0 e; positivity
  have hcard0 : 0 ≤ cardf e := by rw [hcardf]; positivity
  have hRj' : r - 1 ≤ (flagScales (additiveChartExtension G) y ⟨t.band.val, t.band.isLt⟩).re := hRj
  exact later_term_scalar (norm_nonneg _) (hKo e _ hy32) (norm_nonneg _) (hshift_le (νf e))
    (hCst0 e) hMk'0 hcard0 rfl (by linarith) hρ hcut0 hRj' hL hsw0 ((hloss e he).trans hswmin) hcutB hr0


/-- The statement for the transition function itself. -/
theorem later_jets_of_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hlast : t.band.val + 1 < m)
    {κ : Type*} (S : Finset κ) (νf : κ → Space m) (o : κ → ComplexSpace n → ℂ)
    (kf : κ → (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hν : ∀ e ∈ S, exponentOfCoordinates m (νf e) ∈ additivePrefactorShifts hmodel X G word)
    (hoan : ∀ e, AnalyticOnNhd ℂ (o e) (additiveGeomOrdDomain X G))
    (hkan : ∀ e, AnalyticOnNhd ℂ (kf e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G})
    (hkbd₀ : ∀ e, ∃ Mk ck : ℝ, 0 ≤ Mk ∧ 0 ≤ ck ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G → ‖kf e y‖ ≤ Mk * (1 + ‖y.1‖) ^ ck)
    (hloss : ∀ e ∈ S, 4 * laterTermLoss hmodel X G t
        ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).cutoff
        (νf e) ≤
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight)
    (hid : ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
        additiveGeomWideRoom hmodel X G →
      (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1, complexOrdinaryPart x) ∈
        additiveGeomWideRoom hmodel X G →
      additiveTransitionFun hmodel X G word t
          ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms x =
        (∑ e ∈ S, o e (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
              paramExtract (additiveGeomPresentation hmodel X G) (kf e) (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)) -
          ∑ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms,
            Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
            ∑ e ∈ S, o e (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (νf e) x *
                paramExtract (additiveGeomPresentation hmodel X G) (kf e) (fun _ => 0) (t.band.val + 1)
                  t.band.isLt ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) x)) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  later_jets_of_family_fun hmodel X G word R' T hrooms t ht hlast.le _ S νf o kf hν hoan hkan hkbd₀ hloss hid

end Hilbert16.AdditiveA
