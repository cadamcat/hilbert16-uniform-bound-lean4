import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.Retest.FormalArray
/-!
# Differentiated bounds of a chart re-evaluation from raw-label bounds
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Sources and normalizations are fixed before every numerical loss level. The source package
retains the input's five numerical bounds for all levels; the fixed uniform constant absorbs the
bounded chart background jets. The prescribed transitions and all static estimates are preserved. -/

private lemma chart_complexOrdinaryPart_input {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

private lemma chart_complexIndependentJet_zero (w : List (ComplexDerivativeSlot n)) :
    complexIndependentJet w (fun _ : ComplexSpace n => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    rw [complexIndependentJet, ih]
    funext x
    change fderiv ℝ (fun _ : ComplexSpace n => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

private lemma chartRoom_subset_preimage {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (hroom : R.ordinary.larger ⊆ E.domain)
    (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain ⊆ chartPreimage T E.domain := by
  intro z hz
  exact ⟨(T.room_ordinary_range hz).1,
    hroom (T.room_ordinary_range hz).2⟩

private lemma chartBackgroundLog_nonneg (M : ℝ) :
    0 ≤ max 1 (Real.log (max 1 M)) := le_trans zero_le_one (le_max_left _ _)

private lemma one_le_chartBackgroundLog (M : ℝ) :
    1 ≤ max 1 (Real.log (max 1 M)) := le_max_left _ _

private lemma chartLogPlusNorm_bound {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    logPlusNorm z ≤ max 1 (Real.log (max 1 M)) := by
  have h1 : max 1 ‖z‖ ≤ max 1 M := max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc
    logPlusNorm z = Real.log (max 1 ‖z‖) := rfl
    _ ≤ Real.log (max 1 M) := Real.log_le_log hp h1
    _ ≤ max 1 (Real.log (max 1 M)) := le_max_right _ _

private lemma chartBackgroundJet_norm_le (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ}
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {sign : Bool} {j l : Fin m} {w : List (ComplexDerivativeSlot (n + k))}
    (hw : w ∈ R.derivatives) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    ‖(E'.background sign j l).jet w z‖ ≤ M := by
  have hp : z ∈ chartPreimage T E.domain :=
    ⟨(T.room_ordinary_range hz).1, hroom (T.room_ordinary_range hz).2⟩
  rw [hE.background_jet sign j l w z hp]
  apply hM l w hw (T.input z)
  rw [chart_complexOrdinaryPart_input]
  exact (T.room_ordinary_range hz).2

private lemma chartBackgroundRawJet_norm_le (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed E')
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {roomSign labelSign : Bool} {roomBand labelBand : Fin m}
    (α : Space labelBand.val) (l : Fin m)
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room roomSign roomBand).domain) :
    ‖(E'.backgroundRaw l labelSign ⟨labelBand.castSucc, α⟩).jet w z‖ ≤ M := by
  have hp : z ∈ chartPreimage T E.domain :=
    ⟨(T.room_ordinary_range hz).1,
      hroom (T.room_ordinary_range hz).2⟩
  rw [hE.backgroundRaw_jet l labelSign ⟨labelBand.castSucc, α⟩ w z hp]
  by_cases hα : α = 0
  · subst α
    rw [show ((flagBackgroundRaw E l ⟨labelBand.castSucc, (0 : Space labelBand.val)⟩).value none) =
        (fun x => E.background (complexOrdinaryPart x) l) from by
          funext x
          change (if (0 : Space labelBand.val) = 0 then
            E.background (complexOrdinaryPart x) l else 0) = _
          simp]
    apply hM l w hw (T.input z)
    rw [chart_complexOrdinaryPart_input]
    exact (T.room_ordinary_range hz).2
  · rw [show ((flagBackgroundRaw E l ⟨labelBand.castSucc, α⟩).value none) =
        (fun _ => (0 : ℂ)) from by
          funext x
          change (if α = 0 then E.background (complexOrdinaryPart x) l else 0) = 0
          simp [hα]]
    rw [chart_complexIndependentJet_zero]
    simpa using hM0

/-- A raw label requested on the selected window is read on the seed
domain. Re-evaluating the chart changes no main raw domain.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158. -/
private lemma chartRawDomain (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (B : RawPacketBounds T E')
    (ready : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (i : ι) (s : Bool) (α : PacketLabel m) (z : ℂ)
    (time : (T.test i).InWindow B.threshold z.re)
    (use : (T.test i).MainDemandAt R s α z) : z ∈ (E' i).domain s α := by
  rw [(hE i).domain]
  exact (ready i z time).1 s α use

private lemma chartSafeColumn (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (B : RawPacketBounds T E') (i : ι) {u L : ℝ} (hL : 0 ≤ L)
    (hraw : RawSafeColumn (E' i) B.threshold B.constant u)
    (covered : ∀ s α (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).MainDemandAt R s α z → z ∈ (E' i).domain s α)
    (hscale : ∀ sign j z, z ∈ ((T.test i).geometry.room sign j).belowSide →
      B.threshold.Ready (T.test i).path z.re →
        1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hscaleEnt : ∀ sign j (h : 0 < j.val) z,
      z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
      z ∈ ((T.test i).geometry.room sign j).domain →
      B.threshold.Ready (T.test i).path z.re →
        1 ≤ (((T.test i).geometry.determination sign j).scale j z).re)
    (hbg : ∀ sign j α l, RequestedBackgroundLabel R sign j α l →
      ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
        z.re = u → B.threshold.Ready (T.test i).path z.re →
          logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L)
    (hbgEnt : ∀ sign j (hj : 0 < j.val) α l, RequestedBackgroundLabel R sign j α l →
      (T.test i).path.scale j u / Real.rpow ((T.test i).path.referenceLog j u)
        ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j →
      ∀ w ∈ R.derivatives, ∀ z,
        z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
        z ∈ ((T.test i).geometry.room sign j).domain → B.threshold.Ready (T.test i).path z.re →
        |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
          (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
            R.collarWindowConstant * Real.log (2 + (T.test i).path.enteringExceptional j) →
          logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L) :
    SafeColumn (E' i) B.threshold (B.constant + L) u := by
  refine {
    growth := ?_
    entering := ?_
    background_growth := ?_
    background_entering := ?_ }
  · intro sign j α w hw z hz hzu hwr hdem
    have hZ := hscale sign j z hz hwr.2
    have hZpos : 0 < (((T.test i).geometry.determination sign j).scale j z).re :=
      lt_of_lt_of_le one_pos hZ
    exact (hraw.growth sign j α (hdem.requestedMainLabel) w hw z hz (covered _ _ z hwr hdem) hzu hwr.2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hZpos.le)
  · intro sign j hj α hEnter w hw z hcol hdom hwr hdem hwin
    have hZ := hscaleEnt sign j hj z hcol hdom hwr.2
    have hZpos : 0 < (((T.test i).geometry.determination sign j).scale j z).re :=
      lt_of_lt_of_le one_pos hZ
    exact (hraw.entering sign j hj α (hdem.requestedMainLabel) hEnter w hw z hcol hdom
      (covered _ _ z hwr hdem) hwr.2 hwin).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hZpos.le)
  · intro sign j α l hlab w hw z hz hzu hwr _hdem
    have hZ := hscale sign j z hz hwr.2
    refine (hbg sign j α l hlab w hw z hz hzu hwr.2).trans ?_
    calc
      L ≤ L * (((T.test i).geometry.determination sign j).scale j z).re := le_mul_of_one_le_right hL hZ
      _ ≤ (B.constant + L) * (((T.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
          (le_of_lt (lt_of_lt_of_le one_pos hZ))
  · intro sign j hj α l hlab hEnter w hw z hcol hdom hwr _hdem hwin
    have hZ := hscaleEnt sign j hj z hcol hdom hwr.2
    refine (hbgEnt sign j hj α l hlab hEnter w hw z hcol hdom hwr.2 hwin).trans ?_
    calc
      L ≤ L * (((T.test i).geometry.determination sign j).scale j z).re :=
        le_mul_of_one_le_right hL hZ
      _ ≤ (B.constant + L) * (((T.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
          (le_of_lt (lt_of_lt_of_le one_pos hZ))

open scoped Topology

private noncomputable def chartOrdinaryPartCLM :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd k j)

private lemma chartOrdinaryPartCLM_apply (x : ComplexSpace (n + k)) :
    chartOrdinaryPartCLM (n := n) (k := k) x = complexOrdinaryPart x := by
  funext j
  simp only [chartOrdinaryPartCLM, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, complexOrdinaryPart]

private lemma chartOrdinaryPartCLM_single_castAdd (j : Fin n) (c : ℂ) :
    chartOrdinaryPartCLM (n := n) (k := k) (Pi.single (Fin.castAdd k j) c) = Pi.single j c := by
  funext i
  rw [congrFun (chartOrdinaryPartCLM_apply (n := n) (k := k)
    (Pi.single (Fin.castAdd k j) c)) i]
  simp only [complexOrdinaryPart]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Fin.castAdd_inj]

private lemma chartOrdinaryPartCLM_single_natAdd (i : Fin k) (c : ℂ) :
    chartOrdinaryPartCLM (n := n) (k := k) (Pi.single (Fin.natAdd n i) c) = 0 := by
  funext j
  rw [congrFun (chartOrdinaryPartCLM_apply (n := n) (k := k)
    (Pi.single (Fin.natAdd n i) c)) j]
  simp only [complexOrdinaryPart, Pi.zero_apply]
  have hne : (Fin.castAdd k j).val ≠ (Fin.natAdd n i).val := by
    have := j.isLt
    simp [Fin.natAdd]
    omega
  have hne' : Fin.castAdd k j ≠ Fin.natAdd n i := fun h => hne (congrArg Fin.val h)
  simp [Pi.single_eq_of_ne, hne']

private noncomputable def chartJetFactor (H : ComplexSpace n → ℂ) :
    List (ComplexDerivativeSlot (n + k)) → ComplexSpace n → ℂ
  | [] => H
  | (i, b) :: rest =>
      if h : i.val < n then
        fun y => fderiv ℂ (chartJetFactor H rest) y
          (Pi.single ⟨i.val, h⟩ (if b then Complex.I else 1))
      else fun _ => 0

private lemma chartJetFactor_eq_pos {H : ComplexSpace n → ℂ} {i : Fin (n + k)} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} (hlt : i.val < n) :
    chartJetFactor H ((i, b) :: rest) x =
      fderiv ℂ (chartJetFactor H rest) x (Pi.single ⟨i.val, hlt⟩ (if b then Complex.I else 1)) := by
  simp only [chartJetFactor, dif_pos hlt]

private lemma chartJetFactor_eq_castAdd {H : ComplexSpace n → ℂ} {j : Fin n} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} :
    chartJetFactor H ((Fin.castAdd k j, b) :: rest) x =
      fderiv ℂ (chartJetFactor H rest) x (Pi.single j (if b then Complex.I else 1)) := by
  have h := chartJetFactor_eq_pos (H := H) (b := b) (i := Fin.castAdd k j)
    (rest := rest) (x := x) (by simpa using j.isLt)
  simpa using h

private lemma chartJetFactor_eq_neg {H : ComplexSpace n → ℂ} {i : Fin (n + k)} {b : Bool}
    {rest : List (ComplexDerivativeSlot (n + k))} {x : ComplexSpace n} (hlt : ¬ i.val < n) :
    chartJetFactor H ((i, b) :: rest) x = 0 := by
  simp only [chartJetFactor, dif_neg hlt]

private lemma chartAnalyticOnNhd_jetFactor {H : ComplexSpace n → ℂ}
    {U : Set (ComplexSpace n)} (hH : AnalyticOnNhd ℂ H U)
    (w : List (ComplexDerivativeSlot (n + k))) : AnalyticOnNhd ℂ (chartJetFactor H w) U := by
  induction w with
  | nil => simpa [chartJetFactor] using hH
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    by_cases h : i.val < n
    · rw [chartJetFactor, dif_pos h]
      set v : ComplexSpace n := Pi.single ⟨i.val, h⟩ (if b then Complex.I else 1) with hv
      have hfd : AnalyticOnNhd ℂ (fun y => fderiv ℂ (chartJetFactor H rest) y) U := ih.fderiv
      have hev : AnalyticOnNhd ℂ
          (fun L : ComplexSpace n →L[ℂ] ℂ => L v) univ :=
        ContinuousLinearMap.analyticOnNhd ((ContinuousLinearMap.apply ℂ ℂ) v) univ
      exact hev.comp hfd (fun _ _ => Set.mem_univ _)
    · rw [chartJetFactor, dif_neg h]
      exact analyticOnNhd_const

private lemma chartContinuousOrdinaryPart :
    Continuous (fun x : ComplexSpace (n + k) => complexOrdinaryPart x) :=
  continuous_pi fun j => continuous_apply _

private lemma chartAnalyticAtOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x := by
  have h : (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) =
      fun y => chartOrdinaryPartCLM (n := n) (k := k) y := by
    funext y
    rw [chartOrdinaryPartCLM_apply]
  rw [h]
  exact (chartOrdinaryPartCLM (n := n) (k := k)).analyticAt x

private lemma chartFderivOrdinaryPart (x : ComplexSpace (n + k)) :
    fderiv ℝ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x =
      (chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ := by
  have h : (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) =
      fun y => (chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ y := by
    funext y
    exact chartOrdinaryPartCLM_apply (n := n) (k := k) y
  rw [h]
  exact ContinuousLinearMap.fderiv _

private lemma chartJetFactor_spec {H : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hU : IsOpen U) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ U) (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun y => H (complexOrdinaryPart y)) x =
      chartJetFactor H w (complexOrdinaryPart x) := by
  induction w generalizing x with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨i, b⟩ := s
    have hopen : IsOpen {y : ComplexSpace (n + k) | complexOrdinaryPart y ∈ U} :=
      hU.preimage chartContinuousOrdinaryPart
    have hfun : complexIndependentJet rest (fun y => H (complexOrdinaryPart y)) =ᶠ[𝓝 x]
        (fun y => chartJetFactor H rest (complexOrdinaryPart y)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih hy
    rw [complexIndependentJet]
    change (fderiv ℝ (complexIndependentJet rest (fun y => H (complexOrdinaryPart y))) x)
        (Pi.single i (if b then Complex.I else 1)) =
      chartJetFactor H ((i, b) :: rest) (complexOrdinaryPart x)
    rw [hfun.fderiv_eq]
    have hcomp : AnalyticAt ℂ
        (fun y => chartJetFactor H rest (complexOrdinaryPart y)) x :=
      (chartAnalyticOnNhd_jetFactor hH rest (complexOrdinaryPart x) hx).comp
        (chartAnalyticAtOrdinaryPart x)
    have hd : DifferentiableAt ℝ
        (fun y => chartJetFactor H rest (complexOrdinaryPart y)) x :=
      hcomp.differentiableAt.restrictScalars ℝ
    have hp : DifferentiableAt ℝ
        (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x :=
      (chartAnalyticAtOrdinaryPart x).differentiableAt.restrictScalars ℝ
    have hJc : DifferentiableAt ℂ (chartJetFactor H rest) (complexOrdinaryPart x) :=
      (chartAnalyticOnNhd_jetFactor hH rest (complexOrdinaryPart x) hx).differentiableAt
    have hchain : fderiv ℝ (fun y => chartJetFactor H rest (complexOrdinaryPart y)) x =
        ((fderiv ℂ (chartJetFactor H rest) (complexOrdinaryPart x)).restrictScalars ℝ).comp
          ((chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ) := by
      have hP : HasFDerivAt (𝕜 := ℝ)
          (fun y : ComplexSpace (n + k) => complexOrdinaryPart y)
          ((chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ) x := by
        simpa only [chartFderivOrdinaryPart] using hp.hasFDerivAt
      have hJ : HasFDerivAt (𝕜 := ℝ) (chartJetFactor H rest)
          ((fderiv ℂ (chartJetFactor H rest) (complexOrdinaryPart x)).restrictScalars ℝ)
          (complexOrdinaryPart x) := hJc.hasFDerivAt.restrictScalars ℝ
      exact (HasFDerivAt.comp x hJ hP).fderiv
    rw [hchain, ContinuousLinearMap.comp_apply]
    by_cases hlt : i.val < n
    · have hcast : i = Fin.castAdd k ⟨i.val, hlt⟩ := by ext; simp
      have hPv : (chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ
          (Pi.single i (if b then Complex.I else 1)) =
          Pi.single ⟨i.val, hlt⟩ (if b then Complex.I else 1) := by
        have h := chartOrdinaryPartCLM_single_castAdd (n := n) (k := k)
          ⟨i.val, hlt⟩ (if b then Complex.I else 1)
        rw [← hcast] at h
        exact h
      rw [hPv, chartJetFactor_eq_pos (H := H) (b := b) hlt]
      rfl
    · have hfree : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by
        have hge : n ≤ i.val := by omega
        ext
        simp [Fin.natAdd]
        omega
      have hPv : (chartOrdinaryPartCLM (n := n) (k := k)).restrictScalars ℝ
          (Pi.single i (if b then Complex.I else 1)) = 0 := by
        have h := chartOrdinaryPartCLM_single_natAdd (n := n) (k := k)
          ⟨i.val - n, by omega⟩ (if b then Complex.I else 1)
        rw [← hfree] at h
        exact h
      rw [hPv, chartJetFactor_eq_neg (H := H) (b := b) hlt]
      simp

private lemma chartJetFactor_independent {H : ComplexSpace n → ℂ}
    {w : List (ComplexDerivativeSlot (n + k))} {j : Fin n} (y : ComplexSpace n) :
    chartJetFactor H ((Fin.castAdd k j, true) :: w) y =
      Complex.I * chartJetFactor H ((Fin.castAdd k j, false) :: w) y := by
  rw [chartJetFactor_eq_castAdd (H := H) (j := j) (b := true) (rest := w) (x := y),
    chartJetFactor_eq_castAdd (H := H) (j := j) (b := false) (rest := w) (x := y)]
  simp only [if_true, if_false]
  have hI : (Pi.single j (Complex.I) : ComplexSpace n) =
      Complex.I • Pi.single j (1 : ℂ) := by
    rw [← Pi.single_smul]
    simp
  rw [hI]
  have key : ∀ v : ComplexSpace n,
      fderiv ℂ (chartJetFactor H w) y (Complex.I • v) =
        Complex.I * fderiv ℂ (chartJetFactor H w) y v := by
    intro v
    rw [ContinuousLinearMap.map_smul]
    simp [smul_eq_mul]
  exact key (Pi.single j (1 : ℂ))

private lemma chartJetFactor_free {H : ComplexSpace n → ℂ}
    {w : List (ComplexDerivativeSlot (n + k))} {i : Fin k} (b : Bool) (y : ComplexSpace n) :
    chartJetFactor H ((Fin.natAdd n i, b) :: w) y = 0 := by
  rw [chartJetFactor_eq_neg (H := H) (b := b) (by simp [Fin.natAdd])]

private lemma chartIsOpen_preimage {R : PacketRequest m n k b} {T : PacketTest F n b R} :
    IsOpen (chartPreimage T E.domain) :=
  ContinuousOn.isOpen_inter_preimage T.ordinary.holomorphic.continuousOn
    T.ordinary.domain_open E.domain_open

private lemma chartPathDefect_zero_of_analytic {f : ℂ → ℂ} {z : ℂ}
    (h : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  have hd := h.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [hd.fderiv]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  apply sub_eq_zero.mpr
  simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)

private lemma chartLiftedDefect_zero_of_jet_formula_early {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ}
    (Ev : LiftedEvaluation g D T.input) (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hUopen : IsOpen U)
    (hU : ∀ z ∈ chartPreimage T E.domain, T.ordinary.value z ∈ U)
    (hjet : ∀ (wd : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      z ∈ chartPreimage T E.domain →
        Ev.jet wd z = complexIndependentJet wd (fun x => H (complexOrdinaryPart x)) (T.input z))
    {z : ℂ} (hz : z ∈ chartPreimage T E.domain)
    (w : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect Ev w direction z = 0 := by
  have hsub : ∀ x ∈ chartPreimage T E.domain,
      complexOrdinaryPart (T.input x) ∈ U := by
    intro x hx
    rw [chart_complexOrdinaryPart_input]
    exact hU x hx
  have hlin : (fun x => complexIndependentJet w
      (fun y => H (complexOrdinaryPart y)) (T.input x)) =ᶠ[𝓝 z]
      (fun x => chartJetFactor H w (T.ordinary.value x)) := by
    filter_upwards [chartIsOpen_preimage (E := E) (T := T) |>.mem_nhds hz] with x hx
    rw [chartJetFactor_spec hH hUopen (hsub x hx), chart_complexOrdinaryPart_input]
  cases direction with
  | independent s =>
    change Ev.jet ((s, true) :: w) z - Complex.I * Ev.jet ((s, false) :: w) z = 0
    rw [hjet _ z hz, hjet _ z hz,
      chartJetFactor_spec hH hUopen (hsub z hz),
      chartJetFactor_spec hH hUopen (hsub z hz)]
    by_cases hs : s.val < n
    · rw [show s = Fin.castAdd k ⟨s.val, hs⟩ from by ext; simp,
        chartJetFactor_independent (H := H) (w := w) (j := ⟨s.val, hs⟩)]
      ring
    · have hc : s = Fin.natAdd n ⟨s.val - n, by omega⟩ := by
        ext
        simp [Fin.natAdd]
        omega
      rw [hc, chartJetFactor_free, chartJetFactor_free]
      simp
  | path =>
    change fderiv ℝ (Ev.jet w) z Complex.I - Complex.I * fderiv ℝ (Ev.jet w) z 1 = 0
    have hnear : Ev.jet w =ᶠ[𝓝 z]
        (fun x => complexIndependentJet w
          (fun y => H (complexOrdinaryPart y)) (T.input x)) := by
      filter_upwards [chartIsOpen_preimage (E := E) (T := T) |>.mem_nhds hz] with x hx
      exact hjet w x hx
    rw [hnear.fderiv_eq, hlin.fderiv_eq]
    have hord : AnalyticAt ℂ (fun x => T.ordinary.value x) z :=
      T.ordinary.holomorphic z hz.1
    have hJ : AnalyticAt ℂ (chartJetFactor H w) (T.ordinary.value z) := by
      have h := chartAnalyticOnNhd_jetFactor hH w (complexOrdinaryPart (T.input z)) (hsub z hz)
      rwa [chart_complexOrdinaryPart_input] at h
    exact chartPathDefect_zero_of_analytic (hJ.comp hord)

private lemma chartBackgroundDefect_zero (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed E') (sign : Bool) (j l : Fin m)
    {z : ℂ} (hz : z ∈ chartPreimage T E.domain)
    (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k)) :
    liftedDefect (E'.background sign j l) w d z = 0 :=
  chartLiftedDefect_zero_of_jet_formula_early (E'.background sign j l)
    (fun x => E.background x l)
    (E.background_analytic l) E.domain_open (fun _ hz => hz.2)
    (fun wd x hx => hE.background_jet sign j l wd x hx) hz w d

private lemma chartBackgroundRawDefect_zero (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {seed E' : PacketEvaluation (J.toCore hm) T}
    (hE : ChartReevaluation J hm T seed E') (l : Fin m) (sign : Bool)
    (j : Fin m) (α : Space j.val) {z : ℂ}
    (hz : z ∈ chartPreimage T E.domain)
    (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k)) :
    liftedDefect (E'.backgroundRaw l sign ⟨j.castSucc, α⟩) w d z = 0 := by
  by_cases hα : α = 0
  · subst α
    have hval : (flagBackgroundRaw E l ⟨j.castSucc, (0 : Space j.val)⟩).value none =
        (fun x => E.background (complexOrdinaryPart x) l) := by
      funext x
      exact FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc none x
    exact chartLiftedDefect_zero_of_jet_formula_early
      (Ev := E'.backgroundRaw l sign ⟨j.castSucc, 0⟩)
      (H := fun x => E.background x l)
      (hH := E.background_analytic l) (hUopen := E.domain_open)
      (hU := fun _ hx => hx.2)
      (hjet := by
        intro wd x hx
        rw [hE.backgroundRaw_jet l sign ⟨j.castSucc, (0 : Space j.val)⟩ wd x hx, hval])
      hz w d
  · have hval : (flagBackgroundRaw E l ⟨j.castSucc, α⟩).value none =
        (fun _ => (0 : ℂ)) := by
      funext x
      change (if α = 0 then E.background (complexOrdinaryPart x) l else 0) = 0
      simp [hα]
    exact chartLiftedDefect_zero_of_jet_formula_early
      (Ev := E'.backgroundRaw l sign ⟨j.castSucc, α⟩)
      (H := fun _ => (0 : ℂ)) (hH := analyticOnNhd_const) (hUopen := isOpen_univ)
      (hU := fun _ _ => Set.mem_univ _)
      (hjet := by
        intro wd x hx
        rw [hE.backgroundRaw_jet l sign ⟨j.castSucc, α⟩ wd x hx, hval,
          chart_complexIndependentJet_zero])
      hz w d

private lemma chartThreeAtomFormulaEvaluation {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation C T) (f : PacketFormula C) (D : Set ℂ)
    (p l c : PacketAtom C)
    (hpd : D ⊆ p.domain Ev) (hld : D ⊆ l.domain Ev) (hcd : D ⊆ c.domain Ev)
    (hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = l ∨ a = c)
    (v : ∀ (rp : p.function.Representative) (rl : l.function.Representative)
      (rc : c.function.Representative), PacketAtom C → ComplexSpace (n + k) → ℂ)
    (vp : ∀ rp rl rc x, v rp rl rc p x = p.function.value rp x)
    (vl : ∀ rp rl rc x, v rp rl rc l x = l.function.value rl x)
    (vc : ∀ rp rl rc x, v rp rl rc c x = c.function.value rc x)
    (hregular : ∀ rp rl rc x, f.RegularAt (v rp rl rc) x)
    (hzero : ∀ rp rl rc, f.eval (v rp rl rc) = 0) :
    ∃ V : FormulaEvaluation Ev f D, ∀ w z, V.jet w z = 0 := by
  classical
  refine ⟨{
    atom_domains := ?_
    jet := fun _ _ => 0
    local_formula := ?_ }, ?_⟩
  · intro a ha z hz
    rcases hAtoms a ha with hp | hl | hc
    · subst a
      exact hpd hz
    · subst a
      exact hld hz
    · subst a
      exact hcd hz
  · intro z hz
    obtain ⟨Wp, rp, hWp, hzp, htagp, hprepp⟩ :=
      (p.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hpd hz)
    obtain ⟨Wl, rl, hWl, hzl, htagl, hprepl⟩ :=
      (l.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hld hz)
    obtain ⟨Wc, rc, hWc, hzc, htagc, hprepc⟩ :=
      (c.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hcd hz)
    let W := p.function.domain rp ∩ (l.function.domain rl ∩ c.function.domain rc)
    let values := v rp rl rc
    refine ⟨W, values, (p.function.domain_open rp).inter
      ((l.function.domain_open rl).inter (c.function.domain_open rc)), ?_, ?_, ?_, ?_⟩
    · exact ⟨(hprepp z ⟨hzp, hpd hz⟩).1,
        ⟨(hprepl z ⟨hzl, hld hz⟩).1, (hprepc z ⟨hzc, hcd hz⟩).1⟩⟩
    · intro a ha
      rcases hAtoms a ha with hp | hl | hc
      · subst a
        refine ⟨rp, htagp, ?_, ?_⟩
        · intro x hx
          exact hx.1
        · intro x hx
          exact vp rp rl rc x
      · subst a
        refine ⟨rl, htagl, ?_, ?_⟩
        · intro x hx
          exact hx.2.1
        · intro x hx
          exact vl rp rl rc x
      · subst a
        refine ⟨rc, htagc, ?_, ?_⟩
        · intro x hx
          exact hx.2.2
        · intro x hx
          exact vc rp rl rc x
    · intro x hx
      exact hregular rp rl rc x
    · intro w
      have hf : f.eval values = 0 := hzero rp rl rc
      rw [hf]
      exact (congrFun (chart_complexIndependentJet_zero w) (T.input z)).symm
  · intro w z
    rfl

private lemma chartSnocZero {q : ℕ} :
    (Fin.snoc (α := fun _ : Fin (q + 1) => ℝ)
      (0 : Space q) (0 : ℝ) : Space (q + 1)) = (0 : Space (q + 1)) := by
  funext i
  simp [Fin.snoc]

private theorem chartBackgroundTransitionFormulaEvaluation
    {J : FlagRawJet A word array E} {hm : 0 < m} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι}
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) (i : ι) (l : Fin m) (sign : Bool)
    (j : Fin m) (M : ℝ)
    (Q : PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 M)
    (hterms : Q.terms = {0}) :
    ∃ V : FormulaEvaluation (E' i)
      (PacketFormula.backgroundTransition l sign j Q.terms.toList)
      ((T.test i).geometry.room sign j).fringe,
      ∀ w z, V.jet w z = 0 := by
  classical
  letI : DecidableEq (PacketAtom (J.toCore hm)) := Classical.decEq _
  let p : PacketAtom (J.toCore hm) := .background sign j l
  let q : PacketAtom (J.toCore hm) := .logarithm sign j j
  let c : PacketAtom (J.toCore hm) := .backgroundRaw l sign (PacketLabel.child j 0 0)
  let f : PacketFormula (J.toCore hm) :=
    PacketFormula.backgroundTransition l sign j Q.terms.toList
  let vals := fun (rp : p.function.Representative) (rq : q.function.Representative)
      (rc : c.function.Representative) (a : PacketAtom (J.toCore hm))
      (x : ComplexSpace (n + k)) =>
        if a = p then p.function.value rp x else
        if a = q then q.function.value rq x else
        if a = c then c.function.value rc x else 0
  have hpDom : ((T.test i).geometry.room sign j).fringe ⊆ p.domain (E' i) := by
    intro z hz
    exact hz.1
  have hqDom : ((T.test i).geometry.room sign j).fringe ⊆ q.domain (E' i) := by
    intro z hz
    exact hz.1
  have hcDom : ((T.test i).geometry.room sign j).fringe ⊆ c.domain (E' i) := by
    intro z hz
    exact (hE i).backgroundRaw_domain l sign (PacketLabel.child j 0 0)
      (chartRoom_subset_preimage hroom sign j hz.1)
  have hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = q ∨ a = c := by
    intro a ha
    simpa [f, p, q, c, PacketFormula.backgroundTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, hterms] using ha
  have hparent : ∀ rp x, p.function.value rp x = E.background (complexOrdinaryPart x) l := by
    intro rp x
    change (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value rp x = _
    exact FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc rp x
  have hchild : ∀ rc x, c.function.value rc x = E.background (complexOrdinaryPart x) l := by
    intro rc x
    change (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value rc x = _
    change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
      (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
      E.background (complexOrdinaryPart x) l else 0) = _
    rw [chartSnocZero]
    simp
  refine chartThreeAtomFormulaEvaluation (E' i) f _ p q c hpDom hqDom hcDom hAtoms vals
    ?_ ?_ ?_ ?_ ?_
  · intro rp rq rc x
    simp [vals, p, q, c, hparent]
  · intro rp rq rc x
    simp [vals, p, q, c]
  · intro rp rq rc x
    simp [vals, p, q, c, hchild]
  · intro rp rq rc x
    simp [f, PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, hterms]
  · intro rp rq rc
    funext x
    simp [f, vals, p, q, c, PacketFormula.eval, PacketFormula.backgroundTransition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.sum, hterms, hparent, hchild]

private lemma chartFinSnoc_ne_zero {q : ℕ} (α : Space q) (a : ℝ) (hα : α ≠ 0) :
    (Fin.snoc (α := fun _ : Fin (q + 1) => ℝ) α a : Space (q + 1)) ≠ 0 := by
  intro hz
  apply hα
  funext i
  have hi := congrFun hz (Fin.castSucc i)
  simpa [Fin.snoc] using hi

private theorem chartBackgroundLabelTransitionFormulaEvaluation
    {J : FlagRawJet A word array E} {hm : 0 < m} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι}
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) (i : ι) (l : Fin m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (hα : α ≠ 0) (M : ℝ)
    (Q : PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j α M)
    (hterms : Q.terms = {0}) :
    ∃ V : FormulaEvaluation (E' i)
      (PacketFormula.backgroundLabelTransition l sign j α Q.terms.toList)
      ((T.test i).geometry.room sign j).fringe,
      ∀ w z, V.jet w z = 0 := by
  classical
  letI : DecidableEq (PacketAtom (J.toCore hm)) := Classical.decEq _
  let p : PacketAtom (J.toCore hm) := .backgroundRaw l sign ⟨j.castSucc, α⟩
  let q : PacketAtom (J.toCore hm) := .logarithm sign j j
  let c : PacketAtom (J.toCore hm) := .backgroundRaw l sign (PacketLabel.child j α 0)
  let f : PacketFormula (J.toCore hm) :=
    PacketFormula.backgroundLabelTransition l sign j α Q.terms.toList
  let vals := fun (rp : p.function.Representative) (rq : q.function.Representative)
      (rc : c.function.Representative) (a : PacketAtom (J.toCore hm))
      (x : ComplexSpace (n + k)) => if a = q then q.function.value rq x else 0
  have hpDom : ((T.test i).geometry.room sign j).fringe ⊆ p.domain (E' i) := by
    intro z hz
    exact (hE i).backgroundRaw_domain l sign ⟨j.castSucc, α⟩
      (chartRoom_subset_preimage hroom sign j hz.1)
  have hqDom : ((T.test i).geometry.room sign j).fringe ⊆ q.domain (E' i) := by
    intro z hz
    exact hz.1
  have hcDom : ((T.test i).geometry.room sign j).fringe ⊆ c.domain (E' i) := by
    intro z hz
    exact (hE i).backgroundRaw_domain l sign (PacketLabel.child j α 0)
      (chartRoom_subset_preimage hroom sign j hz.1)
  have hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = q ∨ a = c := by
    intro a ha
    simpa [f, p, q, c, PacketFormula.backgroundLabelTransition, PacketFormula.sub,
      PacketFormula.neg, PacketFormula.sum, PacketFormula.atoms, hterms] using ha
  have hparent : ∀ rp x, p.function.value rp x = 0 := by
    intro rp x
    change (if α = 0 then E.background (complexOrdinaryPart x) l else 0) = 0
    simp [hα]
  have hchild : ∀ rc x, c.function.value rc x = 0 := by
    intro rc x
    change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
      α (0 : ℝ) : Space (j.val + 1)) = 0 then
      E.background (complexOrdinaryPart x) l else 0) = 0
    simp [chartFinSnoc_ne_zero α 0 hα]
  refine chartThreeAtomFormulaEvaluation (E' i) f _ p q c hpDom hqDom hcDom hAtoms vals
    ?_ ?_ ?_ ?_ ?_
  · intro rp rq rc x
    simp [vals, p, q, c, hparent]
  · intro rp rq rc x
    simp [vals, p, q, c]
  · intro rp rq rc x
    simp [vals, p, q, c, hchild]
  · intro rp rq rc x
    simp [f, PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.sum, PacketFormula.RegularAt, hterms]
  · intro rp rq rc
    funext x
    simp [f, vals, p, q, c, PacketFormula.eval, PacketFormula.backgroundLabelTransition,
      PacketFormula.sub, PacketFormula.neg, PacketFormula.sum, hterms, hparent, hchild]

private lemma chartBackgroundTruncation_terms_zero
    {J : FlagRawJet A word array E} {hm : 0 < m} (l : Fin m) (sign : Bool)
    (j : Fin m) (M : ℝ)
    (Q : PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 M)
    (hpos : 0 < Q.cutoff) : Q.terms = {0} := by
  ext a
  constructor
  · intro ha
    have h := (Q.exact_terms a).mp ha
    have hchild : a ∈ ({0} : Set ℝ) := by
      simpa [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree] using h.1
    simpa using hchild
  · intro ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst a
    apply (Q.exact_terms 0).mpr
    constructor
    · simp [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree]
    · exact hpos

private noncomputable def chartBackgroundLabelTruncation
    {J : FlagRawJet A word array E} {hm : 0 < m} (l : Fin m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j α M := by
  refine {
    cutoff := max 0 M + 1
    deeper := ?_
    terms := {0}
    exact_terms := ?_ }
  · have h := le_max_right 0 M
    linarith
  · intro a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      subst a
      constructor
      · simp [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree]
      · have h := le_max_left (0 : ℝ) M
        linarith
    · intro ha
      have ha0 : a = 0 := by
        simpa [FlagRawJet.toCore, flagBackgroundAtlas, flagConstantTree] using ha.1
      simpa [ha0]

private structure ChartNumericalSourceFacts {J : FlagRawJet A word array E} {hm : 0 < m}
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (B : RawPacketBounds T E') (H₀ : RateThreshold m)
    (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (J.toCore hm))
    (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k))
    (S : SourceDecomposition (E' i) sign j a w d H₀)
    (epsilon c : ℝ) (H : RateThreshold m) : Prop where
  raw_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ sign' α', R.RequestedMainLabel sign' α' → ∀ w' ∈ R.derivatives,
      z ∈ (E' i).lossDomain sign' α' →
        logPlusNorm (((E' i).raw sign' α').jet w' z) ≤ epsilon * (S.source q).cost z + c
  rule_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ cutoff r hr hd hl cos hc,
      (S.source q).mechanism = SourceMechanism.cutoff cutoff r hr hd hl cos hc →
      ∀ w' ∈ R.derivatives,
        logPlusNorm (((E' i).cutoff cutoff).jet w' z) ≤ epsilon * (S.source q).cost z + c
  normalization_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ w' ∈ R.derivatives,
      logPlusNorm ((B.normalization i sign r hr).jet w' z) ≤
        epsilon * (S.source q).cost z + c
  cost_large : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
      1 ≤ epsilon * (S.source q).cost z
  scale_loss : ∀ q z, z ∈ ((T.test i).geometry.room sign j).domain →
    H.Ready (T.test i).path z.re → (S.source q).value z ≠ 0 →
    ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
      |(((T.test i).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
          epsilon * (S.source q).cost z + c

private structure ChartGoodSource {J : FlagRawJet A word array E} {hm : 0 < m}
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i)}
    (B : RawPacketBounds T E') (M : ℝ) (H : RateThreshold m)
    (i : ι) (sign : Bool) (j : Fin m)
    (a : PacketAtom (J.toCore hm))
    (w : List (ComplexDerivativeSlot (n + k))) (d : DefectDirection (n + k))
    (S : SourceDecomposition (E' i) sign j a w d H) : Prop where
  count_le : S.count ≤ B.sourceCount
  precision : ∀ q, B.sourcePrecision ≤ (S.source q).precision
  prefactor : ∀ q, (S.source q).prefactor ≤ B.constant + max 1 (Real.log (max 1 M))
  cost_lower : ∀ q, B.sourcePrecision ≤ (S.source q).costLower
  no_join : ∀ q, (S.source q).mechanism.joinIndex = none
  numerical : ∀ epsilon c H',
    NumericalRawSourceLossBounds T E' B.threshold B.sources B.normalization epsilon c H' →
    ChartNumericalSourceFacts B H i sign j a w d S epsilon c H'

private theorem chartGoodSource_exists {J : FlagRawJet A word array E} {hm : 0 < m}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) (B : RawPacketBounds T E') (M : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (J.toCore hm))
    (ha : RequestedSourceObject R sign j a)
    (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R.derivatives)
    (d : DefectDirection (n + k)) :
    ∃ S : SourceDecomposition (E' i) sign j a w d B.threshold,
      ChartGoodSource B M B.threshold i sign j a w d S := by
  classical
  rcases ha with ⟨α, rfl, hreq⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, hlab⟩
  · have hlab := hreq
    refine ⟨B.sources i sign j α hlab w hw d, ?_⟩
    refine ⟨B.source_count i sign j α hlab w hw d,
      B.source_precision i sign j α hlab w hw d,
      ?_, B.source_cost_lower i sign j α hlab w hw d,
      B.source_cutoff i sign j α hlab w hw d, ?_⟩
    · intro q
      exact (B.source_prefactor i sign j α hlab w hw d q).trans
        (le_add_of_nonneg_right (chartBackgroundLog_nonneg M))
    · intro epsilon c H hn
      exact {
        raw_loss := hn.raw_loss i sign j α hlab w hw d
        rule_loss := hn.rule_loss i sign j α hlab w hw d
        normalization_loss := hn.normalization_loss i sign j α hlab w hw d
        cost_large := hn.cost_large i sign j α hlab w hw d
        scale_loss := hn.scale_loss i sign j α hlab w hw d }
  · refine ⟨{
      count := 0
      source := Fin.elim0
      atom_domain := fun _ hz => (T.test i).admittedRegion_subset_domain _ _ _ _ hz.1
      exact_sum := by
        intro z hz'
        have hz := (T.test i).admittedRegion_subset_domain _ _ _ _ hz'.1
        change liftedDefect ((E' i).background sign j l) w d z = _
        rw [chartBackgroundDefect_zero J hm (hE i) sign j l
          (chartRoom_subset_preimage hroom sign j hz) w d]
        simp
      root_count := fun _ => rfl }, ?_⟩
    refine {
      count_le := Nat.zero_le _
      precision := fun q => Fin.elim0 q
      prefactor := fun q => Fin.elim0 q
      cost_lower := fun q => Fin.elim0 q
      no_join := fun q => Fin.elim0 q
      numerical := ?_ }
    intro epsilon c H hn
    constructor <;> intro q <;> exact Fin.elim0 q
  · refine ⟨{
      count := 0
      source := Fin.elim0
      atom_domain := fun z hz => (hE i).backgroundRaw_domain l sign ⟨j.castSucc, α⟩
        (chartRoom_subset_preimage hroom sign j
          ((T.test i).admittedRegion_subset_domain _ _ _ _ hz.1))
      exact_sum := by
        intro z hz'
        have hz := (T.test i).admittedRegion_subset_domain _ _ _ _ hz'.1
        change liftedDefect ((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩) w d z = _
        rw [chartBackgroundRawDefect_zero J hm (hE i) l sign j α
          (chartRoom_subset_preimage hroom sign j hz) w d]
        simp
      root_count := fun _ => rfl }, ?_⟩
    refine {
      count_le := Nat.zero_le _
      precision := fun q => Fin.elim0 q
      prefactor := fun q => Fin.elim0 q
      cost_lower := fun q => Fin.elim0 q
      no_join := fun q => Fin.elim0 q
      numerical := ?_ }
    intro epsilon c H hn
    constructor <;> intro q <;> exact Fin.elim0 q

private lemma chartLiftedDefect_zero_of_jet_formula {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ}
    (Ev : LiftedEvaluation g D T.input) (H : ComplexSpace n → ℂ) {U : Set (ComplexSpace n)}
    (hH : AnalyticOnNhd ℂ H U) (hUopen : IsOpen U)
    (hU : ∀ z ∈ chartPreimage T E.domain, T.ordinary.value z ∈ U)
    (hjet : ∀ (wd : List (ComplexDerivativeSlot (n + k))) (z : ℂ),
      z ∈ chartPreimage T E.domain →
        Ev.jet wd z = complexIndependentJet wd (fun x => H (complexOrdinaryPart x)) (T.input z))
    {z : ℂ} (hz : z ∈ chartPreimage T E.domain)
    (w : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect Ev w direction z = 0 := by
  have hsub : ∀ x ∈ chartPreimage T E.domain,
      complexOrdinaryPart (T.input x) ∈ U := by
    intro x hx
    rw [chart_complexOrdinaryPart_input]
    exact hU x hx
  have hlin : (fun x => complexIndependentJet w
      (fun y => H (complexOrdinaryPart y)) (T.input x)) =ᶠ[𝓝 z]
      (fun x => chartJetFactor H w (T.ordinary.value x)) := by
    filter_upwards [chartIsOpen_preimage (E := E) (T := T) |>.mem_nhds hz] with x hx
    rw [chartJetFactor_spec hH hUopen (hsub x hx), chart_complexOrdinaryPart_input]
  cases direction with
  | independent s =>
    change Ev.jet ((s, true) :: w) z - Complex.I * Ev.jet ((s, false) :: w) z = 0
    rw [hjet _ z hz, hjet _ z hz,
      chartJetFactor_spec hH hUopen (hsub z hz),
      chartJetFactor_spec hH hUopen (hsub z hz)]
    by_cases hs : s.val < n
    · rw [show s = Fin.castAdd k ⟨s.val, hs⟩ from by ext; simp,
        chartJetFactor_independent (H := H) (w := w) (j := ⟨s.val, hs⟩)]
      ring
    · have hc : s = Fin.natAdd n ⟨s.val - n, by omega⟩ := by
        ext
        simp [Fin.natAdd]
        omega
      rw [hc, chartJetFactor_free, chartJetFactor_free]
      simp
  | path =>
    change fderiv ℝ (Ev.jet w) z Complex.I - Complex.I * fderiv ℝ (Ev.jet w) z 1 = 0
    have hnear : Ev.jet w =ᶠ[𝓝 z]
        (fun x => complexIndependentJet w
          (fun y => H (complexOrdinaryPart y)) (T.input x)) := by
      filter_upwards [chartIsOpen_preimage (E := E) (T := T) |>.mem_nhds hz] with x hx
      exact hjet w x hx
    rw [hnear.fderiv_eq, hlin.fderiv_eq]
    have hord : AnalyticAt ℂ (fun x => T.ordinary.value x) z :=
      T.ordinary.holomorphic z hz.1
    have hJ : AnalyticAt ℂ (chartJetFactor H w) (T.ordinary.value z) := by
      have h := chartAnalyticOnNhd_jetFactor hH w (complexOrdinaryPart (T.input z)) (hsub z hz)
      rwa [chart_complexOrdinaryPart_input] at h
    exact chartPathDefect_zero_of_analytic (hJ.comp hord)

private lemma chartExceptional_nonneg {P : FreePath F} (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp [FreePath.exceptional, h]
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private lemma chartEnteringExceptional_nonneg {P : FreePath F} (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact chartExceptional_nonneg _
  · exact le_rfl

private lemma chartUniformBoundsOfRawBounds (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) :
    ∃ U : UniformPacketBounds T E',
      ∃ hthr : U.threshold = B.threshold,
      U.constant = B.constant + max 1 (Real.log (max 1 M)) ∧
      (∀ i sign j a (ha : RequestedSourceObject R sign j a)
        w (hw : w ∈ R.derivatives) d,
          ChartGoodSource B M U.threshold i sign j a w d
            (U.sources i sign j a ha w hw d)) ∧
      (∀ t ht, (U.transition t ht).truncation = (B.transition t ht).truncation) ∧
      U.sourcePrecision = B.sourcePrecision ∧ U.joinPrecision = 1 ∧
      U.sourceCount = B.sourceCount := by
  classical
  let sourceExists := fun (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (J.toCore hm))
      (ha : RequestedSourceObject R sign j a)
      (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R.derivatives)
      (d : DefectDirection (n + k)) =>
        chartGoodSource_exists seed E' hE hroom B M i sign j a ha w hw d
  let U : UniformPacketBounds T E' := {
  constant := B.constant + max 1 (Real.log (max 1 M))
  constant_positive := add_pos_of_pos_of_nonneg B.constant_positive (chartBackgroundLog_nonneg M)
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  coverage := by
    intro i z hwin
    refine ⟨fun sign α hdem => ?_, fun v _ l _ _ hz => ?_⟩
    · rw [(hE i).domain]
      exact (hseed i z hwin).1 sign α hdem
    · exact (hE i).backgroundRaw_domain l v.sign v.label
        (chartRoom_subset_preimage hroom _ _ ((T.test i).ownerRegion_subset_domain _ _ _ hz))
  comparisons_diverge := B.comparisons_diverge
  raw_growth := by
    intro i sign j α w hw z hzm
    have hα := hzm.2.requestedMainLabel
    have hz : z ∈ ((T.test i).geometry.room sign j).belowSide := hzm.1.1
    have hr : B.threshold.Ready (T.test i).path z.re := hzm.1.2.2
    have hZ := B.scale_large i sign j z hz hr
    have he := chartEnteringExceptional_nonneg (P := (T.test i).path) j
    have hle : B.constant ≤ B.constant + max 1 (Real.log (max 1 M)) :=
      le_add_of_nonneg_right (chartBackgroundLog_nonneg M)
    have h1 := B.raw_growth i sign j α hα w hw z hz (chartRawDomain J hm hE B hseed i _ _ z hzm.1.2 hzm.2) hr
    have h2 : B.constant * (((T.test i).geometry.determination sign j).scale j z).re +
        B.constant * (T.test i).path.enteringExceptional j ≤
        (B.constant + max 1 (Real.log (max 1 M))) *
            (((T.test i).geometry.determination sign j).scale j z).re +
          (B.constant + max 1 (Real.log (max 1 M))) * (T.test i).path.enteringExceptional j := by
      nlinarith [mul_le_mul_of_nonneg_right hle (le_of_lt (lt_of_lt_of_le one_pos hZ)),
        mul_le_mul_of_nonneg_right hle he]
    exact h1.trans h2
  side_growth := by
    intro i sign j α w hw z hzm hdem
    have hα := hdem.requestedMainLabel
    have hz : z ∈ ((T.test i).geometry.room sign j).fringe := hzm.1
    have hr : B.threshold.Ready (T.test i).path z.re := hzm.2.2
    have hZ := B.scale_large i sign j z (BandRoom.fringe_subset_belowSide _ hz) hr
    have hle : B.constant ≤ B.constant + max 1 (Real.log (max 1 M)) :=
      le_add_of_nonneg_right (chartBackgroundLog_nonneg M)
    exact (B.side_growth i sign j α hα w hw z hz (chartRawDomain J hm hE B hseed i _ _ z hzm.2 hdem) hr).trans
      (mul_le_mul_of_nonneg_right hle (le_of_lt (lt_of_lt_of_le one_pos hZ)))
  background_raw_growth := by
    intro i sign j α l hlab w hw z hz hwin _hdem
    have hr : B.threshold.Ready (T.test i).path z.re := hwin.2
    have hZ := B.scale_large i sign j z hz hr
    have he := chartEnteringExceptional_nonneg (P := (T.test i).path) j
    have hlog := chartLogPlusNorm_bound
      (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM0 hM
        (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
        (BandRoom.belowSide_subset_domain _ hz))
    refine hlog.trans ?_
    have hL := chartBackgroundLog_nonneg M
    have h1 : max 1 (Real.log (max 1 M)) ≤
        max 1 (Real.log (max 1 M)) * (((T.test i).geometry.determination sign j).scale j z).re :=
      le_mul_of_one_le_right hL hZ
    have h2 : max 1 (Real.log (max 1 M)) *
          (((T.test i).geometry.determination sign j).scale j z).re ≤
        (B.constant + max 1 (Real.log (max 1 M))) *
          (((T.test i).geometry.determination sign j).scale j z).re +
        (B.constant + max 1 (Real.log (max 1 M))) * (T.test i).path.enteringExceptional j := by
      have hKL : max 1 (Real.log (max 1 M)) ≤
          B.constant + max 1 (Real.log (max 1 M)) := by
        linarith [B.constant_positive.le]
      have hs := mul_le_mul_of_nonneg_right
        hKL
        (le_of_lt (lt_of_lt_of_le one_pos hZ))
      have he' : 0 ≤ (B.constant + max 1 (Real.log (max 1 M))) *
          (T.test i).path.enteringExceptional j :=
        mul_nonneg (add_pos_of_pos_of_nonneg B.constant_positive hL).le he
      linarith
    exact h1.trans h2
  background_raw_side := by
    intro i sign j α l hlab w hw z hz hwin _hdem
    have hr : B.threshold.Ready (T.test i).path z.re := hwin.2
    have hbelow := BandRoom.fringe_subset_belowSide ((T.test i).geometry.room sign j) hz
    have hZ := B.scale_large i sign j z hbelow hr
    have hlog := chartLogPlusNorm_bound
      (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM0 hM
        (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
        (BandRoom.belowSide_subset_domain _ hbelow))
    exact hlog.trans ((le_mul_of_one_le_right (chartBackgroundLog_nonneg M) hZ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left B.constant_positive.le)
        (le_of_lt (lt_of_lt_of_le one_pos hZ))))
  background_jets := by
    refine ⟨M, ?_⟩
    intro i sign j l w hw z hz hr
    exact chartBackgroundJet_norm_le J hm (hE i) hroom hM hw
      (BandRoom.belowSide_subset_domain _ hz)
  safe_columns := by
    intro i a ha hready
    obtain ⟨u, hu, hraw⟩ := B.raw_safe i a ha hready
    refine ⟨u, hu, ?_⟩
    apply chartSafeColumn J hm B i (chartBackgroundLog_nonneg M) hraw (chartRawDomain J hm hE B hseed i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr)
    · intro sign j α l hlab w hw z hz hzu hr
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM0 hM
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    · intro sign j hj α l hlab hEnter w hw z hc hd hr hwin
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM0 hM
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hd)
  transition := by
    intro t ht
    let U := B.transition t ht
    exact {
      truncation := U.truncation
      truncation_terms := U.truncation_terms
      evaluation := U.evaluation
      estimate := fun i w hw z hz =>
        (U.estimate i w hw z hz).trans
          (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (chartBackgroundLog_nonneg M)) (Real.exp_pos _).le) }
  joinPrecision := 1
  joinPrecision_positive := one_pos
  fringePrecision := 1
  fringePrecision_positive := one_pos
  background_join := by
    intro i sign j hj l z hz hr
    have hp := chartRoom_subset_preimage hroom sign j hz.1
    rw [hE i |>.background_jet sign j l [] z hp,
      hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l [] z hp, sub_self, norm_zero]
    exact mul_nonneg (add_pos_of_pos_of_nonneg B.constant_positive
      (chartBackgroundLog_nonneg M)).le (Real.exp_pos _).le
  background_fringe := by
    intro i sign j hj l z hz hr
    have hp := chartRoom_subset_preimage hroom sign j hz.1
    rw [hE i |>.background_jet sign j l [] z hp,
      hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l [] z hp, sub_self, norm_zero]
    exact mul_nonneg (add_pos_of_pos_of_nonneg B.constant_positive
      (chartBackgroundLog_nonneg M)).le (Real.exp_pos _).le
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha w hw d => Classical.choose (sourceExists i sign j a ha w hw d)
  source_count := fun i sign j a ha w hw d =>
    (Classical.choose_spec (sourceExists i sign j a ha w hw d)).count_le
  source_precision := fun i sign j a ha w hw d q =>
    (Classical.choose_spec (sourceExists i sign j a ha w hw d)).precision q
  source_prefactor := fun i sign j a ha w hw d q =>
    (Classical.choose_spec (sourceExists i sign j a ha w hw d)).prefactor q
  source_cost_lower := fun i sign j a ha w hw d q =>
    (Classical.choose_spec (sourceExists i sign j a ha w hw d)).cost_lower q
  }
  refine ⟨U, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · intro i sign j a ha w hw d
    exact Classical.choose_spec (sourceExists i sign j a ha w hw d)
  · intro t ht
    rfl
/-- Raw-label bounds on a chart re-evaluation give differentiated bounds on the same family for that
re-evaluation, keeping the raw transitions and using prescribed truncations of the constant background trees,
with every-column safety when B.EveryColumn is supplied. Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`. -/
theorem exists_chartBounds_of_rawBounds (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (bt : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
      PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 t.budget)
    (hbt_pos : ∀ l sign j t ht hm, 0 < (bt l sign j t ht hm).cutoff)
    (hbt_terms : ∀ l sign j t ht hm, ∀ a ∈ (bt l sign j t ht hm).terms, a < max 0 t.budget + 1) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation = (B.transition t ht).truncation) ∧
      (∀ l sign j t ht hm,
        (D.background_transition l sign j t ht hm).truncation = bt l sign j t ht hm) ∧
      (B.EveryColumn → ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u) := by
  classical
  obtain ⟨M, hM⟩ := hjets
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM' : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M₀ := by
    intro l w hw x hx
    exact (hM l w hw x hx).trans (le_max_right 0 M)
  let L : ℝ := max 1 (Real.log (max 1 M₀))
  have hL₀ : 0 ≤ L := chartBackgroundLog_nonneg M₀
  have hL₁ : 1 ≤ L := one_le_chartBackgroundLog M₀
  obtain ⟨U, hthr, hUconstant, hUsources, hUtrans, _hUprecision, _hUjoinPrecision,
    _hUsourceCount⟩ :=
    chartUniformBoundsOfRawBounds J hm T seed E' hE hroom (M := M₀) hM₀ hM' B hseed
  have sourceGood (s : PacketSourceIndex U) :
      ChartGoodSource B M₀ U.threshold s.member s.sign s.band s.atom s.word s.direction
        (U.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction) :=
    hUsources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction
  have sourceNoJoin (s : PacketSourceIndex U) : s.term.mechanism.joinIndex = none :=
    (sourceGood s).no_join s.index
  let lossData : FixedSourceLossData T E' U := {
    normalization := B.normalization
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    joinReserve := 1 / 2
    joinReserve_positive := by norm_num
    joinReserve_lt_one := by norm_num
    join_precision_room := by
      intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj }
  let Kbase : ℝ := U.constant
  have hKbase : 0 ≤ Kbase := U.constant_positive.le
  have hLbase : L ≤ Kbase := by
    dsimp [Kbase]
    rw [hUconstant]
    exact le_add_of_nonneg_left B.constant_positive.le
  have lossEvent : FixedSourceLossEvent T E' U lossData := by
    intro epsilon hepsilon
    obtain ⟨c₀, H₀, hH₀, hlevel⟩ := B.sourceLossEvent epsilon hepsilon
    refine ⟨c₀ + Kbase, H₀, hH₀, ?_⟩
    intro c H hc hH
    obtain ⟨hcnon, hinput⟩ := hlevel (c - Kbase) H (by linarith) hH
    refine ⟨by linarith, ?_⟩
    intro hbaseline
    have hbaselineB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := by
      simpa only [hthr] using hbaseline
    have hn := hinput hbaselineB
    let sourceFacts := fun s : PacketSourceIndex U =>
      (sourceGood s).numerical epsilon (c - Kbase) H hn
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
    · intro s z hz hr
      exact (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
    · intro s hnone sign α w hw z hz hr hdem hdom
      have hα := hdem.requestedMainLabel
      exact ((sourceFacts s).raw_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign α hα w hw hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j α l hlab w hw z hz hr _hdem hdom
      have hnorm := chartBackgroundRawJet_norm_le J hm (hE s.member) hroom hM₀ hM'
        (roomSign := s.sign) (labelSign := sign) (roomBand := s.band) (labelBand := j)
        α l hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone l w hw z hz hr
      have hnorm := chartBackgroundJet_norm_le J hm (hE s.member) hroom hM'
        (sign := s.sign) (j := s.band) (l := l) hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).background s.sign s.band l).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s cutoff r hrule hd hl cos hcut hmech w hw z hz hr
      exact ((sourceFacts s).rule_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        cutoff r hrule hd hl cos hcut hmech w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone r hrule hband w hw z hz hr
      exact ((sourceFacts s).normalization_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        r hrule hband w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j l hjl z hz hr hdom
      exact ((sourceFacts s).scale_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign j l hjl hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
  let D : DifferentiatedPacketBounds T E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := lossEvent
    background_transition := by
      intro l sign j t ht hmt
      let Q := bt l sign j t ht hmt
      have hterms : Q.terms = {0} :=
        chartBackgroundTruncation_terms_zero l sign j t.budget Q (hbt_pos l sign j t ht hmt)
      let evalData := fun i => chartBackgroundTransitionFormulaEvaluation seed E' hE hroom
        i l sign j t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := hbt_terms l sign j t ht hmt
        cutoff_positive := hbt_pos l sign j t ht hmt
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_
        zero_child := ?_ }
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
      · intro i h w hw z hz
        have hp := chartRoom_subset_preimage hroom sign j hz.1.1
        have hval : (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value none =
            (fun x => E.background (complexOrdinaryPart x) l) := by
          funext x
          change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
            (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
            E.background (complexOrdinaryPart x) l else 0) = _
          rw [chartSnocZero]
          simp
        rw [hE i |>.backgroundRaw_jet l sign (PacketLabel.child j 0 0) w z hp,
          hE i |>.background_jet sign ⟨j.val + 1, h⟩ l w z hp, hval]
    background_label_transition := by
      intro l sign j α t ht hα hlab
      let Q := chartBackgroundLabelTruncation (J := J) (hm := hm) l sign j α t.budget
      have hterms : Q.terms = {0} := by rfl
      let evalData := fun i => chartBackgroundLabelTransitionFormulaEvaluation seed E' hE hroom
        i l sign j α hα t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := ?_
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_ }
      · intro a ha
        rw [hterms] at ha
        simp only [Finset.mem_singleton] at ha
        subst a
        have h := le_max_left (0 : ℝ) t.budget
        linarith
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
    differentiated_background_join := by
      intro i sign j hj l w hw z hz hr
      have hp := chartRoom_subset_preimage hroom sign j hz.1
      rw [hE i |>.background_jet sign j l w z hp,
        hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l w z hp, sub_self, norm_zero]
      exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le }
  refine ⟨D, ?_, ?_, ?_⟩
  · intro t ht
    exact hUtrans t ht
  · intro l sign j t ht hmt
    rfl
  · intro hEvery i u hstart hready
    have hreadyB : B.threshold.Ready (T.test i).path u := by
      change U.threshold.Ready (T.test i).path u at hready
      exact hthr ▸ hready
    have hraw := hEvery i u hstart hreadyB
    have hbg : ∀ sign j α l, RequestedBackgroundLabel R sign j α l →
        ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
          z.re = u → B.threshold.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j α l hlab w hw z hz hzu hr
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    have hbgEnt : ∀ sign j (hj : 0 < j.val) α l, RequestedBackgroundLabel R sign j α l →
        (T.test i).path.scale j u / Real.rpow ((T.test i).path.referenceLog j u)
          ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j →
        ∀ w ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
          z ∈ ((T.test i).geometry.room sign j).domain → B.threshold.Ready (T.test i).path z.re →
          |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              R.collarWindowConstant * Real.log (2 + (T.test i).path.enteringExceptional j) →
              logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j hj α l hlab hEnter w hw z hcol hdom hr hwin
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hdom)
    have hs := chartSafeColumn J hm B i hL₀ hraw (chartRawDomain J hm hE B hseed i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr)
      hbg hbgEnt
    simpa [D, hthr, hUconstant] using hs

/-- `exists_chartBounds_of_rawBounds` with the provenance of its construction: the differentiated bounds keep the
threshold and the normalization formulas of the raw bounds, and every source is a cutoff source (no join).
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158`. -/
theorem exists_chartBounds_of_rawBounds_provenance (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (bt : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
      PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 t.budget)
    (hbt_pos : ∀ l sign j t ht hm, 0 < (bt l sign j t ht hm).cutoff)
    (hbt_terms : ∀ l sign j t ht hm, ∀ a ∈ (bt l sign j t ht hm).terms, a < max 0 t.budget + 1) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation = (B.transition t ht).truncation) ∧
      (∀ l sign j t ht hm,
        (D.background_transition l sign j t ht hm).truncation = bt l sign j t ht hm) ∧
      (B.EveryColumn → ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      D.threshold = B.threshold ∧ D.normalization = B.normalization ∧
      ∀ s : PacketSourceIndex D.toUniformPacketBounds, s.term.mechanism.joinIndex = none := by
  classical
  obtain ⟨M, hM⟩ := hjets
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM' : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M₀ := by
    intro l w hw x hx
    exact (hM l w hw x hx).trans (le_max_right 0 M)
  let L : ℝ := max 1 (Real.log (max 1 M₀))
  have hL₀ : 0 ≤ L := chartBackgroundLog_nonneg M₀
  have hL₁ : 1 ≤ L := one_le_chartBackgroundLog M₀
  obtain ⟨U, hthr, hUconstant, hUsources, hUtrans, _hUprecision, _hUjoinPrecision,
    _hUsourceCount⟩ :=
    chartUniformBoundsOfRawBounds J hm T seed E' hE hroom (M := M₀) hM₀ hM' B hseed
  have sourceGood (s : PacketSourceIndex U) :
      ChartGoodSource B M₀ U.threshold s.member s.sign s.band s.atom s.word s.direction
        (U.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction) :=
    hUsources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction
  have sourceNoJoin (s : PacketSourceIndex U) : s.term.mechanism.joinIndex = none :=
    (sourceGood s).no_join s.index
  let lossData : FixedSourceLossData T E' U := {
    normalization := B.normalization
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    joinReserve := 1 / 2
    joinReserve_positive := by norm_num
    joinReserve_lt_one := by norm_num
    join_precision_room := by
      intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj }
  let Kbase : ℝ := U.constant
  have hKbase : 0 ≤ Kbase := U.constant_positive.le
  have hLbase : L ≤ Kbase := by
    dsimp [Kbase]
    rw [hUconstant]
    exact le_add_of_nonneg_left B.constant_positive.le
  have lossEvent : FixedSourceLossEvent T E' U lossData := by
    intro epsilon hepsilon
    obtain ⟨c₀, H₀, hH₀, hlevel⟩ := B.sourceLossEvent epsilon hepsilon
    refine ⟨c₀ + Kbase, H₀, hH₀, ?_⟩
    intro c H hc hH
    obtain ⟨hcnon, hinput⟩ := hlevel (c - Kbase) H (by linarith) hH
    refine ⟨by linarith, ?_⟩
    intro hbaseline
    have hbaselineB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := by
      simpa only [hthr] using hbaseline
    have hn := hinput hbaselineB
    let sourceFacts := fun s : PacketSourceIndex U =>
      (sourceGood s).numerical epsilon (c - Kbase) H hn
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
    · intro s z hz hr
      exact (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
    · intro s hnone sign α w hw z hz hr hdem hdom
      have hα := hdem.requestedMainLabel
      exact ((sourceFacts s).raw_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign α hα w hw hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j α l hlab w hw z hz hr _hdem hdom
      have hnorm := chartBackgroundRawJet_norm_le J hm (hE s.member) hroom hM₀ hM'
        (roomSign := s.sign) (labelSign := sign) (roomBand := s.band) (labelBand := j)
        α l hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone l w hw z hz hr
      have hnorm := chartBackgroundJet_norm_le J hm (hE s.member) hroom hM'
        (sign := s.sign) (j := s.band) (l := l) hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).background s.sign s.band l).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s cutoff r hrule hd hl cos hcut hmech w hw z hz hr
      exact ((sourceFacts s).rule_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        cutoff r hrule hd hl cos hcut hmech w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone r hrule hband w hw z hz hr
      exact ((sourceFacts s).normalization_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        r hrule hband w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j l hjl z hz hr hdom
      exact ((sourceFacts s).scale_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign j l hjl hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
  let D : DifferentiatedPacketBounds T E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := lossEvent
    background_transition := by
      intro l sign j t ht hmt
      let Q := bt l sign j t ht hmt
      have hterms : Q.terms = {0} :=
        chartBackgroundTruncation_terms_zero l sign j t.budget Q (hbt_pos l sign j t ht hmt)
      let evalData := fun i => chartBackgroundTransitionFormulaEvaluation seed E' hE hroom
        i l sign j t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := hbt_terms l sign j t ht hmt
        cutoff_positive := hbt_pos l sign j t ht hmt
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_
        zero_child := ?_ }
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
      · intro i h w hw z hz
        have hp := chartRoom_subset_preimage hroom sign j hz.1.1
        have hval : (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value none =
            (fun x => E.background (complexOrdinaryPart x) l) := by
          funext x
          change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
            (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
            E.background (complexOrdinaryPart x) l else 0) = _
          rw [chartSnocZero]
          simp
        rw [hE i |>.backgroundRaw_jet l sign (PacketLabel.child j 0 0) w z hp,
          hE i |>.background_jet sign ⟨j.val + 1, h⟩ l w z hp, hval]
    background_label_transition := by
      intro l sign j α t ht hα hlab
      let Q := chartBackgroundLabelTruncation (J := J) (hm := hm) l sign j α t.budget
      have hterms : Q.terms = {0} := by rfl
      let evalData := fun i => chartBackgroundLabelTransitionFormulaEvaluation seed E' hE hroom
        i l sign j α hα t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := ?_
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_ }
      · intro a ha
        rw [hterms] at ha
        simp only [Finset.mem_singleton] at ha
        subst a
        have h := le_max_left (0 : ℝ) t.budget
        linarith
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
    differentiated_background_join := by
      intro i sign j hj l w hw z hz hr
      have hp := chartRoom_subset_preimage hroom sign j hz.1
      rw [hE i |>.background_jet sign j l w z hp,
        hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l w z hp, sub_self, norm_zero]
      exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hUtrans t ht
  · intro l sign j t ht hmt
    rfl
  · intro hEvery i u hstart hready
    have hreadyB : B.threshold.Ready (T.test i).path u := by
      change U.threshold.Ready (T.test i).path u at hready
      exact hthr ▸ hready
    have hraw := hEvery i u hstart hreadyB
    have hbg : ∀ sign j α l, RequestedBackgroundLabel R sign j α l →
        ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
          z.re = u → B.threshold.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j α l hlab w hw z hz hzu hr
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    have hbgEnt : ∀ sign j (hj : 0 < j.val) α l, RequestedBackgroundLabel R sign j α l →
        (T.test i).path.scale j u / Real.rpow ((T.test i).path.referenceLog j u)
          ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j →
        ∀ w ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
          z ∈ ((T.test i).geometry.room sign j).domain → B.threshold.Ready (T.test i).path z.re →
          |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              R.collarWindowConstant * Real.log (2 + (T.test i).path.enteringExceptional j) →
              logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j hj α l hlab hEnter w hw z hcol hdom hr hwin
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hdom)
    have hs := chartSafeColumn J hm B i hL₀ hraw (chartRawDomain J hm hE B hseed i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr)
      hbg hbgEnt
    simpa [D, hthr, hUconstant] using hs
  · exact hthr
  · rfl
  · exact sourceNoJoin

/-- Differentiated chart bounds retain the raw source floor and count, unit
join precision, and their fixed zero join weight and half reserve on the
same bounds as the transition, normalization and no-join certificates.
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158,407–429`. -/
theorem exists_chartBounds_of_rawBounds_numerical (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (seed E' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i))
    (hE : ∀ i, ChartReevaluation J hm (T.test i) (seed i) (E' i))
    (hroom : R.ordinary.larger ⊆ E.domain)
    (hjets : ∃ M : ℝ, ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (B : RawPacketBounds T E')
    (hseed : ∀ i (z : ℂ), (T.test i).InWindow B.threshold z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (bt : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
      PrefixTruncation ((J.toCore hm).backgroundAtlas l).tree sign j 0 t.budget)
    (hbt_pos : ∀ l sign j t ht hm, 0 < (bt l sign j t ht hm).cutoff)
    (hbt_terms : ∀ l sign j t ht hm, ∀ a ∈ (bt l sign j t ht hm).terms, a < max 0 t.budget + 1) :
    ∃ D : DifferentiatedPacketBounds T E',
      (∀ t ht, (D.transition t ht).truncation = (B.transition t ht).truncation) ∧
      (∀ l sign j t ht hm,
        (D.background_transition l sign j t ht hm).truncation = bt l sign j t ht hm) ∧
      (B.EveryColumn → ∀ i u, (T.test i).path.start < u → D.threshold.Ready (T.test i).path u →
        SafeColumn (E' i) D.threshold D.constant u) ∧
      D.threshold = B.threshold ∧ D.normalization = B.normalization ∧
      (∀ s : PacketSourceIndex D.toUniformPacketBounds, s.term.mechanism.joinIndex = none) ∧
      D.sourcePrecision = B.sourcePrecision ∧ D.joinPrecision = 1 ∧
      D.joinWeight = 0 ∧ D.joinReserve = 1 / 2 ∧ D.sourceCount = B.sourceCount := by
  classical
  obtain ⟨M, hM⟩ := hjets
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM' : ∀ l, ∀ w ∈ R.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ R.ordinary.larger →
        ‖complexIndependentJet w (fun y => E.background (complexOrdinaryPart y) l) x‖ ≤ M₀ := by
    intro l w hw x hx
    exact (hM l w hw x hx).trans (le_max_right 0 M)
  let L : ℝ := max 1 (Real.log (max 1 M₀))
  have hL₀ : 0 ≤ L := chartBackgroundLog_nonneg M₀
  have hL₁ : 1 ≤ L := one_le_chartBackgroundLog M₀
  obtain ⟨U, hthr, hUconstant, hUsources, hUtrans, hUprecision, hUjoinPrecision,
    hUsourceCount⟩ :=
    chartUniformBoundsOfRawBounds J hm T seed E' hE hroom (M := M₀) hM₀ hM' B hseed
  have sourceGood (s : PacketSourceIndex U) :
      ChartGoodSource B M₀ U.threshold s.member s.sign s.band s.atom s.word s.direction
        (U.sources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction) :=
    hUsources s.member s.sign s.band s.atom s.requested s.word s.word_requested s.direction
  have sourceNoJoin (s : PacketSourceIndex U) : s.term.mechanism.joinIndex = none :=
    (sourceGood s).no_join s.index
  let lossData : FixedSourceLossData T E' U := {
    normalization := B.normalization
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    joinReserve := 1 / 2
    joinReserve_positive := by norm_num
    joinReserve_lt_one := by norm_num
    join_precision_room := by
      intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj }
  let Kbase : ℝ := U.constant
  have hKbase : 0 ≤ Kbase := U.constant_positive.le
  have hLbase : L ≤ Kbase := by
    dsimp [Kbase]
    rw [hUconstant]
    exact le_add_of_nonneg_left B.constant_positive.le
  have lossEvent : FixedSourceLossEvent T E' U lossData := by
    intro epsilon hepsilon
    obtain ⟨c₀, H₀, hH₀, hlevel⟩ := B.sourceLossEvent epsilon hepsilon
    refine ⟨c₀ + Kbase, H₀, hH₀, ?_⟩
    intro c H hc hH
    obtain ⟨hcnon, hinput⟩ := hlevel (c - Kbase) H (by linarith) hH
    refine ⟨by linarith, ?_⟩
    intro hbaseline
    have hbaselineB : ∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons := by
      simpa only [hthr] using hbaseline
    have hn := hinput hbaselineB
    let sourceFacts := fun s : PacketSourceIndex U =>
      (sourceGood s).numerical epsilon (c - Kbase) H hn
    refine {
      cost_large := ?_
      cutoff_raw_loss := ?_
      cutoff_background_raw_loss := ?_
      cutoff_background_loss := ?_
      cutoff_rule_loss := ?_
      cutoff_normalization_loss := ?_
      cutoff_scale_loss := ?_
      join_normalization_loss := ?_
      later_join_normalization_loss := ?_
      join_factor_loss := ?_ }
    · intro s z hz hr
      exact (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
    · intro s hnone sign α w hw z hz hr hdem hdom
      have hα := hdem.requestedMainLabel
      exact ((sourceFacts s).raw_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign α hα w hw hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j α l hlab w hw z hz hr _hdem hdom
      have hnorm := chartBackgroundRawJet_norm_le J hm (hE s.member) hroom hM₀ hM'
        (roomSign := s.sign) (labelSign := sign) (roomBand := s.band) (labelBand := j)
        α l hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone l w hw z hz hr
      have hnorm := chartBackgroundJet_norm_le J hm (hE s.member) hroom hM'
        (sign := s.sign) (j := s.band) (l := l) hw (PacketSourceIndex.mem_room_of_mem_active hz)
      have hlog : logPlusNorm (((E' s.member).background s.sign s.band l).jet w z) ≤ L :=
        chartLogPlusNorm_bound hnorm
      have hcost := (sourceFacts s).cost_large s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
      exact hlog.trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s cutoff r hrule hd hl cos hcut hmech w hw z hz hr
      exact ((sourceFacts s).rule_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        cutoff r hrule hd hl cos hcut hmech w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone r hrule hband w hw z hz hr
      exact ((sourceFacts s).normalization_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        r hrule hband w hw).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s hnone sign j l hjl z hz hr hdom
      exact ((sourceFacts s).scale_loss s.index z (PacketSourceIndex.mem_room_of_mem_active hz) hr hz.2
        sign j l hjl hdom).trans (by dsimp only [PacketSourceIndex.term]; linarith)
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
    · intro s j hj
      rw [sourceNoJoin s] at hj
      cases hj
  let D : DifferentiatedPacketBounds T E' := {
    toUniformPacketBounds := U
    fixedSourceLossData := lossData
    sourceLossEvent := lossEvent
    background_transition := by
      intro l sign j t ht hmt
      let Q := bt l sign j t ht hmt
      have hterms : Q.terms = {0} :=
        chartBackgroundTruncation_terms_zero l sign j t.budget Q (hbt_pos l sign j t ht hmt)
      let evalData := fun i => chartBackgroundTransitionFormulaEvaluation seed E' hE hroom
        i l sign j t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := hbt_terms l sign j t ht hmt
        cutoff_positive := hbt_pos l sign j t ht hmt
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_
        zero_child := ?_ }
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
      · intro i h w hw z hz
        have hp := chartRoom_subset_preimage hroom sign j hz.1.1
        have hval : (flagBackgroundRaw E l (PacketLabel.child j 0 0)).value none =
            (fun x => E.background (complexOrdinaryPart x) l) := by
          funext x
          change (if (Fin.snoc (α := fun _ : Fin (j.val + 1) => ℝ)
            (0 : Space j.val) (0 : ℝ) : Space (j.val + 1)) = 0 then
            E.background (complexOrdinaryPart x) l else 0) = _
          rw [chartSnocZero]
          simp
        rw [hE i |>.backgroundRaw_jet l sign (PacketLabel.child j 0 0) w z hp,
          hE i |>.background_jet sign ⟨j.val + 1, h⟩ l w z hp, hval]
    background_label_transition := by
      intro l sign j α t ht hα hlab
      let Q := chartBackgroundLabelTruncation (J := J) (hm := hm) l sign j α t.budget
      have hterms : Q.terms = {0} := by rfl
      let evalData := fun i => chartBackgroundLabelTransitionFormulaEvaluation seed E' hE hroom
        i l sign j α hα t.budget Q hterms
      refine {
        truncation := Q
        truncation_terms := ?_
        evaluation := fun i => (Classical.choose (evalData i)).restrict fun _ hz => hz.1
        estimate := ?_ }
      · intro a ha
        rw [hterms] at ha
        simp only [Finset.mem_singleton] at ha
        subst a
        have h := le_max_left (0 : ℝ) t.budget
        linarith
      · intro i w hw z hz
        have hzero := Classical.choose_spec (evalData i) w z
        show ‖(Classical.choose (evalData i)).jet w z‖ ≤ _
        rw [hzero, norm_zero]
        exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le
    differentiated_background_join := by
      intro i sign j hj l w hw z hz hr
      have hp := chartRoom_subset_preimage hroom sign j hz.1
      rw [hE i |>.background_jet sign j l w z hp,
        hE i |>.background_jet sign ⟨j.val + 1, hj⟩ l w z hp, sub_self, norm_zero]
      exact mul_nonneg U.constant_positive.le (Real.exp_pos _).le }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hUtrans t ht
  · intro l sign j t ht hmt
    rfl
  · intro hEvery i u hstart hready
    have hreadyB : B.threshold.Ready (T.test i).path u := by
      change U.threshold.Ready (T.test i).path u at hready
      exact hthr ▸ hready
    have hraw := hEvery i u hstart hreadyB
    have hbg : ∀ sign j α l, RequestedBackgroundLabel R sign j α l →
        ∀ w ∈ R.derivatives, ∀ z, z ∈ ((T.test i).geometry.room sign j).belowSide →
          z.re = u → B.threshold.Ready (T.test i).path z.re →
            logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j α l hlab w hw z hz hzu hr
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
          (BandRoom.belowSide_subset_domain _ hz))
    have hbgEnt : ∀ sign j (hj : 0 < j.val) α l, RequestedBackgroundLabel R sign j α l →
        (T.test i).path.scale j u / Real.rpow ((T.test i).path.referenceLog j u)
          ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional j →
        ∀ w ∈ R.derivatives, ∀ z,
          z ∈ ((T.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar →
          z ∈ ((T.test i).geometry.room sign j).domain → B.threshold.Ready (T.test i).path z.re →
          |(T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (T.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
              R.collarWindowConstant * Real.log (2 + (T.test i).path.enteringExceptional j) →
              logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤ L := by
      intro sign j hj α l hlab hEnter w hw z hcol hdom hr hwin
      exact chartLogPlusNorm_bound
        (chartBackgroundRawJet_norm_le J hm (hE i) hroom hM₀ hM'
          (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hdom)
    have hs := chartSafeColumn J hm B i hL₀ hraw (chartRawDomain J hm hE B hseed i)
      (fun sign j z hz hr => B.scale_large i sign j z hz hr)
      (fun sign j hj z hc hd hr => B.scale_large_entering i sign j hj z hc hd hr)
      hbg hbgEnt
    simpa [D, hthr, hUconstant] using hs
  · exact hthr
  · rfl
  · exact sourceNoJoin
  · exact hUprecision
  · exact hUjoinPrecision
  · rfl
  · rfl
  · exact hUsourceCount

end Hilbert16.OneRateLayers
