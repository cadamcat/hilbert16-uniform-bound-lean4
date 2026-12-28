import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.EnteringBelowSide
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WindowCollarSeparated
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnSeparated
import Hilbert16.MixedLayers.Weighted.Pending.WindowPeriodCounting
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.InitialUses
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private def windowFiniteMax {ι α : Type} [LinearOrder α] (s : Finset ι)
    (f : ι → α) (fallback : α) : α :=
  if h : s.Nonempty then f (Exists.choose (s.exists_max_image f h)) else fallback

private def windowFiniteMin {ι α : Type} [LinearOrder α] (s : Finset ι)
    (f : ι → α) (fallback : α) : α :=
  if h : s.Nonempty then f (Exists.choose (s.exists_min_image f h)) else fallback

private theorem windowFiniteMax_ge {ι α : Type} [LinearOrder α] (s : Finset ι)
    (f : ι → α) (fallback : α) {i : ι} (hi : i ∈ s) :
    f i ≤ windowFiniteMax s f fallback := by
  have hne : s.Nonempty := ⟨i, hi⟩
  simp only [windowFiniteMax, dif_pos hne]
  exact (Exists.choose_spec (s.exists_max_image f hne)).2 i hi

private theorem windowFiniteMin_le {ι α : Type} [LinearOrder α] (s : Finset ι)
    (f : ι → α) (fallback : α) {i : ι} (hi : i ∈ s) :
    windowFiniteMin s f fallback ≤ f i := by
  have hne : s.Nonempty := ⟨i, hi⟩
  simp only [windowFiniteMin, dif_pos hne]
  exact (Exists.choose_spec (s.exists_min_image f hne)).2 i hi

private theorem windowFiniteMax_nonneg {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (fallback : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfallback : 0 ≤ fallback) :
    0 ≤ windowFiniteMax s f fallback := by
  by_cases hne : s.Nonempty
  · simp only [windowFiniteMax, dif_pos hne]
    exact hf _ (Exists.choose_spec (s.exists_max_image f hne)).1
  · simp only [windowFiniteMax, dif_neg hne]
    exact hfallback

private theorem windowFiniteMax_pos {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (fallback : ℝ) (hf : ∀ i ∈ s, 0 < f i) (hfallback : 0 < fallback) :
    0 < windowFiniteMax s f fallback := by
  by_cases hne : s.Nonempty
  · simp only [windowFiniteMax, dif_pos hne]
    exact hf _ (Exists.choose_spec (s.exists_max_image f hne)).1
  · simp only [windowFiniteMax, dif_neg hne]
    exact hfallback

private theorem windowFiniteMin_pos {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (fallback : ℝ) (hf : ∀ i ∈ s, 0 < f i) (hfallback : 0 < fallback) :
    0 < windowFiniteMin s f fallback := by
  by_cases hne : s.Nonempty
  · simp only [windowFiniteMin, dif_pos hne]
    exact hf _ (Exists.choose_spec (s.exists_min_image f hne)).1
  · simp only [windowFiniteMin, dif_neg hne]
    exact hfallback

private theorem windowComparison_in_family {ι : Type} {m k : ℕ} {F : FlagSignature m k}
    {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι}
    {e : RateExpression m × ℝ} (he : ChartComparison e) :
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, hijExpr⟩
  · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, hj.trans hte.symm⟩
  · obtain ⟨t, ht, hte⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, hijExpr.trans hte.symm⟩

/-- The requested weighted labels have a simultaneous safe column in each ready real window, with the entering
collar, at a family constant and threshold. Source: `08-mixed.tex:607–644,1285–1297,1510–1534`;
`02-flags.tex:842–917`; `03-separation.tex:149–172`. -/
theorem MixedWeightedChart.weightedSafeWindows_assembly (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i)) :
    EventuallyInThreshold T (fun K H => RawSafeWindowsOn T E' (X.LabelWeighted array) K H) := by
  classical
  let W := (X.plan array R').working
  obtain ⟨hside, M, pw, εm, hcontrolled⟩ := X.plan_chartControlled array R' T E'
  let BaseLabel := {l : Bool × PacketLabel m // l ∈ requestedMainLabels W}
  letI : Fintype BaseLabel := inferInstance
  let labelAlpha (p : BaseLabel × Fin m)
      (h : p.1.val.2.1 = p.2.castSucc) : Space p.2.val :=
    cast (congrArg Space (by simpa using congrArg Fin.val h)) p.1.val.2.2
  let LabelIndex := Σ p : BaseLabel × Fin m,
    {h : p.1.val.2.1 = p.2.castSucc //
      X.LabelWeighted array p.1.val.1 p.2 (labelAlpha p h) ∧
        p.2 ≤ X.binNode ∧ 0 ≤ X.charge (labelAlpha p h)}
  letI : Fintype LabelIndex := Fintype.ofInjective (fun l : LabelIndex => l.1) (by
    intro x y hxy
    cases x with
    | mk px xrest =>
      cases y with
      | mk py yrest =>
        dsimp at hxy
        subst py
        have hrest : xrest = yrest := Subsingleton.elim _ _
        subst yrest
        rfl)
  let indexEq (l : LabelIndex) := l.2.1
  let rowFacts (l : LabelIndex) := l.2.2
  let αof (l : LabelIndex) := labelAlpha l.1 (indexEq l)
  let latticeCount (l : LabelIndex) :=
    (X.poleLattices (X.charge (αof l)) (rowFacts l).2.2 l.1.2.val).count
  let PoleIndex := Σ l : LabelIndex, Fin (latticeCount l)
  letI : Fintype PoleIndex := inferInstance
  let r := Fintype.card PoleIndex
  let e : Fin r ≃ PoleIndex := (Fintype.equivFin PoleIndex).symm
  let lattices (p : PoleIndex) :=
    X.poleLattices (X.charge (αof p.1)) (rowFacts p.1).2.2 p.1.1.2.val
  let multiple (p : PoleIndex) := (lattices p).multiple p.2
  let period (p : PoleIndex) := (lattices p).period p.2
  let offset (p : PoleIndex) := (lattices p).offset p.2
  have hPeriodPos : ∀ p, 0 < period p := by
    intro p
    exact (lattices p).period_positive p.2
  let poleSweep (p : PoleIndex) := by
    have hlead : X.lead < p.1.1.2 := by
      rcases (rowFacts p.1).1 with ⟨_, _, hlead, _⟩
      exact hlead
    exact X.pole_sweeps (X.charge (αof p.1)) (rowFacts p.1).2.2
      p.1.1.2 hlead (rowFacts p.1).2.1 W hside (X.plan_jetOrder array R') M pw εm T.commonBound
  choose sweepC hsweepC hsweepFamily using poleSweep
  let univIndex : Finset PoleIndex := Finset.univ
  let Cs := windowFiniteMax univIndex sweepC 0
  let periodMax := windowFiniteMax univIndex period 1
  let periodMin := windowFiniteMin univIndex period 1
  let rReal : ℝ := (r : ℝ)
  let spacingScale : ℝ := 32 * (rReal + 1)
  have hspacingScale : 0 < spacingScale := by
    dsimp [spacingScale, rReal]
    positivity
  have hCsNonneg : 0 ≤ Cs := by
    exact windowFiniteMax_nonneg univIndex sweepC 0
      (fun p hp => hsweepC p) le_rfl
  have hperiodMaxPos : 0 < periodMax := by
    exact windowFiniteMax_pos univIndex period 1
      (fun p hp => hPeriodPos p) (by norm_num)
  have hperiodMinPos : 0 < periodMin := by
    exact windowFiniteMin_pos univIndex period 1
      (fun p hp => hPeriodPos p) (by norm_num)
  let delta := min 1 (periodMin / spacingScale)
  have hdelta : 0 < delta := lt_min (by norm_num) (div_pos hperiodMinPos hspacingScale)
  have hdelta1 : delta ≤ 1 := min_le_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Xv := max 1 (Cs * periodMax / Real.log 2)
  have hXv : 0 < Xv := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let L := W.safeIntervalLength
  have hL : 0 < L := W.safeIntervalLength_positive
  let V := spacingScale * delta / L
  have hV : 0 < V := div_pos (mul_pos hspacingScale hdelta) hL
  have hspacing : ∀ p : Fin r, spacingScale * delta ≤ period (e p) := by
    intro p
    have hmin := windowFiniteMin_le univIndex period 1 (Finset.mem_univ (e p))
    have hδle : delta ≤ periodMin / spacingScale := min_le_right _ _
    calc
      spacingScale * delta ≤ spacingScale * (periodMin / spacingScale) :=
        mul_le_mul_of_nonneg_left hδle hspacingScale.le
      _ = periodMin := by field_simp [ne_of_gt hspacingScale]
      _ ≤ period (e p) := hmin
  have hspeedLength : spacingScale * delta ≤ V * L := by
    dsimp [V]
    rw [div_mul_cancel₀ _ (ne_of_gt hL)]
  have hcurvatureLength : ∀ p : Fin r,
      Cs * period (e p) ≤ Xv * Real.log 2 := by
    intro p
    have hcs := windowFiniteMax_ge univIndex sweepC 0 (Finset.mem_univ (e p))
    have hperiod := windowFiniteMax_ge univIndex period 1 (Finset.mem_univ (e p))
    have hquot : Cs * periodMax ≤ (Cs * periodMax / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2)]
    calc
      Cs * period (e p) ≤ Cs * periodMax :=
        mul_le_mul_of_nonneg_left hperiod hCsNonneg
      _ ≤ (Cs * periodMax / Real.log 2) * Real.log 2 := hquot
      _ ≤ Xv * Real.log 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hlog2.le
  choose sweepThreshold hsweepComparison hsweepBound using
    (fun p : PoleIndex => hsweepFamily p Xv V)
  let poleComparisons : List (RateExpression m × ℝ) :=
    univIndex.toList.flatMap fun p => (sweepThreshold p).comparisons
  have hpoleComparisons : ∀ e ∈ poleComparisons, ChartComparison e := by
    intro e he
    simp only [poleComparisons, List.mem_flatMap] at he
    rcases he with ⟨p, hp, he⟩
    exact hsweepComparison p e he
  have hpoleExpr : ∀ e ∈ poleComparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact windowComparison_in_family (hpoleComparisons e he)
  obtain ⟨Kcol, Hcol, hcolExpr, hcol⟩ :=
    X.weightedColumnSeparated array R' T seed E' hE hrooms delta hdelta hdelta1
  obtain ⟨Kcollar, Hcollar, hcollarExpr, hcollar⟩ :=
    X.weightedCollarSeparated array R' T seed E' hE hrooms delta hdelta hdelta1
  obtain ⟨Kgrowth, Hgrowth, hgrowthExpr, hgrowth⟩ :=
    X.weightedColumnGrowth array R' T seed E' hE hrooms delta hdelta hdelta1
  let K0 := max Kcol (max Kcollar Kgrowth)
  let H0 : RateThreshold m :=
    ⟨(((Hcol.comparisons ++ Hcollar.comparisons) ++ Hgrowth.comparisons) ++ poleComparisons)⟩
  refine ⟨K0, H0, ?_, ?_⟩
  · intro e he
    change e ∈ (((Hcol.comparisons ++ Hcollar.comparisons) ++ Hgrowth.comparisons) ++ poleComparisons) at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hcolExpr e he
        · exact hcollarExpr e he
      · exact hgrowthExpr e he
    · exact hpoleExpr e he
  · intro K H hK hKeep
    have hKcol : Kcol ≤ K := le_trans (le_max_left _ _) hK
    have hKcollar : Kcollar ≤ K := le_trans (le_max_of_le_right (le_max_left _ _)) hK
    have hKgrowth : Kgrowth ≤ K := le_trans (le_max_of_le_right (le_max_right _ _)) hK
    have hKeepCol : ∀ e ∈ Hcol.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hKeep e (by simp [H0, he])
    have hKeepCollar : ∀ e ∈ Hcollar.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hKeep e (by simp [H0, he])
    have hKeepGrowth : ∀ e ∈ Hgrowth.comparisons, e ∈ H.comparisons := by
      intro e he
      exact hKeep e (by simp [H0, he])
    have hpoleMem (p : PoleIndex) (e : RateExpression m × ℝ)
        (he : e ∈ (sweepThreshold p).comparisons) : e ∈ poleComparisons := by
      change e ∈ univIndex.toList.flatMap (fun p => (sweepThreshold p).comparisons)
      exact List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), he⟩
    have hKeepPole : ∀ p : PoleIndex, ∀ e ∈ (sweepThreshold p).comparisons,
        e ∈ H.comparisons := by
      intro p e he
      exact hKeep e (by simp [H0, hpoleMem p e he])
    have hReadyCol (i : ι) (u : ℝ) (hu : H.Ready (T.test i).path u) :
        Hcol.Ready (T.test i).path u := by
      intro e he
      exact hu e (hKeepCol e he)
    have hReadyCollar (i : ι) (u : ℝ) (hu : H.Ready (T.test i).path u) :
        Hcollar.Ready (T.test i).path u := by
      intro e he
      exact hu e (hKeepCollar e he)
    have hReadyGrowth (i : ι) (u : ℝ) (hu : H.Ready (T.test i).path u) :
        Hgrowth.Ready (T.test i).path u := by
      intro e he
      exact hu e (hKeepGrowth e he)
    have hReadySweep (i : ι) (p : PoleIndex) (u : ℝ) (hu : H.Ready (T.test i).path u) :
        (sweepThreshold p).Ready (T.test i).path u := by
      intro e he
      exact hu e (hKeepPole p e he)
    have hcolAt := hcol K H hKcol hKeepCol
    have hcollarAt := hcollar K H hKcollar hKeepCollar
    have hgrowthAt := hgrowth K H hKgrowth hKeepGrowth
    intro i a hstart hready
    let Test := T.test i
    have htestControlled :
        ChartControlledTest (X.baseExtension.restrict X.radius X.radius_pos) X.boxRoom M pw εm Test :=
      hcontrolled i
    have sweepFor (f : Fin r) : ∃ x : ℝ → ℝ,
        Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
          ∀ u ∈ Set.Icc a (a + L),
            x u = (lattices (e f)).multiple (e f).2 *
                    ((X.poleRatio (X.charge (αof (e f).1))
                      (rowFacts (e f).1).2.2).value
                  ((X.basePres (X.charge (αof (e f).1))
                    (rowFacts (e f).1).2.2).pointAt (e f).1.1.2.val (Test.input (u : ℂ)))).re ∧
              Xv ≤ x u ∧ V ≤ deriv x u ∧
                |deriv (deriv x) u / (deriv x u) ^ 2| ≤ sweepC (e f) / x u := by
      have hSweep := hsweepBound (e f) Test htestControlled
        (fun l a' _ ha₂ u hu hdom =>
          T.ordinary_jet_bound i l a' (ha₂.trans (X.plan_jetOrder array R')) u hdom
            ((T.test i).cut_lt_of_commonStart_lt hu).le)
        (e f).2 a L hstart
        (fun u hu => hReadySweep i (e f) u (hready u hu))
      exact hSweep
    choose sweeps hsweepFirst hsweepSecond hsweepBounds using sweepFor
    let x : Fin r → ℝ → ℝ := sweeps
    let pfunc : Fin r → ℝ := fun f => period (e f)
    let ofunc : Fin r → ℝ := fun f => offset (e f)
    have hfirst : ∀ f, Differentiable ℝ (x f) := hsweepFirst
    have hsecond : ∀ f, Differentiable ℝ (deriv (x f)) := hsweepSecond
    have hvalue : ∀ f u, u ∈ Set.Icc a (a + L) → Xv ≤ x f u := by
      intro f u hu
      exact (hsweepBounds f u hu).2.1
    have hspeed : ∀ f u, u ∈ Set.Icc a (a + L) → V ≤ deriv (x f) u := by
      intro f u hu
      exact (hsweepBounds f u hu).2.2.1
    have hcurvature : ∀ f u, u ∈ Set.Icc a (a + L) →
        |deriv (deriv (x f)) u / (deriv (x f) u) ^ 2| ≤ Cs / x f u := by
      intro f u hu
      have hcs := windowFiniteMax_ge univIndex sweepC 0 (Finset.mem_univ (e f))
      have hdiv := div_le_div_of_nonneg_right hcs (le_of_lt (lt_of_lt_of_le hXv (hvalue f u hu)))
      exact (hsweepBounds f u hu).2.2.2.trans hdiv
    obtain ⟨u, hu, hdetuned⟩ := exists_window_detuned_column x ofunc pfunc a L delta V Xv Cs
      hL hdelta hV hXv hCsNonneg
      (by intro f; simpa [spacingScale, rReal] using hspacing f)
      (by simpa [spacingScale, rReal] using hspeedLength)
      (by simpa [pfunc, Xv] using hcurvatureLength)
      hfirst hsecond hvalue hspeed hcurvature
    have hrealDetuning : ∀ sign (j : Fin m) (α : Space j.val),
        W.RequestedMainLabel sign ⟨j.castSucc, α⟩ → X.LabelWeighted array sign j α →
        j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α) (l : Fin (X.poleLattices _ hν j.val).count)
        (q : ℤ), 2 * delta ≤
          |(X.poleLattices _ hν j.val).multiple l *
              ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val (Test.input (u : ℂ)))).re -
            ((X.poleLattices _ hν j.val).offset l + (X.poleLattices _ hν j.val).period l * q)| := by
      intro sign j α hl hweighted hj hν l q
      let base : BaseLabel := ⟨(sign, ⟨j.castSucc, α⟩), mem_requestedMainLabels.mpr hl⟩
      let label : LabelIndex := ⟨(base, j), ⟨rfl, ⟨by simpa [labelAlpha] using hweighted,
        hj, by simpa [labelAlpha] using hν⟩⟩⟩
      let p : PoleIndex := ⟨label, l⟩
      let f : Fin r := e.symm p
      have hdet := hdetuned f q
      have hsweep := hsweepBounds f u hu
      change 2 * delta ≤ |sweeps f u - (ofunc f + pfunc f * q)| at hdet
      rw [hsweep.1] at hdet
      have hα : αof label = α := by rfl
      have heq : e (e.symm p) = p := by simp
      cases hα
      dsimp [pfunc, ofunc, f] at hdet
      rw [heq] at hdet
      have hdet' : 2 * delta ≤
          |(lattices p).multiple l *
              ((X.poleRatio (X.charge α) hν).value
                ((X.basePres (X.charge α) hν).pointAt j.val (Test.input (u : ℂ)))).re -
            ((lattices p).offset l + (lattices p).period l * q)| := by
        simpa [offset, period, αof, indexEq, labelAlpha, p, label, base] using hdet
      simpa [labelAlpha, αof, indexEq, lattices, p, label, base] using hdet'
    have huReady : H.Ready Test.path u := hready u hu
    refine ⟨u, hu, ?_⟩
    refine ⟨?_, ?_⟩
    · intro sign j α hl hweighted word' hword z hz admitted hzu hreadyz
      have hzdom : z ∈ (Test.geometry.room sign j).domain :=
        BandRoom.belowSide_subset_domain _ hz
      have hsep : j ≤ X.binNode → ∀ hν : 0 ≤ X.charge α,
          (X.poleLattices _ hν j.val).Separated
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val (Test.input z))) delta := by
        intro hj hν
        exact hcolAt i sign j α hl hweighted hj hν u
          (hrealDetuning sign j α hl hweighted hj hν) z hzdom admitted hzu hreadyz
      exact hgrowthAt i sign j α hl hweighted word' hword z hz admitted hreadyz hsep
    · intro sign j hj α hl hweighted hactive word' hword z hzprev hz admitted hreadyz hwindow
      have hsep : j ≤ X.binNode → ∀ hν : 0 ≤ X.charge α,
          (X.poleLattices _ hν j.val).Separated
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val (Test.input z))) delta := by
        intro hbin hν
        exact hcollarAt i sign j α hl hweighted hbin hν u (hstart.trans_le hu.1) huReady
          (hrealDetuning sign j α hl hweighted hbin hν) hactive z hz admitted hreadyz hwindow
      exact hgrowthAt i sign j α hl hweighted word' hword z
        (enteringCollar_mem_belowSide Test.geometry sign j hj hzprev hz) admitted hreadyz hsep

end Hilbert16.MixedLayers
