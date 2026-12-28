import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.CoveredGrowth
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.Retest.FormalArray
/-!
# Label growth of a charge chart on controlled families
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem familyGrowth_liftedValue_eq_of_eq {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative) :
    g.value r = h.value (cast (congrArg LiftedFunction.Representative e) r) := by
  subst h
  rfl

private theorem familyGrowth_complexIndependentJet_const_zero {d : ℕ}
    (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

private theorem familyGrowth_exists_log_absorb (A c P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
        Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
          A + c * L ≤ (|A| + |c|) * G := by
  let K₀ : ℝ := |A| + |c|
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop 6).eventually_ge_atTop P)
  refine ⟨max T 1, le_max_right _ _, ?_⟩
  intro L G s hTL hs hG
  have hL1 : 1 ≤ L := (le_max_right T 1).trans hTL
  have hLpos : 0 < L := by linarith
  have hExp : P * L ^ 6 ≤ Real.exp L := by
    exact (le_div_iff₀ (pow_pos hLpos 6)).mp (hT L ((le_max_left T 1).trans hTL))
  have hpow : Real.rpow L (s + 1) ≤ L ^ 5 := by
      calc
        Real.rpow L (s + 1) ≤ Real.rpow L (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ = L ^ 5 := Real.rpow_natCast L 5
  have hden : 0 < P * Real.rpow L (s + 1) :=
      mul_pos hP (Real.rpow_pos_of_pos hLpos _)
  have hden5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hLpos _)
  have hdenLe : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
      mul_le_mul_of_nonneg_left hpow hP.le
  have hLfrac : L ≤ Real.exp L / (P * L ^ 5) := by
      apply (le_div_iff₀ hden5).2
      calc
        L * (P * L ^ 5) = P * L ^ 6 := by ring
        _ ≤ Real.exp L := hExp
  have hfrac : Real.exp L / (P * L ^ 5) ≤
        Real.exp L / (P * Real.rpow L (s + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg L) hden hdenLe
  have hLG : L ≤ G := hLfrac.trans (hfrac.trans hG)
  have hK : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hcL : c * L ≤ |c| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have hAL : A + c * L ≤ K₀ * L := by
      dsimp [K₀]
      calc
        A + c * L ≤ |A| + |c| * L := add_le_add (le_abs_self A) hcL
        _ ≤ |A| * L + |c| * L := by nlinarith [abs_nonneg A, hL1]
        _ = (|A| + |c|) * L := by ring
  exact hAL.trans (mul_le_mul_of_nonneg_left hLG hK)

private theorem familyGrowth_mixedCoefficientBox_of_near {am ir pr d : ℝ}
    {x y : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S am ir pr) (hd : ‖y - x‖ ≤ d) :
    y ∈ mixedCoefficientBox S (am + d) (ir + d) (pr + d) := by
  have h1 : ‖y.1 - x.1‖ ≤ d := (norm_fst_le (y - x)).trans hd
  have h2 : ‖y.2.1 - x.2.1‖ ≤ d :=
    ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hd
  have h3 : ‖y.2.2.1 - x.2.2.1‖ ≤ d :=
    (((norm_fst_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
      (norm_snd_le (y - x))).trans hd
  have h4 : ‖y.2.2.2 - x.2.2.2‖ ≤ d :=
    (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
      (norm_snd_le (y - x))).trans hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖y.1‖ = ‖(y.1 - x.1) + x.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.1]
  · calc
      ‖y.2.1‖ = ‖(y.2.1 - x.2.1) + x.2.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖y.2.1 - x.2.1‖ + ‖x.2.1‖ := norm_add_le _ _
      _ < am + d := by linarith [hx.2.1]
  · calc
      ‖y.2.2.1 - (S.stateCenter : ℂ)‖ =
          ‖(y.2.2.1 - x.2.2.1) + (x.2.2.1 - (S.stateCenter : ℂ))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.1 - x.2.2.1‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ < ir + d := by linarith [hx.2.2.1]
  · calc
      ‖y.2.2.2 - complexify S.parameterCenter‖ =
          ‖(y.2.2.2 - x.2.2.2) + (x.2.2.2 - complexify S.parameterCenter)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖y.2.2.2 - x.2.2.2‖ + ‖x.2.2.2 - complexify S.parameterCenter‖ := norm_add_le _ _
      _ < pr + d := by linarith [hx.2.2.2]

private theorem familyGrowth_locally_represented_of_eq
    {Tag : Type} {d : ℕ} {g h : LiftedFunction Tag d} {D₀ : Set ℂ}
    {input : ℂ → ComplexSpace d} (heq : g = h) (E : LiftedEvaluation g D₀ input)
    (z : ℂ) (hz : z ∈ D₀) :
    ∃ (W : Set ℂ) (r : h.Representative), IsOpen W ∧ z ∈ W ∧ h.tag r = E.lift ∧
      ∀ w ∈ W ∩ D₀, input w ∈ h.domain r ∧ ∀ word',
        E.jet word' w = complexIndependentJet word' (h.value r) (input w) := by
  cases heq
  exact E.locally_represented z hz

private theorem familyGrowth_centralRawJet_eq (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hc : X.LabelCentral array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    T.input z ∈ mixedCentralDomain X.passage X.data ∧
      ∀ w', (E.raw sign ⟨j.castSucc, α⟩).jet w' z =
        complexIndependentJet w'
          (fun x => mixedComplexJet X.passage C word (X.data.point x)) (T.input z) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign label := hlabel
  have hraw : ((X.jet array).toCore X.nodes_pos).raw sign label =
      mixedCentral X.passage X.data word := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign label = _
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        simp [hroot]
      rw [mixedRaw, if_pos hidx]
    · have hidx : j.castSucc ≠ 0 := by
        intro h
        exact hroot (by simpa using congrArg Fin.val h)
      have hlast : (label.1 : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have hv : j.val = m := by simpa [label] using congrArg Fin.val h
        omega
      have hnotabsent :
          ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := by
        intro ha
        have ha' : labelAbsent (X.jet array).tree sign label := by
          change labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label
          exact ha
        rcases hc with hzero | ⟨hnot, _⟩
        · exact (hroot hzero).elim
        · exact hnot ha'
      have hlead : j.val ≤ (mixedLeadNode A).val := by
        rcases hc with hzero | ⟨_, hlead⟩
        · exact (hroot hzero).elim
        · exact hlead
      have hprefix : X.prefixRaw sign label = mixedCentral X.passage X.data word := by
        unfold MixedChargeChart.prefixRaw
        have hlead' : label.1.val ≤ (mixedLeadNode A).val := by
          simpa [label] using hlead
        rw [if_pos hlead']
      unfold mixedRaw
      rw [if_neg hidx, if_neg hnotabsent, dif_neg hlast]
      exact hprefix
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    familyGrowth_locally_represented_of_eq hraw (E.raw sign label) z hdom
  have hlocalAt := hlocal z ⟨hW, hdom⟩
  have hx : T.input z ∈ mixedCentralDomain X.passage X.data := by
    simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
  refine ⟨hx, ?_⟩
  intro w'
  calc
    (E.raw sign label).jet w' z =
        complexIndependentJet w' ((mixedCentral X.passage X.data word).value r) (T.input z) :=
          hlocalAt.2 w'
    _ = complexIndependentJet w'
        (fun x => mixedComplexJet X.passage C word (X.data.point x)) (T.input z) := by
      simp [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction]

private theorem familyGrowth_prefixRawJet_eq (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (hp : X.LabelPrefix array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    (∀ hν : 0 ≤ mixedLeadCharge A α,
      T.input z ∈ (X.rawPres _ hν).extractDomain j.val ∧ ∀ w',
        (E.raw sign ⟨j.castSucc, α⟩).jet w' z =
          complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) (T.input z)) ∧
    (¬ 0 ≤ mixedLeadCharge A α → ∀ w', (E.raw sign ⟨j.castSucc, α⟩).jet w' z = 0) := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign label := hlabel
  obtain ⟨hj0, hnotabsent, hlead⟩ := hp
  have hroot : label.1 ≠ 0 := by
    intro h
    exact hj0 (congrArg Fin.val h)
  have hlast : label.1 ≠ Fin.last m := by
    intro h
    have hv : j.val = m := by simpa [label] using congrArg Fin.val h
    omega
  have hge : ¬ label.1.val ≤ (mixedLeadNode A).val := by
    have hv : label.1.val = j.val := rfl
    omega
  have hrawPrefix : ((X.jet array).toCore X.nodes_pos).raw sign label =
      X.prefixRaw sign label := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign label = _
    unfold mixedRaw
    have hnotabsent' :
        ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign label := by
      change ¬ labelAbsent (X.jet array).tree sign label
      exact hnotabsent
    rw [if_neg hroot, if_neg hnotabsent', dif_neg hlast]
  refine ⟨fun hν => ?_, fun hneg w' => ?_⟩
  · have hprefix : X.prefixRaw sign label =
        ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres _ hν).extractDomain j.val)
          ((X.rawPres _ hν).extract j.val j.isLt.le α)
          ((X.rawPres _ hν).isOpen_extractDomain j.val)
          ((X.rawPres _ hν).analyticOnNhd_extract j.val j.isLt.le α) := by
      unfold MixedChargeChart.prefixRaw
      have hlate : ¬ label.1.val ≤ (mixedLeadNode A).val := hge
      rw [if_neg hlate, dif_pos hν]
      rfl
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      familyGrowth_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    refine ⟨?_, fun w' => ?_⟩
    · simpa [ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
    · simpa [ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.2 w'
  · have hprefix : X.prefixRaw sign label = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedChargeChart.prefixRaw
      have hlate : ¬ label.1.val ≤ (mixedLeadNode A).val := hge
      rw [if_neg hlate, dif_neg hneg]
    have hraw := hrawPrefix.trans hprefix
    obtain ⟨W, r, _, hW, _, hlocal⟩ :=
      familyGrowth_locally_represented_of_eq hraw (E.raw sign label) z hdom
    have hlocalAt := hlocal z ⟨hW, hdom⟩
    calc
      (E.raw sign label).jet w' z =
          complexIndependentJet w' ((zeroLifted (FlagLift F) (n + k)).value r) (T.input z) :=
        hlocalAt.2 w'
      _ = 0 := by
        simp only [zeroLifted]
        exact congrFun (familyGrowth_complexIndependentJet_const_zero w') (T.input z)

private theorem familyGrowth_scaleBounds (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide)
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, j ≤ l → (T.test i).path.referenceLog l z.re ≤
      (T.test i).path.referenceLog j z.re) :
    ∀ l, j ≤ l →
      ‖flagScales X.extension ((T.test i).input z) l‖ ≤
        Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      |(flagScales X.extension ((T.test i).input z) l).re| ≤
        (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hroom' : (T'.geometry.room sign j).start < z.re ∧
      (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
    simpa [BandRoom.domain] using hroom
  have hbg : ∀ q, (T'.geometry.determination sign j).background z q =
      X.extension.background (T'.ordinary.value z) q :=
    chartBackground_of_evaluation (X.jet array) X.nodes_pos (E i) sign j z hroom
  have hscale : ∀ l, flagScales X.extension (T'.input z) l =
      (T'.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.extension T' hroom hbg l
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hroom'.1
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have htermpos : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le htermpos hret).le
  intro l hjl
  have hlog : ((T'.geometry.determination sign j).logarithm l z).re ≤
      T'.path.referenceLog l z.re + T'.geometry.error.value z.re := by
    have hangular := T'.geometry.angular_real sign j l z hjl hroom
    have hangular' := abs_le.mp hangular
    linarith
  have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ ≤
      Real.exp (T'.path.referenceLog j z.re + 1) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hlog' := hlog
    have hgap' := hgap l hjl
    change ((T'.geometry.determination sign j).logarithm l z).re ≤ _ at hlog'
    linarith
  have hreal : |((T'.geometry.determination sign j).scale l z).re| ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    by_cases heq : l = j
    · subst l
      have hret := T'.geometry.retained_buffer sign j j z le_rfl hroom
      have hden : 0 < (1 + T'.path.referenceLog j z.re) ^ T'.geometry.bufferPower :=
        pow_pos (by linarith [hrefpos j]) _
      have htermpos : 0 < T'.path.scale j z.re / (1 + T'.path.referenceLog j z.re) ^
          T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
      have hscalePos : 0 < ((T'.geometry.determination sign j).scale j z).re :=
        lt_of_lt_of_le htermpos hret
      rw [abs_of_pos hscalePos]
    · have hjl' : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      have hlmem : l ∈ Finset.univ.filter (j < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl'⟩
      have hterm : 0 ≤ ((T'.geometry.determination sign j).scale l z).re := by
        have hret := T'.geometry.retained_buffer sign j l z hjl hroom
        have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
          pow_pos (by linarith [hrefpos l]) _
        have hpos : 0 < T'.path.scale l z.re /
            (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
          div_pos (Real.exp_pos _) hden
        exact (lt_of_lt_of_le hpos hret).le
      have hsingle := Finset.single_le_sum
        (fun q hq => (show 0 ≤ ((T'.geometry.determination sign j).scale q z).re from by
          have hret := T'.geometry.retained_buffer sign j q z
            (le_of_lt (Finset.mem_filter.mp hq).2) hroom
          have hden : 0 < (1 + T'.path.referenceLog q z.re) ^ T'.geometry.bufferPower :=
            pow_pos (by linarith [hrefpos q]) _
          have htermpos : 0 < T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^
              T'.geometry.bufferPower := div_pos (by unfold FreePath.scale; positivity) hden
          exact (lt_of_lt_of_le htermpos hret).le)) hlmem
      have hinw := T'.geometry.inward_buffer sign j z hroom (by
        exact hz.2)
      have hbuffer : 0 ≤ T'.path.scale j z.re / (T'.geometry.constant *
          Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1)) := by
        apply div_nonneg
        · unfold FreePath.scale
          positivity
        · exact le_of_lt (mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [hrefpos j]) _))
      have hsumMul : 2 * ((T'.geometry.determination sign j).scale l z).re ≤
          T'.geometry.sideWeight * ∑ q ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale q z).re := by
        calc
          2 * ((T'.geometry.determination sign j).scale l z).re ≤
              2 * ∑ q ∈ Finset.univ.filter (j < ·),
                ((T'.geometry.determination sign j).scale q z).re :=
            mul_le_mul_of_nonneg_left hsingle (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right T'.geometry.sideWeight_large hsum_nonneg
      have hinw' := hinw
      rw [FreePath.scale] at hinw'
      have hhalf : ((T'.geometry.determination sign j).scale l z).re ≤
          ((T'.geometry.determination sign j).scale j z).re := by
        have hside : 0 ≤ T'.geometry.sideWeight *
            ∑ q ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale q z).re :=
          mul_nonneg T'.geometry.sideWeight_positive.le hsum_nonneg
        nlinarith [hinw', hbuffer, hsumMul]
      rw [abs_of_nonneg hterm]
      exact hhalf
  constructor
  · rw [hscale l]
    exact hnorm
  · rw [hscale l]
    exact hreal

private theorem familyGrowth_inwardFloor {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).belowSide) :
    Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤
      (((T.test i).geometry.determination sign j).scale j z).re := by
  let T' := T.test i
  have hroom : z ∈ (T'.geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have hstart : (T'.geometry.room sign j).start < z.re := by
    change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
    exact hroom.1
  have hrefpos : ∀ l, 1 < T'.path.referenceLog l z.re :=
    fun l => T'.geometry.reference_positive sign j l z.re hstart
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
      ((T'.geometry.determination sign j).scale l z).re := by
    apply Finset.sum_nonneg
    intro l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hret := T'.geometry.retained_buffer sign j l z (le_of_lt hjl) hroom
    have hden : 0 < (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower :=
      pow_pos (by linarith [hrefpos l]) _
    have hpositive : 0 < T'.path.scale l z.re /
        (1 + T'.path.referenceLog l z.re) ^ T'.geometry.bufferPower := by
      unfold FreePath.scale
      exact div_pos (Real.exp_pos _) hden
    exact (lt_of_lt_of_le hpositive hret).le
  have hpow : 0 < Real.rpow (T'.path.referenceLog j z.re)
      (T'.geometry.sidePower + 1) :=
    Real.rpow_pos_of_pos (by linarith [hrefpos j]) _
  have hden : 0 < T'.geometry.constant *
      Real.rpow (T'.path.referenceLog j z.re) (T'.geometry.sidePower + 1) :=
    mul_pos T'.geometry.constant_positive hpow
  have hdenLe := mul_le_mul_of_nonneg_right (T.geometry_bound i) hpow.le
  have hfrac : Real.exp (T'.path.referenceLog j z.re) /
      (T.commonBound * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      Real.exp (T'.path.referenceLog j z.re) /
        (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
          (T'.geometry.sidePower + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe
  have hinward := T'.geometry.inward_buffer sign j z hroom hz.2
  rw [FreePath.scale] at hinward
  have hleft : 0 ≤ T'.geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (j < ·),
        ((T'.geometry.determination sign j).scale l z).re :=
    mul_nonneg T'.geometry.sideWeight_positive.le hsum
  have hpartial : Real.exp (T'.path.referenceLog j z.re) /
      (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
        (T'.geometry.sidePower + 1)) ≤
      ((T'.geometry.determination sign j).scale j z).re := by
    calc
      _ ≤ T'.geometry.sideWeight *
          ∑ l ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale l z).re +
          Real.exp (T'.path.referenceLog j z.re) /
            (T'.geometry.constant * Real.rpow (T'.path.referenceLog j z.re)
              (T'.geometry.sidePower + 1)) := le_add_of_nonneg_left hleft
      _ ≤ ((T'.geometry.determination sign j).scale j z).re := hinward
  exact hfrac.trans hpartial

set_option maxHeartbeats 1600000 in
private theorem familyGrowth_centralGrowthEstimate (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b) :
    ∃ A₀ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) → L.GrowthDemandRefines R →
        ∀ i sign (j : Fin m) (α : Space j.val),
          (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) → X.LabelCentral array sign j α →
          ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
          (Tf.test i).geometry.error.value z.re ≤ 1 →
          (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
            (Tf.test i).path.referenceLog j z.re) →
          logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
            A₀ + c₁ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Cmove, hCmove, hmove⟩ := X.point_motion
  obtain ⟨Mpass, hMpass⟩ := X.passage.exists_jet_bound C word
  let M₁ : ℝ := max 1 Mpass
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMpass' : Mpass ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let B := mixedTreeSize G
  let δb : ℝ := min (1 / 4) (min (B.amplitude / 4)
    (min (B.inputRadius / 4) (B.parameterRadius / 4)))
  have hδb : 0 < δb := by
    dsimp [δb]
    positivity [B.amplitude_positive, B.input_positive, B.parameter_positive]
  have hδamp : δb ≤ B.amplitude / 4 := by
    dsimp [δb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδinput : δb ≤ B.inputRadius / 4 := by
    dsimp [δb]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδparameter : δb ≤ B.parameterRadius / 4 := by
    dsimp [δb]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Sc : ℝ := ∑ q : Fin 2, ∑ l : Fin m, |clockCoefficients (A.clockExpression q) l|
  have hSc : 0 ≤ Sc := by
    dsimp [Sc]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := δb / (1 + Sc)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεle : ε ≤ δb := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hδb, hSc]
  have hδb1 : δb ≤ 1 / 4 := by dsimp [δb]; exact min_le_left _ _
  have hεle1 : ε ≤ 1 := hεle.trans (by linarith)
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1))
  let c₁ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  refine ⟨A₀, c₁, hc₁, ?_⟩
  intro R ι Tf Ev hEv hL i sign j α hl hc w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hcentralJet := familyGrowth_centralRawJet_eq X array (Ev i) sampleMem hc
    (BandRoom.belowSide_subset_domain _ hz)
  have hcentral := hcentralJet.1
  change complexOrdinaryPart x₀ ∈ X.data.ordinaryDomain ∧
    (X.data.point x₀).1 ∈ mixedComparableDomain c₀ X.passage.threshold
      X.passage.slope X.passage.ratioRadius ∧
    (X.data.point x₀).2 ∈ mixedCoefficientBox S (5 / 4 * B.amplitude)
      (5 / 4 * B.inputRadius) (5 / 4 * B.parameterRadius) at hcentral
  have hxData : complexOrdinaryPart x₀ ∈
      (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain := by
    have hxData' := hcentral.1
    change complexOrdinaryPart x₀ ∈
      (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain at hxData'
    exact hxData'
  have hxOrdBall : complexOrdinaryPart x₀ ∈
      Metric.ball (fun q => (b q : ℂ)) X.radius :=
    (MixedChartData.mem_restrict_ordinaryDomain X.baseData X.radius X.radius_pos).1 hxData |>.2
  have hq₀ : (X.baseData.point x₀).1 ∈
      mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius := by
    have hq₀' := hcentral.2.1
    change ((X.baseData.restrict X.radius X.radius_pos).point x₀).1 ∈ _ at hq₀'
    rw [MixedChartData.restrict_point] at hq₀'
    exact hq₀'
  have hq₀Data : (X.data.point x₀).1 ∈
      mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius :=
    hcentral.2.1
  have hbox₀ : (X.baseData.point x₀).2 ∈ mixedCoefficientBox S
      (5 / 4 * B.amplitude) (5 / 4 * B.inputRadius) (5 / 4 * B.parameterRadius) := by
    have hbox₀' := hcentral.2.2
    change ((X.baseData.restrict X.radius X.radius_pos).point x₀).2 ∈ _ at hbox₀'
    rw [MixedChartData.restrict_point] at hbox₀'
    exact hbox₀'
  have hbox₀Data : (X.data.point x₀).2 ∈ mixedCoefficientBox S
      (5 / 4 * B.amplitude) (5 / 4 * B.inputRadius) (5 / 4 * B.parameterRadius) :=
    hcentral.2.2
  have hlead : j.val ≤ (mixedLeadNode A).val := by
    rcases hc with hroot | ⟨_, h⟩
    · omega
    · exact h
  let u : ℝ := T'.path.referenceLog j z.re
  let W : ℝ := Real.exp (u + 1)
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscaleW : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := by
    intro l hjl
    have h := familyGrowth_scaleBounds X array Tf Ev i sign j z hz herr hgap l hjl
    simpa [T', x₀, u, W] using h.1
  let r : ℝ := ε / (Cmove * W) ^ (m + 1)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hdenge1 : 1 ≤ (Cmove * W) ^ (m + 1) := by
    apply one_le_pow₀
    simpa using mul_le_mul hCmove hW (by norm_num) (by positivity)
  have hrle1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).2 (by linarith [hεle1, hdenge1])
  have hpointMotion (x : ComplexSpace (n + k))
      (hx : x ∈ Metric.ball x₀ r) := by
    have hdist : ‖x - x₀‖ < ε / (Cmove * W) ^ (m + 1) := by
      have h := Metric.mem_ball.mp hx
      simpa [dist_eq_norm, r] using h
    exact hmove j W ε (by linarith [hW]) hε hεle1 x₀ x hxOrdBall hscaleW hdist
  have hclockDelta (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r)
      (q : Fin 2) :
      ‖flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x -
        flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x₀‖ ≤ δb := by
    have hm := hpointMotion x hx
    let coeffSum : ℝ := ∑ l : Fin m, |clockCoefficients (A.clockExpression q) l|
    have hcoeffSum : coeffSum ≤ Sc := by
      dsimp [coeffSum, Sc]
      exact Finset.single_le_sum
        (f := fun q' => ∑ l : Fin m, |clockCoefficients (A.clockExpression q') l|)
        (s := Finset.univ)
        (fun q' _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
        (Finset.mem_univ q)
    have hseries : ‖∑ l : Fin m,
        (clockCoefficients (A.clockExpression q) l : ℂ) *
          (flagScales X.extension x l - flagScales X.extension x₀ l)‖ ≤ coeffSum * ε := by
      calc
        _ ≤ ∑ l : Fin m, ‖(clockCoefficients (A.clockExpression q) l : ℂ) *
            (flagScales X.extension x l - flagScales X.extension x₀ l)‖ := norm_sum_le _ _
        _ ≤ ∑ l : Fin m, |clockCoefficients (A.clockExpression q) l| * ε := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hbefore : l < j
          · have hjlead : j ≤ mixedLeadNode A := Fin.le_def.mpr hlead
            have hzero := X.clock_lead q l (lt_of_lt_of_le hbefore hjlead)
            simp [hzero]
          · have hjl : j ≤ l := le_of_not_gt hbefore
            have hmoveScale := hm.2.2.2.2 l hjl
            calc
              _ = ‖(clockCoefficients (A.clockExpression q) l : ℂ)‖ *
                    ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ := norm_mul _ _
              _ = |clockCoefficients (A.clockExpression q) l| *
                    ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ := by simp
              _ ≤ _ := mul_le_mul_of_nonneg_left hmoveScale (abs_nonneg _)
        _ = coeffSum * ε := by simp [coeffSum, Finset.sum_mul]
    have hclockFormula : flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x -
        flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x₀ =
        (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
          (flagScales X.extension x l - flagScales X.extension x₀ l)) +
          ((X.data.clock q).value (complexOrdinaryPart x) -
            (X.data.clock q).value (complexOrdinaryPart x₀)) := by
      change flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x -
          flagComplexClock X.extension (A.clockExpression q) (X.data.clock q) x₀ = _
      simp only [flagComplexClock]
      have hgroup :
          (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x l + (X.data.clock q).value (complexOrdinaryPart x)) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x₀ l + (X.data.clock q).value (complexOrdinaryPart x₀)) =
          ((∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x l) -
            (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x₀ l)) +
            ((X.data.clock q).value (complexOrdinaryPart x) -
              (X.data.clock q).value (complexOrdinaryPart x₀)) := by abel
      rw [hgroup]
      have hsumDiff :
          (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x l) -
          (∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
              flagScales X.extension x₀ l) =
          ∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
            (flagScales X.extension x l - flagScales X.extension x₀ l) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [hsumDiff]
    calc
      _ = ‖(∑ l : Fin m, (clockCoefficients (A.clockExpression q) l : ℂ) *
            (flagScales X.extension x l - flagScales X.extension x₀ l)) +
            ((X.data.clock q).value (complexOrdinaryPart x) -
              (X.data.clock q).value (complexOrdinaryPart x₀))‖ := by rw [hclockFormula]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hseries (hm.2.2.2.1 q))
      _ ≤ δb := by
        have hmul : (coeffSum + 1) * ε ≤ (Sc + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith [hcoeffSum]) hε.le
        have heq : (Sc + 1) * ε = δb := by
          dsimp [ε]
          field_simp
          ring
        linarith
  have hpointBounds (x : ComplexSpace (n + k)) (hx : x ∈ Metric.ball x₀ r) :
      (X.data.point x).1 ∈
        mixedComparableDomain c₀ X.passage.outerThreshold X.passage.outerSlope
          (2 * X.passage.ratioRadius) ∧
      (X.data.point x).2 ∈ mixedCoefficientBox S (3 / 2 * B.amplitude)
        (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      (X.data.point x).2 ∈ mixedCoefficientBox S (2 * B.amplitude)
        (2 * B.inputRadius) (2 * B.parameterRadius) := by
    have hm := hpointMotion x hx
    have hclock0 : ‖(X.data.point x).1.1 - (X.data.point x₀).1.1‖ ≤ δb := by
      simpa [MixedChartData.point] using hclockDelta x hx 0
    have hclock1 : ‖(X.data.point x).1.2 - (X.data.point x₀).1.2‖ ≤ δb := by
      simpa [MixedChartData.point] using hclockDelta x hx 1
    have hclock : ‖(X.data.point x).1 - (X.data.point x₀).1‖ ≤ δb := by
      rw [Prod.norm_def]
      exact max_le hclock0 hclock1
    have hclocklt : ‖(X.data.point x).1 - (X.data.point x₀).1‖ < 1 := by
      exact lt_of_le_of_lt hclock (by linarith [hδb1])
    have hball : (X.data.point x).1 ∈ Metric.ball (X.data.point x₀).1 1 := by
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using hclocklt
    have houter := X.passage.margin (X.data.point x₀).1 hq₀Data hball
    have hcoeffMove : ‖(X.data.point x).2 - (X.data.point x₀).2‖ ≤ ε := by
      simpa [MixedChartData.point] using hm.2.2.1
    have hcoeff := familyGrowth_mixedCoefficientBox_of_near hbox₀Data hcoeffMove
    rcases hcoeff with ⟨ha, hi, hp, he⟩
    refine ⟨houter, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le ha (by nlinarith [hεle, hδamp, B.amplitude_positive])
      · exact lt_of_lt_of_le hi (by nlinarith [hεle, hδinput, B.input_positive])
      · exact lt_of_lt_of_le hp (by nlinarith [hεle, hδinput, B.input_positive])
      · exact lt_of_lt_of_le he (by nlinarith [hεle, hδparameter, B.parameter_positive])
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le ha (by nlinarith [hεle, B.amplitude_positive])
      · exact lt_of_lt_of_le hi (by nlinarith [hεle, B.input_positive])
      · exact lt_of_lt_of_le hp (by nlinarith [hεle, B.input_positive])
      · exact lt_of_lt_of_le he (by nlinarith [hεle, B.parameter_positive])
  let f : ComplexSpace (n + k) → ℂ := fun x =>
    mixedComplexJet X.passage C word (X.data.point x)
  have hana : AnalyticOnNhd ℂ f (Metric.ball x₀ r) := by
    intro x hx
    have hm := hpointMotion x hx
    obtain ⟨hq, hbox3, hbox2⟩ := hpointBounds x hx
    have hqBase : (X.baseData.point x).1 ∈
        mixedComparableDomain c₀ X.passage.outerThreshold X.passage.outerSlope
          (2 * X.passage.ratioRadius) := by
      have hq' := hq
      change ((X.baseData.restrict X.radius X.radius_pos).point x).1 ∈ _ at hq'
      rw [MixedChartData.restrict_point] at hq'
      exact hq'
    have hboxBase : (X.baseData.point x).2 ∈ mixedCoefficientBox S
        (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
      have hb' := hbox2
      change ((X.baseData.restrict X.radius X.radius_pos).point x).2 ∈ _ at hb'
      rw [MixedChartData.restrict_point] at hb'
      exact hb'
    have ha := analyticAt_mixedCentral_outer X.passage X.baseData word hm.1 hqBase hboxBase
    change AnalyticAt ℂ (fun y => mixedComplexJet X.passage C word (X.baseData.point y)) x
    exact ha
  have hbounded : ∀ x ∈ Metric.ball x₀ r, ‖f x‖ ≤ M₁ := by
    intro x hx
    obtain ⟨hq, hbox3, _⟩ := hpointBounds x hx
    have hclock : ‖(X.data.point x).1 - (X.data.point x₀).1‖ < 1 / 2 := by
      have h0 : ‖(X.data.point x).1.1 - (X.data.point x₀).1.1‖ ≤ δb := by
        simpa [MixedChartData.point] using hclockDelta x hx 0
      have h1 : ‖(X.data.point x).1.2 - (X.data.point x₀).1.2‖ ≤ δb := by
        simpa [MixedChartData.point] using hclockDelta x hx 1
      rw [Prod.norm_def]
      apply max_lt
      · exact lt_of_le_of_lt h0 (by linarith [hδb1])
      · exact lt_of_le_of_lt h1 (by linarith [hδb1])
    have hpass := hMpass (X.data.point x₀).1 hq₀Data (X.data.point x) hclock hbox3
    have hpass' : ‖f x‖ ≤ Mpass := by simpa [f] using hpass
    exact hpass'.trans hMpass'
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hrpos
    convert this using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNδ
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := f) hana hbounded w' hδ (y := x₀) hcenter
  have hjetId := hcentralJet.2 w'
  have hjetbound : ‖complexIndependentJet w' f x₀‖ ≤
      M₁ * ((N + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ / δ ^ w'.length := hcauchy
      _ = M₁ * ((N + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    have hden1 : r ≤ 1 := by
      dsimp [r]
      exact (div_le_one (by positivity)).2 (by nlinarith [hεle1, hdenge1])
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hrpos hden1
  have hprod : 1 ≤ M₁ * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    exact one_le_mul_of_one_le_of_one_le hM₁ hpow
  have hmax : max 1 ‖complexIndependentJet w' f x₀‖ ≤ M₁ * Q ^ w'.length :=
    max_le hprod (by simpa [Q] using hjetbound)
  have hlogjet : logPlusNorm (complexIndependentJet w' f x₀) ≤
      Real.log M₁ + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (by positivity), Real.log_pow] at hlog
    simpa [Q, N] using hlog
  have hlogQ : Real.log Q = Real.log (N + 1) - Real.log ε +
      ((m : ℝ) + 1) * (Real.log Cmove + u + 1) := by
    dsimp [Q, r, W]
    rw [Real.log_div (by positivity) hrpos.ne', Real.log_div hε.ne' (by positivity),
      Real.log_pow, Real.log_mul (lt_of_lt_of_le zero_lt_one hCmove).ne'
        (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hKterm : 0 ≤ -Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1) := by
    have hεlog : Real.log ε ≤ 0 := Real.log_nonpos hε.le hεle1
    have hC0log : 0 ≤ Real.log Cmove := Real.log_nonneg hCmove
    have hmul : 0 ≤ ((m : ℝ) + 1) * (Real.log Cmove + 1) := by positivity
    linarith
  have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
    apply Real.log_nonneg
    have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
    linarith
  have hNlogsmall : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have hlogbound : logPlusNorm (complexIndependentJet w' f x₀) ≤
      A₀ + c₁ * u := by
    rw [hlogQ] at hlogjet
    have hlenlog : N * Real.log (N + 1) ≤
        (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall
        (by positivity)
    have hconst : N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) ≤
        (nmax : ℝ) * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) :=
      mul_le_mul hNle le_rfl hKterm (by positivity)
    have hlin : N * (((m : ℝ) + 1) * u) ≤ (nmax : ℝ) * (((m : ℝ) + 1) * u) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    dsimp [A₀, c₁]
    have hsplit : N * (Real.log (N + 1) - Real.log ε +
        ((m : ℝ) + 1) * (Real.log Cmove + u + 1)) =
        N * Real.log (N + 1) +
          N * (-Real.log ε + ((m : ℝ) + 1) * (Real.log Cmove + 1)) +
          N * (((m : ℝ) + 1) * u) := by ring
    rw [hsplit] at hlogjet
    linarith
  rw [hjetId]
  exact hlogbound

set_option maxHeartbeats 1600000 in
private theorem familyGrowth_prefixGrowthEstimate (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (j : Fin m) (α : Space j.val)
    (hLead : (mixedLeadNode A).val < j.val)
    (hν : 0 ≤ mixedLeadCharge A α) :
    ∃ A₀ B₀ C₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
      ∀ (R : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        L.GrowthDemandRefines R →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) → X.LabelPrefix array sign j α →
        ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        (Tf.test i).geometry.error.value z.re ≤ 1 →
        (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
          (Tf.test i).path.referenceLog j z.re) →
        logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
          A₀ + B₀ * (((Tf.test i).geometry.determination sign j).scale j z).re +
            C₀ * (Tf.test i).path.referenceLog j z.re := by
  classical
  obtain ⟨Cball, εball, Mball, cball, hCball, hεball, hMball, hcball, hball⟩ :=
    X.prefix_ball j α hLead hν
  let M₁ : ℝ := max 1 Mball
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  have hMball' : Mball ≤ M₁ := le_max_right _ _
  let nmax : ℕ := L.derivatives.sup List.length
  let A₀ : ℝ := Real.log M₁ + (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) +
    (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1))
  let B₀ : ℝ := cball + (nmax : ℝ) * cball
  let C₀ : ℝ := (nmax : ℝ) * ((m : ℝ) + 1)
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    have hMlog : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁
    have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
      apply Real.log_nonneg
      have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
      linarith
    have hClog : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  refine ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, ?_⟩
  intro R ι Tf Ev hL i sign hlabel hp w' hw z hz sampleMem herr hgap
  let T' := Tf.test i
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hprefixId := familyGrowth_prefixRawJet_eq X array (Ev i) sampleMem hp
    (BandRoom.belowSide_subset_domain _ hz)
  have hrawjet : ((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z =
      complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀ :=
    (hprefixId.1 hν).2 w'
  have hxextract : x₀ ∈ (X.rawPres _ hν).extractDomain j.val := (hprefixId.1 hν).1
  let u : ℝ := T'.path.referenceLog j z.re
  let W : ℝ := Real.exp (u + 1)
  let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
  have hu : 1 < u := T'.geometry.reference_positive sign j j z.re
    (by
      have hroom := BandRoom.belowSide_subset_domain _ hz
      change (T'.geometry.room sign j).start < z.re ∧ _ ∧ _ at hroom
      exact hroom.1)
  have hW : 1 ≤ W := by
    dsimp [W]
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (u + 1) := Real.exp_le_exp.mpr (by linarith)
  have hscale := familyGrowth_scaleBounds X array Tf Ev i sign j z hz herr hgap
  have hscaleW : ∀ l, j ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W := by
    intro l hjl
    simpa [T', x₀, u, W] using (hscale l hjl).1
  have hs : 0 ≤ s := by
    have := (hscale j le_rfl).2
    simpa [s] using le_trans (abs_nonneg _) this
  have hballInput :
      AnalyticOnNhd ℂ ((X.rawPres _ hν).extract j.val j.isLt.le α)
        (Metric.ball x₀ (εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1))) ∧
      ∀ x ∈ Metric.ball x₀ (εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1)),
        ‖(X.rawPres _ hν).extract j.val j.isLt.le α x‖ ≤ Mball * Real.exp (cball * s) := by
    exact hball W s hW hs x₀ hxextract hscaleW (fun l hjl => (hscale l hjl).2)
  let r₀ : ℝ := εball * Real.exp (-(cball * s)) / (Cball * W) ^ (m + 1)
  let r : ℝ := min 1 r₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr : 0 < r := lt_min zero_lt_one hr₀
  have hrle1 : r ≤ 1 := min_le_left _ _
  have hrle₀ : r ≤ r₀ := min_le_right _ _
  have hana : AnalyticOnNhd ℂ ((X.rawPres _ hν).extract j.val j.isLt.le α)
      (Metric.ball x₀ r) := by
    intro x hx
    exact (hballInput.1 x (Metric.ball_subset_ball hrle₀ hx))
  have hbounded : ∀ x ∈ Metric.ball x₀ r,
      ‖(X.rawPres _ hν).extract j.val j.isLt.le α x‖ ≤ M₁ * Real.exp (cball * s) := by
    intro x hx
    have hb := hballInput.2 x (Metric.ball_subset_ball hrle₀ hx)
    calc
      _ ≤ Mball * Real.exp (cball * s) := hb
      _ ≤ M₁ * Real.exp (cball * s) :=
        mul_le_mul_of_nonneg_right hMball' (Real.exp_nonneg _)
  let N : ℝ := (w'.length : ℝ)
  let δ : ℝ := r / (N + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNle : N ≤ (nmax : ℝ) := by
    have hwordle : w'.length ≤ L.derivatives.sup List.length := Finset.le_sup hw
    change (w'.length : ℝ) ≤ (nmax : ℝ)
    exact_mod_cast hwordle
  have hNδ : N * δ < r := by
    dsimp [δ]
    have hfrac : N / (N + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have := mul_lt_mul_of_pos_left hfrac hr
    convert this using 1 <;> ring
  have hcenter : x₀ ∈ Metric.ball x₀ (r - N * δ) := by
    apply Metric.mem_ball.mpr
    simpa [dist_self] using sub_pos.mpr hNδ
  have hcauchy := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
    (f := fun x => (X.rawPres _ hν).extract j.val j.isLt.le α x)
    hana hbounded w' hδ (y := x₀) hcenter
  have hjetbound :
      ‖complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀‖ ≤
        M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
    calc
      _ ≤ M₁ * Real.exp (cball * s) / δ ^ w'.length := hcauchy
      _ = M₁ * Real.exp (cball * s) * ((N + 1) / r) ^ w'.length := by
        dsimp [δ]
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
  let Q : ℝ := (N + 1) / r
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    calc
      (1 : ℝ) ≤ N + 1 := by linarith
      _ = (N + 1) / 1 := by ring
      _ ≤ (N + 1) / r := div_le_div_of_nonneg_left (by positivity) hr hrle1
  have hExpS : 1 ≤ Real.exp (cball * s) := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg hcball hs
  have hprod : 1 ≤ M₁ * Real.exp (cball * s) * Q ^ w'.length := by
    have hpow : 1 ≤ Q ^ w'.length := one_le_pow₀ hQ
    calc
      1 = 1 * 1 * 1 := by ring
      _ ≤ M₁ * Real.exp (cball * s) * Q ^ w'.length := by gcongr
  have hmax : max 1
      ‖complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀‖ ≤
      M₁ * Real.exp (cball * s) * Q ^ w'.length := max_le hprod hjetbound
  have hlogJet :
      logPlusNorm (complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀) ≤
        Real.log M₁ + cball * s + N * Real.log Q := by
    unfold logPlusNorm
    have hlog := Real.log_le_log (by positivity) hmax
    rw [Real.log_mul (mul_pos (lt_of_lt_of_le zero_lt_one hM₁) (Real.exp_pos _)).ne'
        (pow_pos (lt_of_lt_of_le zero_lt_one hQ) w'.length).ne'] at hlog
    rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow] at hlog
    simpa [N, Q] using hlog
  have hlogr₀ : Real.log r₀ = Real.log εball - cball * s -
      ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    dsimp [r₀, W, u]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hεball) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_pow, Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hCball)) (Real.exp_pos _).ne',
      Real.log_exp]
    push_cast
    ring
  have hlogQle : Real.log Q ≤ Real.log (N + 1) + |Real.log εball| +
      cball * s + ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
    by_cases hsmall : r₀ ≤ 1
    · have hrEq : r = r₀ := min_eq_right hsmall
      dsimp [Q]
      rw [hrEq, Real.log_div (by positivity) hr₀.ne', hlogr₀]
      have hneg : -Real.log εball ≤ |Real.log εball| := by
        calc
          -Real.log εball ≤ |-Real.log εball| := le_abs_self _
          _ = |Real.log εball| := abs_neg _
      push_cast
      linarith
    · have hrEq : r = 1 := min_eq_left (le_of_not_ge hsmall)
      dsimp [Q]
      rw [hrEq]
      simp
      have hpos : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
      have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
      have hε : 0 ≤ |Real.log εball| := abs_nonneg _
      have hs : 0 ≤ cball * s := mul_nonneg hcball hs
      have hcoef : 0 ≤ ((m : ℝ) + 1) * (Real.log Cball + u + 1) := by
        have hmlog : 0 ≤ (m : ℝ) + 1 := by positivity
        have hlogu : 0 ≤ Real.log Cball + u + 1 := by linarith
        exact mul_nonneg hmlog hlogu
      linarith
  have hNlog : 0 ≤ Real.log ((nmax : ℝ) + 1) := by
    apply Real.log_nonneg
    have : 0 ≤ (nmax : ℝ) := Nat.cast_nonneg _
    linarith
  have hNlogsmall : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
  have hKconst : 0 ≤ |Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1) := by
    have hC : 0 ≤ Real.log Cball := Real.log_nonneg hCball
    positivity
  have hlogBound : logPlusNorm
      (complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀) ≤
      A₀ + B₀ * s + C₀ * u := by
    have hterm1 : N * Real.log (N + 1) ≤
        (nmax : ℝ) * Real.log ((nmax : ℝ) + 1) :=
      mul_le_mul hNle (Real.log_le_log (by positivity) (by linarith)) hNlogsmall
        (by positivity)
    have hterm2 : N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) ≤
        (nmax : ℝ) * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) :=
      mul_le_mul hNle le_rfl hKconst (by positivity)
    have hterm3 : N * (((m : ℝ) + 1) * u) ≤
        (nmax : ℝ) * (((m : ℝ) + 1) * u) :=
      mul_le_mul_of_nonneg_right hNle (by positivity)
    have hterm4 : N * (cball * s) ≤ (nmax : ℝ) * (cball * s) :=
      mul_le_mul_of_nonneg_right hNle (mul_nonneg hcball hs)
    dsimp [A₀, B₀, C₀]
    have hlogJet' : logPlusNorm
        (complexIndependentJet w' ((X.rawPres _ hν).extract j.val j.isLt.le α) x₀) ≤
        Real.log M₁ + cball * s +
          N * (Real.log (N + 1) + |Real.log εball| + cball * s +
            ((m : ℝ) + 1) * (Real.log Cball + u + 1)) := by
      have hmulLog := mul_le_mul_of_nonneg_left hlogQle hN
      have haddLog : Real.log M₁ + cball * s + N * Real.log Q ≤
          Real.log M₁ + cball * s +
            N * (Real.log (N + 1) + |Real.log εball| + cball * s +
              ((m : ℝ) + 1) * (Real.log Cball + u + 1)) := by
        exact add_le_add (le_rfl :
          Real.log M₁ + cball * s ≤ Real.log M₁ + cball * s) hmulLog
      exact hlogJet.trans haddLog
    have hsplit :
        N * (Real.log (N + 1) + |Real.log εball| + cball * s +
          ((m : ℝ) + 1) * (Real.log Cball + u + 1)) =
        N * Real.log (N + 1) +
          N * (|Real.log εball| + ((m : ℝ) + 1) * (Real.log Cball + 1)) +
          N * (((m : ℝ) + 1) * u) + N*cball*s := by ring_nf
    -- combine with the first-order cball*s term in the logarithm
    rw [hsplit] at hlogJet'
    nlinarith [hlogJet', hterm1, hterm2, hterm3, hterm4]
  rw [hrawjet]
  exact hlogBound

private theorem familyGrowth_prefixConstants_exists (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (j : Fin m) (α : Space j.val)
    (hLead : (mixedLeadNode A).val < j.val)
    (hν : 0 ≤ mixedLeadCharge A α) :
    ∃ p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      ∀ (R : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        L.GrowthDemandRefines R →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) → X.LabelPrefix array sign j α →
        ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        (Tf.test i).geometry.error.value z.re ≤ 1 →
        (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
          (Tf.test i).path.referenceLog j z.re) →
        logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
          p.1 + p.2.1 * (((Tf.test i).geometry.determination sign j).scale j z).re +
            p.2.2 * (Tf.test i).path.referenceLog j z.re := by
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hbound⟩ :=
    familyGrowth_prefixGrowthEstimate X array L j α hLead hν
  exact ⟨(A₀, B₀, C₀), hA₀, hB₀, hC₀, hbound⟩

private noncomputable def familyGrowth_prefixConstants (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (j : Fin m) (α : Space j.val)
    (hLead : (mixedLeadNode A).val < j.val)
    (hν : 0 ≤ mixedLeadCharge A α) : ℝ × ℝ × ℝ :=
  Classical.choose (familyGrowth_prefixConstants_exists X array L j α hLead hν)

private theorem familyGrowth_prefixConstants_spec (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (j : Fin m) (α : Space j.val)
    (hLead : (mixedLeadNode A).val < j.val)
    (hν : 0 ≤ mixedLeadCharge A α) :
  0 ≤ (familyGrowth_prefixConstants X array L j α hLead hν).1 ∧
    0 ≤ (familyGrowth_prefixConstants X array L j α hLead hν).2.1 ∧
    0 ≤ (familyGrowth_prefixConstants X array L j α hLead hν).2.2 ∧
      ∀ (R : PacketRequest m n k b) (ι : Type)
        (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
        L.GrowthDemandRefines R →
        ∀ i sign, (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) → X.LabelPrefix array sign j α →
        ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
        (Tf.test i).geometry.error.value z.re ≤ 1 →
        (∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
          (Tf.test i).path.referenceLog j z.re) →
        logPlusNorm ((Ev i).raw sign ⟨j.castSucc, α⟩ |>.jet w' z) ≤
          (familyGrowth_prefixConstants X array L j α hLead hν).1 +
            (familyGrowth_prefixConstants X array L j α hLead hν).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_prefixConstants X array L j α hLead hν).2.2 *
              (Tf.test i).path.referenceLog j z.re := by
  exact Classical.choose_spec (familyGrowth_prefixConstants_exists X array L j α hLead hν)

private noncomputable def familyGrowth_prefixData (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (p : Bool × PacketLabel m) : ℝ × ℝ × ℝ := by
  classical
  by_cases hidx : p.2.1.val < m
  · let j : Fin m := ⟨p.2.1.val, hidx⟩
    let α : Space j.val := p.2.2
    by_cases hLead : (mixedLeadNode A).val < j.val
    · by_cases hν : 0 ≤ mixedLeadCharge A α
      · exact familyGrowth_prefixConstants X array L j α hLead hν
      · exact (0, 0, 0)
    · exact (0, 0, 0)
  · exact (0, 0, 0)

private theorem familyGrowth_prefixData_nonneg (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    (p : Bool × PacketLabel m) :
    0 ≤ (familyGrowth_prefixData X array L p).1 ∧
      0 ≤ (familyGrowth_prefixData X array L p).2.1 ∧
      0 ≤ (familyGrowth_prefixData X array L p).2.2 := by
  classical
  unfold familyGrowth_prefixData
  by_cases hidx : p.2.1.val < m
  · let j : Fin m := ⟨p.2.1.val, hidx⟩
    let α : Space j.val := p.2.2
    rw [dif_pos hidx]
    by_cases hLead : (mixedLeadNode A).val < j.val
    · rw [dif_pos hLead]
      by_cases hν : 0 ≤ mixedLeadCharge A α
      · rw [dif_pos hν]
        have h := familyGrowth_prefixConstants_spec X array L j p.2.2 hLead hν
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · rw [dif_neg hν]
        simp
    · rw [dif_neg hLead]
      simp
  · rw [dif_neg hidx]
    simp

private theorem familyGrowth_prefixData_eq (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (L : PacketRequest m n k b)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : X.LabelPrefix array sign j α) (hν : 0 ≤ mixedLeadCharge A α) :
    familyGrowth_prefixData X array L (sign, ⟨j.castSucc, α⟩) =
      familyGrowth_prefixConstants X array L j α hp.2.2 hν := by
  classical
  unfold familyGrowth_prefixData
  simp [hp.2.2, hν]

private theorem familyGrowth_backgroundJetBound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    (hbg : ChartBackgroundEvaluation (X.jet array) X.nodes_pos E)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ chartPreimage T X.extension.domain)
    (Mbg : ℝ) (hMbg : ∀ x, complexOrdinaryPart x ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius →
      ‖complexIndependentJet w
        (fun y => X.baseExtension.background (complexOrdinaryPart y) l) x‖ ≤ Mbg) :
    ‖(E.backgroundRaw l sign α).jet w z‖ ≤ max 1 Mbg := by
  have hOrdEq : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext j
    simp [PacketTest.input, complexOrdinaryPart, Fin.append_left]
  have hOrdBall : T.ordinary.value z ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius := by
    have h := hz.2
    change T.ordinary.value z ∈ X.baseExtension.domain ∧
      T.ordinary.value z ∈ Metric.ball (fun j => (b j : ℂ)) X.radius at h
    exact h.2
  have hxBall : complexOrdinaryPart (T.input z) ∈
      Metric.ball (fun j => (b j : ℂ)) X.radius := by
    rw [hOrdEq]
    exact hOrdBall
  have hjet := hbg.2 l sign α w z hz
  by_cases hzero : α.2 = 0
  · have hformula : (flagBackgroundRaw X.extension l α).value none =
        (fun y => X.baseExtension.background (complexOrdinaryPart y) l) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero,
        MixedChargeChart.extension, FlagChartExtension.restrict]
    rw [hjet, hformula]
    exact (hMbg (T.input z) hxBall).trans (le_max_right _ _)
  · rw [hjet]
    have hzeroFun : (flagBackgroundRaw X.extension l α).value none =
        (fun _ => (0 : ℂ)) := by
      funext y
      simp [flagBackgroundRaw, ExactZeroCharts.holomorphicLiftedFunction, hzero]
    rw [hzeroFun]
    rw [familyGrowth_complexIndependentJet_const_zero]
    simp

private theorem familyGrowth_exceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.exceptional j := by
  classical
  cases h : P.uncappedAnchor j with
  | none => simp [FreePath.exceptional, h]
  | some x =>
      have hx := P.uncapped_positive j x h
      simp only [FreePath.exceptional, h]
      exact Real.log_nonneg (by linarith)

private theorem familyGrowth_enteringExceptional_nonneg (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  classical
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · exact familyGrowth_exceptional_nonneg P ⟨j.val - 1, by omega⟩
  · exact le_rfl

private theorem familyGrowth_absentRawJet_zero (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlabel : z ∈ E.domain sign ⟨j.castSucc, α⟩)
    (habs : X.LabelAbsent array sign j α)
    (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign ⟨j.castSucc, α⟩).jet w z = 0 := by
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hdom : z ∈ E.domain sign ⟨j.castSucc, α⟩ := by
    exact hlabel
  have hroot : label.1 ≠ 0 := by
    intro h
    exact habs.1 (congrArg Fin.val h)
  let g := ((X.jet array).toCore X.nodes_pos).raw sign label
  have hrawCore : ((X.jet array).toCore X.nodes_pos).raw sign label =
      zeroLifted (FlagLift F) (n + k) := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign label = _
    unfold mixedRaw
    have habsent : labelAbsent
        (supportPacketTree array X.monoid X.monoid_finite) sign label := by
      change labelAbsent (X.jet array).tree sign label
      exact habs.2
    rw [if_neg hroot, if_pos habsent]
  have hraw : g = zeroLifted (FlagLift F) (n + k) := by
    simpa [g] using hrawCore
  obtain ⟨W, r, _, hW, _, hlocal⟩ :=
    (E.raw sign label).locally_represented z hdom
  have hjet := (hlocal z ⟨hW, hdom⟩).2 w
  have hvalue : g.value r = fun _ => (0 : ℂ) := by
    calc
      g.value r = (zeroLifted (FlagLift F) (n + k)).value
          (cast (congrArg LiftedFunction.Representative hraw) r) :=
        familyGrowth_liftedValue_eq_of_eq hraw r
      _ = fun _ => (0 : ℂ) := rfl
  calc
    (E.raw sign label).jet w z = complexIndependentJet w (g.value r) (T.input z) := by
      simpa [g] using hjet
    _ = 0 := by
      rw [hvalue]
      exact congrFun (familyGrowth_complexIndependentJet_const_zero w) (T.input z)

/-- Label growth of the jet of a charge chart on every controlled family with chart background evaluations, at a constant
depending only on the smaller request. Source: `08-mixed.tex:1226–1423`; `07-regular.tex:528–533,568–600`.
The finite growth constant counts both labels and designated uses, whose
representatives are given on the family's common interval.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304`. -/
theorem MixedChargeChart.familyLabelGrowth (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (L : PacketRequest m n k b) :
    ∃ g : ℝ, 0 ≤ g ∧ ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
      (Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)),
      (∀ i, ChartBackgroundEvaluation (X.jet array) X.nodes_pos (Ev i)) →
      L.GrowthDemandRefines R → PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L g := by
  classical
  obtain ⟨Acent, Ccent, hCcent, hcentralGrowth⟩ :=
    familyGrowth_centralGrowthEstimate X array L
  let prefixA : ℝ := (Hilbert16.OwningSymbols.tailGrowthLabels L).sum (fun p => (familyGrowth_prefixData X array L p).1)
  let prefixB : ℝ := (Hilbert16.OwningSymbols.tailGrowthLabels L).sum (fun p => (familyGrowth_prefixData X array L p).2.1)
  let prefixC : ℝ := (Hilbert16.OwningSymbols.tailGrowthLabels L).sum (fun p => (familyGrowth_prefixData X array L p).2.2)
  have hprefixA : 0 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X array L p).1
  have hprefixB : 0 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X array L p).2.1
  have hprefixC : 0 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.sum_nonneg fun p hp => (familyGrowth_prefixData_nonneg X array L p).2.2
  have hprefixA_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X array L p).1 ≤ prefixA := by
    dsimp [prefixA]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X array L q).1)
      (fun q hq => (familyGrowth_prefixData_nonneg X array L q).1) hp
  have hprefixB_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X array L p).2.1 ≤ prefixB := by
    dsimp [prefixB]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X array L q).2.1)
      (fun q hq => (familyGrowth_prefixData_nonneg X array L q).2.1) hp
  have hprefixC_le (p : Bool × PacketLabel m) (hp : p ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L)) :
      (familyGrowth_prefixData X array L p).2.2 ≤ prefixC := by
    dsimp [prefixC]
    exact Finset.single_le_sum (f := fun q => (familyGrowth_prefixData X array L q).2.2)
      (fun q hq => (familyGrowth_prefixData_nonneg X array L q).2.2) hp
  have hballBase : Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) ⊆ X.baseExtension.domain := by
    intro z hz
    have hz4 : z ∈ Metric.ball (fun j => (b j : ℂ)) (4 * X.radius) :=
      Metric.ball_subset_ball (by linarith [X.radius_pos]) hz
    have hdata := X.ball_inside hz4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hdata
    exact hdata.1.1.1
  obtain ⟨Mbg, hMbg⟩ := exists_background_jets_bound X.baseExtension X.radius_pos
    hballBase L.derivatives
  let Mbg₁ : ℝ := max 1 Mbg
  have hMbg₁ : 1 ≤ Mbg₁ := le_max_left _ _
  let Abg : ℝ := Real.log Mbg₁
  have hAbg : 0 ≤ Abg := by
    dsimp [Abg]
    exact Real.log_nonneg hMbg₁
  let Aall : ℝ := |Acent| + prefixA + Abg
  let Call : ℝ := Ccent + prefixC
  let Ball : ℝ := prefixB
  have hAall : 0 ≤ Aall := by dsimp [Aall]; positivity
  have hCall : 0 ≤ Call := by dsimp [Call]; positivity
  have hBall : 0 ≤ Ball := by dsimp [Ball]; exact hprefixB
  let Kabs : ℝ := |Aall| + |Call|
  let g : ℝ := Ball + Kabs
  have hKabs : 0 ≤ Kabs := by dsimp [Kabs]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  refine ⟨g, hg, ?_⟩
  intro R ι Tf Ev hEv hL covered
  obtain ⟨T₀, hT₀, hAbsorb⟩ :=
    familyGrowth_exists_log_absorb Aall Call Tf.commonBound Tf.commonBound_positive
  let last : Fin m := ⟨m - 1, by have hm := X.nodes_pos; omega⟩
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (Tf.geometry_error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let H : RateThreshold m := ⟨
    ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
      [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0⟩
  have hHexpressions : ∀ e ∈ H.comparisons,
      ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
      [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0 at he
    rcases List.mem_append.mp he with hleft | hgap
    · rcases List.mem_append.mp hleft with hlogs | hlast
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hlogs
        obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
      · simp only [List.mem_singleton] at hlast
        subst e
        obtain ⟨t, ht, hte⟩ := Tf.logarithm_comparisons last
        exact ⟨t, ht, hte.symm⟩
    · obtain ⟨j, l, hjl, heq⟩ := mem_allGapComparisons.mp hgap
      subst e
      obtain ⟨t, ht, hte⟩ := Tf.gap_comparisons j l hjl
      exact ⟨t, ht, hte.symm⟩
  have hlogMem (j : Fin m) : (.logarithm j, T₀) ∈ H.comparisons := by
    change (.logarithm j, T₀) ∈
      ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hlastMem : (.logarithm last, Real.exp U) ∈ H.comparisons := by
    change (.logarithm last, Real.exp U) ∈
      ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hgapMem {j l : Fin m} (hjl : j < l) :
      (gapExpression j l, 0) ∈ H.comparisons := by
    change (gapExpression j l, 0) ∈
      ((List.finRange m).map (fun j => (.logarithm j, T₀)) ++
        [(.logarithm last, Real.exp U)]) ++ allGapComparisons m 0
    apply List.mem_append_right
    exact mem_allGapComparisons.mpr ⟨j, l, hjl, rfl⟩
  have hreadyFacts (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      T₀ ≤ (Tf.test i).path.referenceLog j z.re ∧
      (Tf.test i).geometry.error.value z.re ≤ 1 ∧
      ∀ l, j ≤ l → (Tf.test i).path.referenceLog l z.re ≤
        (Tf.test i).path.referenceLog j z.re := by
    let T' := Tf.test i
    have hLj : T₀ ≤ T'.path.referenceLog j z.re :=
      hready (.logarithm j, T₀) (hlogMem j)
    have hroom : z ∈ (T'.geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hroomData : (T'.geometry.room sign j).start < z.re ∧
        (T'.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (T'.geometry.room sign j).upper z.re := by
      simpa [BandRoom.domain] using hroom
    have hlastEq : T'.path.smallestNode = last := by
      apply Fin.ext
      have hs := T'.path.smallest_last
      simp [last]
      omega
    have hlast : Real.exp U ≤ T'.path.referenceLog last z.re :=
      hready (.logarithm last, Real.exp U) hlastMem
    have hpathStart : T'.path.start < z.re := by
      have hstart := hroomData.1
      rw [T'.geometry.common_start] at hstart
      exact lt_of_le_of_lt T'.geometry.path_start hstart
    have hzU : U ≤ z.re := by
      rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hlast
      exact hlast
    have herr : T'.geometry.error.value z.re ≤ 1 := by
      exact (Tf.geometry_error_bound i z.re (T'.cut_le_re_of_mem_room hroom)).trans (hU z.re hzU).le
    have hgap : ∀ l, j ≤ l → T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by
      intro l hjl
      by_cases heq : j = l
      · subst l
        rfl
      · have hjl' : j < l := lt_of_le_of_ne hjl heq
        have h := hready (gapExpression j l, 0) (hgapMem hjl')
        change 0 ≤ (gapExpression j l).eval T'.path z.re at h
        simp [gapExpression, RateExpression.eval] at h
        linarith
    exact ⟨hLj, herr, hgap⟩
  have hScaleAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      0 ≤ (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨_, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have h := familyGrowth_scaleBounds X array Tf Ev i sign j z hz herr hgap j le_rfl
    exact le_trans (abs_nonneg _) h.2
  have hAbsorbAt (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re ≤
        Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    obtain ⟨hLj, _, _⟩ := hreadyFacts i sign j z hz hready
    have hbuffer := familyGrowth_inwardFloor Tf i sign j z hz
    have hAbs := hAbsorb ((Tf.test i).path.referenceLog j z.re)
      (Real.exp ((Tf.test i).path.referenceLog j z.re) /
        (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
          ((Tf.test i).geometry.sidePower + 1)))
      (Tf.test i).geometry.sidePower hLj (Tf.test i).geometry.sidePower_upper le_rfl
    calc
      _ ≤ (|Aall| + |Call|) *
          (Real.exp ((Tf.test i).path.referenceLog j z.re) /
            (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
              ((Tf.test i).geometry.sidePower + 1))) := hAbs
      _ = Kabs * (Real.exp ((Tf.test i).path.referenceLog j z.re) /
          (Tf.commonBound * Real.rpow ((Tf.test i).path.referenceLog j z.re)
            ((Tf.test i).geometry.sidePower + 1))) := rfl
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_left hbuffer hKabs
  have hTotalAffine (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((Tf.test i).geometry.room sign j).belowSide)
      (hready : H.Ready (Tf.test i).path z.re) :
      Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    have hAbs := hAbsorbAt i sign j z hz hready
    calc
      _ ≤ Kabs * (((Tf.test i).geometry.determination sign j).scale j z).re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
          add_le_add hAbs le_rfl
      _ = g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
        dsimp [g, Ball]
        ring
  have hrawBelow : ∀ i sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ (Hilbert16.OwningSymbols.tailGrowthLabels L) →
      ∀ w' ∈ L.derivatives, ∀ z, z ∈ ((Tf.test i).geometry.room sign j).belowSide →
            z ∈ (Ev i).domain sign ⟨j.castSucc, α⟩ →
      H.Ready (Tf.test i).path z.re →
      logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
        g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α hlabel w' hw z hz sampleMem hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    rcases X.label_cover array sign j α with hcentral | hprefix | habsent
    · have hcentralLog := hcentralGrowth R ι Tf Ev hEv hL i sign j α
        hlabel hcentral w' hw z hz sampleMem herr hgap
      have hcentralAffine : Acent + Ccent * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re := by
        have hCle : Ccent ≤ Call := by dsimp [Call]; linarith [hprefixC]
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re :=
          (le_trans (le_trans zero_le_one hT₀) hLj)
        have hCterm := mul_le_mul_of_nonneg_right hCle huNonneg
        dsimp [Aall]
        linarith [le_abs_self Acent, hCterm, hprefixA, hAbg]
      have hstrong : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re := by
        exact hcentralLog.trans hcentralAffine
      have hweak : logPlusNorm (((Ev i).raw sign ⟨j.castSucc, α⟩).jet w' z) ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
        hstrong.trans (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
      exact hweak.trans (hTotalAffine i sign j z hz hready)
    · by_cases hν : 0 ≤ mixedLeadCharge A α
      · let p : Bool × PacketLabel m := (sign, ⟨j.castSucc, α⟩)
        have hdataEq : familyGrowth_prefixData X array L p =
            familyGrowth_prefixConstants X array L j α hprefix.2.2 hν := by
          simpa [p] using familyGrowth_prefixData_eq X array L hprefix hν
        have hprefBound := (familyGrowth_prefixConstants_spec X array L j α
          hprefix.2.2 hν).2.2.2 R ι Tf Ev hL i sign hlabel hprefix w' hw z hz sampleMem herr hgap
        rw [← hdataEq] at hprefBound
        have hpreA := hprefixA_le p hlabel
        have hpreB := hprefixB_le p hlabel
        have hpreC := hprefixC_le p hlabel
        have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith
        have hpreAffine : (familyGrowth_prefixData X array L p).1 +
            (familyGrowth_prefixData X array L p).2.1 *
              (((Tf.test i).geometry.determination sign j).scale j z).re +
            (familyGrowth_prefixData X array L p).2.2 * (Tf.test i).path.referenceLog j z.re ≤
          Aall + Call * (Tf.test i).path.referenceLog j z.re +
            Ball * (((Tf.test i).geometry.determination sign j).scale j z).re := by
          have hBterm := mul_le_mul_of_nonneg_right hpreB hscaleNonneg
          have hCterm := mul_le_mul_of_nonneg_right hpreC huNonneg
          dsimp [Aall, Call, Ball]
          nlinarith [abs_nonneg Acent, hpreA, hpreB, hpreC, hBterm, hCterm,
            hprefixA, hprefixB, hprefixC, hAbg, hCcent]
        exact hprefBound.trans (hpreAffine.trans (hTotalAffine i sign j z hz hready))
      · have hprefixId := familyGrowth_prefixRawJet_eq X array (Ev i) sampleMem hprefix hbelowDom
        have hzero := hprefixId.2 hν w'
        rw [hzero]
        simp only [logPlusNorm, norm_zero, max_eq_left (zero_le_one), Real.log_one]
        exact mul_nonneg hg hscaleNonneg
    · have habsentR : X.LabelAbsent array sign j α := habsent
      have hzero := familyGrowth_absentRawJet_zero X array (Ev i) sampleMem habsentR
        hbelowDom w'
      rw [hzero]
      simp only [logPlusNorm, norm_zero, max_eq_left (zero_le_one), Real.log_one]
      exact mul_nonneg hg hscaleNonneg
  have hbackgroundBelow : ∀ i sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l →
      ∀ w' ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test i).geometry.room sign j).belowSide →
        H.Ready (Tf.test i).path z.re →
        logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
          g * (((Tf.test i).geometry.determination sign j).scale j z).re := by
    intro i sign j α l hreq w' hw z hz hready
    obtain ⟨hLj, herr, hgap⟩ := hreadyFacts i sign j z hz hready
    have hscaleNonneg := hScaleAt i sign j z hz hready
    have hbelowDom : z ∈ ((Tf.test i).geometry.room sign j).domain :=
      BandRoom.belowSide_subset_domain _ hz
    have hpre : z ∈ chartPreimage (Tf.test i) X.extension.domain := (hEv i).1 sign j hbelowDom
    have hbgNorm := familyGrowth_backgroundJetBound X array (Ev i) (hEv i) l sign
      ⟨j.castSucc, α⟩ w' z hpre Mbg (fun x hx => hMbg l w' hw x hx)
    have hbgLog : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤ Abg := by
      have hmax : max 1 ‖((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z‖ ≤ Mbg₁ :=
        max_le hMbg₁ hbgNorm
      unfold logPlusNorm Abg
      exact Real.log_le_log (by positivity) hmax
    have huNonneg : 0 ≤ (Tf.test i).path.referenceLog j z.re := by linarith [hLj, hT₀]
    have hbgAffine : Abg ≤ Aall + Call * (Tf.test i).path.referenceLog j z.re := by
      dsimp [Aall, Call]
      have hCterm : 0 ≤ Call * (Tf.test i).path.referenceLog j z.re :=
        mul_nonneg hCall huNonneg
      linarith [hAbg, abs_nonneg Acent, hprefixA]
    have hbgWeak : logPlusNorm (((Ev i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w' z) ≤
        Aall + Call * (Tf.test i).path.referenceLog j z.re +
          Ball * (((Tf.test i).geometry.determination sign j).scale j z).re :=
      (hbgLog.trans hbgAffine).trans
        (le_add_of_nonneg_right (mul_nonneg hBall hscaleNonneg))
    exact hbgWeak.trans (hTotalAffine i sign j z hz hready)
  obtain ⟨U, hU, ready, sampleDomain⟩ := covered.growthWindow H hHexpressions
  refine ⟨U, hU, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α w' hw z hz
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels hz.2.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z hz
    have hbelow := hrawBelow i sign j α hlabel w' hw z hz.1.1 sampleMem (ready i _ hz.1.2)
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α w' hw z hz demand
    have hlabel := Hilbert16.OwningSymbols.mem_tailGrowthLabels demand.requestedMainLabel
    have sampleMem := sampleDomain ⟨w', hw⟩ i sign j α z
      ⟨⟨BandRoom.fringe_subset_belowSide _ hz.1, hz.2⟩, demand⟩
    have hbelow := hrawBelow i sign j α hlabel w' hw z
      (BandRoom.fringe_subset_belowSide _ hz.1) sampleMem (ready i _ hz.2)
    exact hbelow
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    have hbelow := hbackgroundBelow i sign j α l hreq w' hw z hz hready
    exact hbelow.trans (le_add_of_nonneg_right
      (mul_nonneg hg (familyGrowth_enteringExceptional_nonneg (Tf.test i).path j)))
  · intro i sign j α l hreq w' hw z hz hwindow _
    have hready := ready i _ hwindow
    exact hbackgroundBelow i sign j α l hreq w' hw z
      (BandRoom.fringe_subset_belowSide _ hz) hready

end Hilbert16.MixedLayers
