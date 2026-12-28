import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartCoveredCases
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.Retest.FormalArray
/-! # Coverage of a charge chart on every request -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A function holomorphic on a set that contains a ball of radius `2 ρ` is bounded on the concentric
ball of radius `3/2 ρ`. -/
private theorem coverageChart_bound_on_ball {N : ℕ} {f : ComplexSpace N → ℂ}
    {U : Set (ComplexSpace N)} (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace N} {ρ : ℝ}
    (hρ : 0 < ρ) (hU : Metric.ball c (2 * ρ) ⊆ U) :
    ∃ K : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * ρ), ‖f w‖ ≤ K := by
  have hsub : Metric.closedBall c (3 / 2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨K, hK⟩ := (isCompact_closedBall c (3 / 2 * ρ)).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨K, fun w hw => hK w (Metric.ball_subset_closedBall hw)⟩

/-- The factors of the presentations of a charge are bounded on the box of the chart ball. -/
private theorem coverageChart_factor_bound (X : MixedChargeChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖(X.pres ν hν).factor t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆
      (X.pres ν hν).ordinaryDomain := by
    rw [X.pres_ordinary, show 2 * (2 * X.radius) = 4 * X.radius by ring]
    exact X.ball_inside
  choose Kt hKt using fun t : Fin (X.pres ν hν).count =>
    coverageChart_bound_on_ball ((X.pres ν hν).factor_analytic t) (by linarith [X.radius_pos]) h4
  refine ⟨∑ t, |Kt t|, fun w hw t => ?_⟩
  refine (hKt t w (Metric.ball_subset_ball (by linarith [X.radius_pos]) hw)).trans
    ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

/-- The request `R` with ordinary room `O` and side weight floor at least `w`. -/
private def coverageChartRequest {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b)
    (O : OrdinaryRoom n b) (w : ℝ) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := max R.minimumSideWeight w
    minimumSideWeight_positive := lt_of_lt_of_le R.minimumSideWeight_positive (le_max_left _ _)
    ordinary := O }

/-- A test of `R` whose ordinary values on its rooms lie in `O.larger` and whose side weight is at
least `w`, read as a test of `coverageChartRequest R O w`. The path, the ordinary test and the
geometry are unchanged. -/
private def coverageChartTest {m k : ℕ} {F : FlagSignature m k} {n : ℕ} {b : Space n}
    {R : PacketRequest m n k b} (O : OrdinaryRoom n b) (w : ℝ) (T : PacketTest F n b R)
    (hO : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger)
    (hw : w ≤ T.geometry.sideWeight) :
    PacketTest F n b (coverageChartRequest R O w) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := max_le T.side_weight_guard hw
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz _ => ⟨(T.room_ordinary_range hz).1, hO sign j z hz⟩
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := T.geometry_backstep

/- Proof sketch. Choose `B := X.boxRoom` and the finite set `L₀` consisting of the labels and
use-labels of the outer request `R₀`. Set the side floor to
`2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l`. For a fitting ordinary room `O` with
`O.larger ⊆ B` and a controlled family whose ordinary values lie in `O.larger`, use
`coverageChartRequest` with that room and side floor. The chart's `central_cover` and
`extract_small` provide common thresholds for this finite set of charges and the family controls.
Transfer each family member with `coverageChartTest`; the requested labels and uses are among
those of `R₀`. For terminal uses, `OrdinaryRoomFits` supplies membership in the actual coefficient
domain at every ordinary value in `O.larger`. The proof uses inclusion in the chart box directly;
it does not require `O.larger` to lie in the inner planning room.
Source: `08-mixed.tex:100–208`; `04-calculus.tex:46–50,90–158`. -/
/-- A charge chart covers controlled families in fitting ordinary rooms inside its chart box,
with a side floor fixed by the labels and use-labels of the outer request.
Source: `08-mixed.tex:100–208`; `04-calculus.tex:46–50,90–158`. -/
theorem MixedChargeChart.coverage_chart (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) :
    ChartCoverageAll (X.jet array) X.nodes_pos := by
  -- Route: for a family whose rooms lie in `O.larger`, the request with ordinary room `O` and side
  -- weight floor `w` carries the central and presentation thresholds of the chart. `OrdinaryRoomFits`
  -- (with the empty request) puts `O.larger` in the terminal coefficient domains of the uses of `R₀`.
  -- Each test is transferred to that request by `coverageChartTest`.
  classical
  unfold ChartCoverageAll
  refine ⟨X.boxRoom, X.boxRoom_open, X.germ_mem_boxRoom, 0, fun R₀ => ?_⟩
  -- the labels named by `R₀`: its labels and the labels of its domain uses
  let L₀ : Finset (Bool × PacketLabel m) :=
    R₀.labels ∪ (R₀.domainUses.map fun u => (u.sign, u.label)).toFinset
  refine ⟨2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l, ?_⟩
  intro O hO hfit R' hlabs hdoms _hders _hjet ι Tf hrooms hpre hwT
  set w : ℝ := 2 + X.extraWeight + ∑ l ∈ L₀, X.labelWeight l with hwdef
  have hs0 : 0 ≤ ∑ l ∈ L₀, X.labelWeight l := Finset.sum_nonneg fun l _ => X.labelWeight_nonneg l
  have hx0 := X.extraWeight_nonneg
  have hlab_le : ∀ l ∈ L₀, X.labelWeight l ≤ w := by
    intro l hl
    have h : X.labelWeight l ≤ ∑ l' ∈ L₀, X.labelWeight l' :=
      Finset.single_le_sum (fun l' _ => X.labelWeight_nonneg l') hl
    rw [hwdef]
    linarith
  have hw2 : 2 + X.extraWeight ≤ w := by
    rw [hwdef]
    linarith
  have hboxBall : ∀ x ∈ X.boxRoom, x ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) :=
    fun x hx => Metric.ball_subset_ball (by linarith [X.radius_pos]) (X.boxRoom_sub hx).1.2
  -- the request of the family: ordinary room `O` and side weight floor `w`
  set R'' := coverageChartRequest R' O w with hR''
  have hmin : 2 + X.extraWeight ≤ R''.minimumSideWeight := le_trans hw2 (le_max_right _ _)
  obtain ⟨Hc, hHc, hHcov⟩ := X.central_cover R'' hmin Tf.commonBound
    (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error
  -- presentation thresholds, one for each label of `L₀`
  have hpresAll : ∀ l : Bool × PacketLabel m, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (hν : 0 ≤ mixedLeadCharge A l.2.2), l ∈ L₀ → ∀ T : PacketTest F n b R'',
        ChartTestRooms X.extension T → T.geometry.constant ≤ Tf.commonBound →
        T.geometry.bufferPower ≤ max Tf.bufferBound Tf.polylogBound →
        T.geometry.polylogPower ≤ max Tf.bufferBound Tf.polylogBound →
        (∀ u, T.geometry.error.value u ≤ Tf.geometry_error.value u) →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re →
          T.input z ∈ (X.rawPres (mixedLeadCharge A l.2.2) hν).extractDomain j.val := by
    intro l
    by_cases hν : 0 ≤ mixedLeadCharge A l.2.2
    · by_cases hL : l ∈ L₀
      · have hsw : (X.pres _ hν).sideWeight ≤ R''.minimumSideWeight := by
          have h2 : X.labelWeight l = (X.pres _ hν).sideWeight := by
            simp only [MixedChargeChart.labelWeight, dif_pos hν]
          rw [← h2]
          exact (hlab_le l hL).trans (le_max_right _ _)
        obtain ⟨δ, hδ, hdom⟩ := X.extract_small _ hν
        obtain ⟨K₁, hK₁⟩ := coverageChart_factor_bound X _ hν
        obtain ⟨H, hHc', hH⟩ := presentation_argument_small (X.rawPres _ hν) R'' K₁
          (fun T sign j z hz t => hK₁ _ (hboxBall _ (hO (T.room_ordinary_range hz).2)) t)
          (fun t h => (FlagPresentation.le_sideWeight (X.pres _ hν) t h).trans hsw)
          Tf.commonBound (max Tf.bufferBound Tf.polylogBound) Tf.geometry_error hδ
        refine ⟨H, hHc', fun hν' _ T hT hM hb hp he sign j z hz hR => ?_⟩
        have hop : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
          funext i
          simp [complexOrdinaryPart, PacketTest.input]
        refine hdom j.val _ ?_ (fun t ht => hH T hT hM hb hp he sign j z hz hR t ht)
        rw [hop]
        exact hO (T.room_ordinary_range hz).2
      · exact ⟨⟨[]⟩, fun e he => by simp at he, fun _ hL' => absurd hL' hL⟩
    · exact ⟨⟨[]⟩, fun e he => by simp at he, fun hν' => absurd hν' hν⟩
  choose Hp hHpc hHpcov using hpresAll
  -- the threshold of the family: the central one, then the presentation ones
  let H : RateThreshold m := ⟨Hc.comparisons ++ L₀.toList.flatMap fun l => (Hp l).comparisons⟩
  have hHcomp : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    change e ∈ Hc.comparisons ++ L₀.toList.flatMap (fun l => (Hp l).comparisons) at he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    · obtain ⟨l, _, he⟩ := List.mem_flatMap.mp he
      exact hHpc l e he
  have hReadyC : ∀ (P : FreePath F) (u : ℝ), H.Ready P u → Hc.Ready P u := fun P u h e he =>
    h e (List.mem_append.mpr (Or.inl he))
  have hReadyP : ∀ l ∈ L₀, ∀ (P : FreePath F) (u : ℝ), H.Ready P u → (Hp l).Ready P u :=
    fun l hl P u h e he =>
      h e (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨l, Finset.mem_toList.mpr hl, he⟩)))
  refine ⟨H, hHcomp, fun i => ?_⟩
  -- one member of the family
  let T := Tf.test i
  have hOi : ∀ (sign : Bool) (j : Fin m) (z : ℂ), z ∈ (T.geometry.room sign j).domain →
      T.ordinary.value z ∈ O.larger :=
    fun sign j z hz => (hpre i sign j hz).2
  let T'' := coverageChartTest O w T hOi (hwT i)
  have hT''rooms : ChartTestRooms X.extension T'' := hrooms i
  have hM : T''.geometry.constant ≤ Tf.commonBound := Tf.geometry_bound i
  have hb : T''.geometry.bufferPower ≤ max Tf.bufferBound Tf.polylogBound :=
    (Tf.buffer_bound i).trans (le_max_left _ _)
  have hp : T''.geometry.polylogPower ≤ max Tf.bufferBound Tf.polylogBound :=
    (Tf.polylog_bound i).trans (le_max_right _ _)
  have he : ∀ u, T''.errorFromStart.geometry.error.value u ≤ Tf.geometry_error.value u :=
    Tf.errorFromStart_error_le i
  have hcen : ∀ (sign : Bool) (j : Fin m) (z : ℂ), j.val ≤ (mixedLeadNode A).val →
      z ∈ (T.geometry.room sign j).domain → Hc.Ready T.path z.re →
      T.input z ∈ mixedCentralDomain X.passage X.data :=
    fun sign j z hj hz hr => hHcov T''.errorFromStart (fun s j' z' hz' => hO (hOi s j' z' hz')) hT''rooms hM hb hp he
      sign j z hj hz hr
  -- the coefficient domains of the terminal uses
  have coveredRaw {sgn : Bool} {α : PacketLabel m}
      {g : LiftedFunction (FlagLift F) (n + k)} {lift : FlagLift F}
      {x : ComplexSpace (n + k)}
      (hraw : (X.jet array).raw sgn α = g)
      (hr : RepresentativeAt g lift x) :
      ∃ r, ((X.jet array).raw sgn α).tag r = lift ∧
        x ∈ ((X.jet array).raw sgn α).domain r := by
    let rr := hr.cast hraw.symm
    exact ⟨rr.representative, rr.same_lift, rr.contains⟩
  apply ChartCovered.of_requests
  · intro sign j α z hlabel hz hwin _
    have hready := hwin.2
    let β : PacketLabel m := ⟨j.castSucc, α⟩
    let l : Bool × PacketLabel m := (sign, β)
    have hl : l ∈ L₀ := by
      rcases hlabel with hlabel | ⟨u, hu, _, hsign, hlabel, _⟩
      · exact Finset.mem_union_left _ (hlabs hlabel)
      · refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hdoms u hu, ?_⟩))
        exact Prod.ext hsign hlabel
    have hroot : β.1 = 0 → j.val = 0 := by
      intro h
      have hv : β.1.val = 0 := congrArg Fin.val h
      simpa [β] using hv
    have hterminal : β.1 ≠ Fin.last m := by
      intro h
      have hv : j.val = m := by
        have hv' : β.1.val = (Fin.last m).val := congrArg Fin.val h
        simpa [β] using hv'
      have hjm : j.val < m := j.isLt
      omega
    by_cases hβroot : β.1 = 0
    · have hj0 : j.val = 0 := hroot hβroot
      have hjlead : j.val ≤ (mixedLeadNode A).val := by omega
      have hdom := hcen sign j z hjlead hz (hReadyC _ _ hready)
      have hraw : (X.jet array).raw sign β = mixedCentral X.passage X.data word := by
        change mixedRaw (mixedCentral X.passage X.data word)
          (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
            mixedCentral X.passage X.data word
        simp only [mixedRaw, if_pos hβroot]
      have hrep : RepresentativeAt (mixedCentral X.passage X.data word)
          (flagBandLift T.path j) (T.input z) := by
        refine ⟨flagBandLift T.path j, ?_, rfl⟩
        simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hdom
      exact coveredRaw hraw hrep
    · have hβnotZero : j.castSucc ≠ 0 := by
        intro h
        apply hβroot
        simpa [β] using h
      have hβnotRoot : β.1 ≠ 0 := by simpa [β] using hβnotZero
      by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign β
      · have hraw : (X.jet array).raw sign β = zeroLifted (FlagLift F) (n + k) := by
          change mixedRaw (mixedCentral X.passage X.data word)
            (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
              zeroLifted (FlagLift F) (n + k)
          simp only [mixedRaw, if_neg hβnotRoot, if_pos habsent]
        have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
            (flagBandLift T.path j) (T.input z) := by
          exact ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
        exact coveredRaw hraw hrep
      · by_cases hjlead : j.val ≤ (mixedLeadNode A).val
        · have hdom := hcen sign j z hjlead hz (hReadyC _ _ hready)
          have hrawPrefix : (X.jet array).raw sign β = X.prefixRaw sign β := by
            change mixedRaw (mixedCentral X.passage X.data word)
              (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                X.prefixRaw sign β
            simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
          have hprefix : X.prefixRaw sign β = mixedCentral X.passage X.data word := by
            have hjlead' : β.1.val ≤ (mixedLeadNode A).val := by simpa [β] using hjlead
            simp only [MixedChargeChart.prefixRaw, if_pos hjlead']
          have hraw := hrawPrefix.trans hprefix
          have hrep : RepresentativeAt (mixedCentral X.passage X.data word)
              (flagBandLift T.path j) (T.input z) := by
            refine ⟨flagBandLift T.path j, ?_, rfl⟩
            simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hdom
          exact coveredRaw hraw hrep
        · have hjlate : (mixedLeadNode A).val < j.val := by omega
          by_cases hν : 0 ≤ mixedLeadCharge A β.2
          · have hdom : T.input z ∈ (X.rawPres (mixedLeadCharge A β.2) hν).extractDomain j.val :=
              hHpcov l hν hl T''.errorFromStart hT''rooms hM hb hp he sign j z hz (hReadyP l hl T.path z.re hready)
            have hraw : (X.jet array).raw sign β = X.prefixRaw sign β := by
              change mixedRaw (mixedCentral X.passage X.data word)
                (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                  X.prefixRaw sign β
              simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
            have hprefix : X.prefixRaw sign β =
                ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).extractDomain j.val)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).extract j.val j.isLt.le β.2)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).isOpen_extractDomain j.val)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).analyticOnNhd_extract j.val j.isLt.le β.2) := by
              have hjnotlead : ¬ β.1.val ≤ (mixedLeadNode A).val := by
                simpa [β] using (not_le_of_gt hjlate)
              simp only [MixedChargeChart.prefixRaw, if_neg hjnotlead, dif_pos hν]
              simp [β]
            have hrep : RepresentativeAt
                (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).extractDomain j.val)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).extract j.val j.isLt.le β.2)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).isOpen_extractDomain j.val)
                  ((X.rawPres (mixedLeadCharge A β.2) hν).analyticOnNhd_extract j.val j.isLt.le β.2))
                (flagBandLift T.path j) (T.input z) := by
              refine ⟨flagBandLift T.path j, ?_, rfl⟩
              simpa [l, ExactZeroCharts.holomorphicLiftedFunction] using hdom
            exact coveredRaw hraw (hrep.cast hprefix.symm)
          · have hraw : (X.jet array).raw sign β = X.prefixRaw sign β := by
              change mixedRaw (mixedCentral X.passage X.data word)
                (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign β =
                  X.prefixRaw sign β
              simp only [mixedRaw, if_neg hβnotRoot, if_neg habsent, dif_neg hterminal]
            have hprefix : X.prefixRaw sign β = zeroLifted (FlagLift F) (n + k) := by
              have hjnotlead : ¬ β.1.val ≤ (mixedLeadNode A).val := by
                simpa [β] using (not_le_of_gt hjlate)
              simp only [MixedChargeChart.prefixRaw, if_neg hjnotlead, dif_neg hν]
            have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
                (flagBandLift T.path j) (T.input z) :=
              ⟨flagBandLift T.path j, Set.mem_univ _, rfl⟩
            exact coveredRaw hraw (hrep.cast hprefix.symm)
  · intro u hu hterminal z hz hwin _ _ _
    have hready := hwin.2
    have hroot : u.label.1 ≠ 0 := by
      intro hzero
      have hv : u.label.1.val = 0 := congrArg Fin.val hzero
      have hlast : u.label.1.val = m := by simpa using congrArg Fin.val hterminal
      have hm : 0 < m := X.nodes_pos
      omega
    have hordinary : T.ordinary.value z ∈ O.larger := hOi u.sign u.owner z hz
    have hnot : u ∉ (PacketRequest.empty (m := m) (k := k) O).domainUses := by
      simp [PacketRequest.empty]
    have hNew : PacketRequest.NewLabel ((X.jet array).toCore X.nodes_pos)
        (PacketRequest.empty (m := m) (k := k) O)
        { R₀ with ordinaryDomainRequirements := [] } u.sign u.label := by
      unfold PacketRequest.NewLabel
      exact Or.inr (Or.inl ⟨u, hdoms u hu, hnot, rfl, rfl⟩)
    have hcl := hfit.1 u.sign u.label hterminal hNew
    have hcoeff : T.ordinary.value z ∈
        ((X.jet array).toPacketAtlas.coefficient u.sign (leafExponent u.label hterminal)).domain :=
      hcl (subset_closure hordinary)
    have hordinaryPart : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input]
    by_cases habsent : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) u.sign u.label
    · have hraw : (X.jet array).raw u.sign u.label = zeroLifted (FlagLift F) (n + k) := by
        change mixedRaw (mixedCentral X.passage X.data word)
          (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw u.sign u.label =
            zeroLifted (FlagLift F) (n + k)
        simp only [mixedRaw, if_neg hroot, if_pos habsent]
      have hrep : RepresentativeAt (zeroLifted (FlagLift F) (n + k))
          (some T.path) (T.input z) := ⟨some T.path, Set.mem_univ _, rfl⟩
      exact coveredRaw hraw hrep
    · have hraw : (X.jet array).raw u.sign u.label =
          ordinaryCoefficientLift
            (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
              (exponentOfCoordinates m (leafExponent u.label hterminal))))
            (FlagLift F) := by
        change mixedRaw (mixedCentral X.passage X.data word)
          (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw u.sign u.label =
            ordinaryCoefficientLift
              (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
                (exponentOfCoordinates m (leafExponent u.label hterminal))))
              (FlagLift F)
        simp only [mixedRaw, if_neg hroot, if_neg habsent, dif_pos hterminal]
      have hrep : RepresentativeAt
          (ordinaryCoefficientLift
            (flagCoefficient (((supportPacketTree array X.monoid X.monoid_finite).array u.sign).coeff
              (exponentOfCoordinates m (leafExponent u.label hterminal))))
            (FlagLift F)) (some T.path) (T.input z) := by
        refine ⟨some T.path, ?_, rfl⟩
        simpa [ordinaryCoefficientLift, ExactZeroCharts.holomorphicLiftedFunction,
          hordinaryPart, MixedChargeChart.jet] using hcoeff
      exact coveredRaw hraw hrep


end Hilbert16.MixedLayers
