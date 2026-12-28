import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Scalar
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.PlanRoom
/-! # Common far-fringe thresholds for final transitions -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem fringe_threshold (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (Rneed epsErr Acoeff ccoeff : ℝ)
    (hRneed0 : 0 ≤ Rneed) (heps : 0 < epsErr) :
    ∃ (Kabs : ℝ) (H₀ : RateThreshold m), 0 ≤ Kabs ∧
      (∀ e ∈ H₀.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H₀.Ready (T.test i).path z.re →
        let T' := T.test i
        let Lj := T'.path.referenceLog t.band z.re
        let Rej := ((T'.geometry.determination t.sign t.band).scale t.band z).re
        complexOrdinaryPart (T'.input z) ∈ X.planRoom array
          (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working ∧
        (∀ l, flagScales X.baseExtension (T'.input z) l =
          (T'.geometry.determination t.sign t.band).scale l z) ∧
        (∀ l, t.band ≤ l → ‖(T'.geometry.determination t.sign t.band).scale l z‖ ≤
          Real.exp (Lj + 1)) ∧
        (∀ l, t.band ≤ l → Rneed ≤ ((T'.geometry.determination t.sign t.band).scale l z).re) ∧
        T'.geometry.error.value z.re ≤ epsErr ∧
        Real.exp (Acoeff + ccoeff * Lj) ≤ Kabs * Real.exp ((3 / 4) * Rej) := by
  classical
  let W0 := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working
  obtain ⟨Tabs, Kabs, hTabs, hKabs, habsorb⟩ :=
    exists_exp_over_buffer Acoeff ccoeff T.commonBound (3 / 4)
      T.commonBound_positive (by norm_num)
  obtain ⟨Tre, hTre, hdivPow⟩ := sameStage_exists_exp_div_pow T.bufferBound Rneed
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds (lt_min heps zero_lt_one)))
  have hm : 0 < m := X.nodes_pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let T₀ : ℝ := max Tre (max Tabs 1)
  have hT₀Tre : Tre ≤ T₀ := le_max_left _ _
  have hT₀Tabs : Tabs ≤ T₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₀1 : (1 : ℝ) ≤ T₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let H₀ : RateThreshold m := ⟨
    (T.threshold.comparisons.map (fun e => (e.1, max e.2 0)) ++
      (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
      [(.logarithm last, Real.exp U)]⟩
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    change e ∈ (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
      (List.finRange m).map (fun q => (.logarithm q, T₀))) ++
      [(.logarithm last, Real.exp U)] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨q, hq, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons q
        exact ⟨r, hr, hre.symm⟩
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons last
      exact ⟨r, hr, hre.symm⟩
  refine ⟨Kabs, H₀, hKabs, hH₀, ?_⟩
  intro i z hz hready
  let T' := T.test i
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room t.sign t.band).domain := hz.1
  let x0 : ComplexSpace (n + k) := T'.input z
  have hOrd : complexOrdinaryPart x0 = T'.ordinary.value z := by
    funext q
    simp [x0, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hplan : T'.ordinary.value z ∈ X.planRoom array W0 :=
    fitPlanRoom_inside (w := X.sideWeight W0)
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest
      (X.planRoom array W0) (X.isOpen_planRoom array W0) (X.germ_mem_planRoom array W0)
      ((T'.room_ordinary_range hzRoom).2)
  have hbox : complexOrdinaryPart x0 ∈ X.boxRoom := by
    rw [hOrd]
    exact hplan.1
  have hbg : ∀ l, (geom.determination t.sign t.band).background z l =
      X.extension.background (T'.ordinary.value z) l :=
    fun l => chartBackground_of_evaluation (X.jet array) X.nodes_pos (E' i)
      t.sign t.band z hzRoom l
  have hscaleEq : ∀ l, flagScales X.baseExtension x0 l =
      (geom.determination t.sign t.band).scale l z := by
    intro l
    change flagScales X.extension x0 l = _
    exact flagScales_input_eq_scale X.extension T' hzRoom hbg l
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [geom.common_start] at hzstart
    exact lt_of_le_of_lt geom.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U ≤ T'.path.referenceLog last z.re := by
    have hmem0 : (RateExpression.logarithm last, Real.exp U) ∈ H₀.comparisons := by
      change (RateExpression.logarithm last, Real.exp U) ∈
        (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
          (List.finRange m).map (fun q => (RateExpression.logarithm q, T₀))) ++
          [(RateExpression.logarithm last, Real.exp U)]
      apply List.mem_append_right
      simp
    have h := hready (RateExpression.logarithm last, Real.exp U) hmem0
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    exact h
  have hzU : U ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr0 : geom.error.value z.re < min epsErr 1 :=
    lt_of_le_of_lt (T.geometry_error_le_of_mem_room hzRoom) (hU z.re hzU)
  have herr : geom.error.value z.re ≤ epsErr := le_trans (le_of_lt herr0) (min_le_left _ _)
  have herr1 : geom.error.value z.re ≤ 1 := le_trans (le_of_lt herr0) (min_le_right _ _)
  have hLog : ∀ q : Fin m, T₀ ≤ T'.path.referenceLog q z.re := by
    intro q
    have hmem0 : (RateExpression.logarithm q, T₀) ∈ H₀.comparisons := by
      change (RateExpression.logarithm q, T₀) ∈
        (T.threshold.comparisons.map (fun r => (r.1, max r.2 0)) ++
          (List.finRange m).map (fun r => (RateExpression.logarithm r, T₀))) ++
          [(RateExpression.logarithm last, Real.exp U)]
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩
    have h := hready (RateExpression.logarithm q, T₀) hmem0
    change T₀ ≤ T'.path.referenceLog q z.re at h
    exact h
  let Lj : ℝ := T'.path.referenceLog t.band z.re
  have hLj : T₀ ≤ Lj := hLog t.band
  have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hzRoom.1
  have hReGe : ∀ q : Fin m, t.band ≤ q → Rneed ≤ ((geom.determination t.sign t.band).scale q z).re := by
    intro q hq
    have hLq : Tre ≤ T'.path.referenceLog q z.re := le_trans hT₀Tre (hLog q)
    have hret := geom.retained_buffer t.sign t.band q z hq hzRoom
    have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound i
    have hden : (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower ≤
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith [hLog q, hT₀1]) hbuf
    have hdiv : Real.exp (T'.path.referenceLog q z.re) /
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound ≤
        T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower := by
      rw [FreePath.scale]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (pow_pos (by linarith [hLog q, hT₀1]) _) hden
    have hpow := hdivPow (T'.path.referenceLog q z.re) hLq
    exact le_trans hpow (hdiv.trans hret)
  let Rej : ℝ := ((geom.determination t.sign t.band).scale t.band z).re
  have hRej : Rneed ≤ Rej := hReGe t.band le_rfl
  have hRej0 : 0 ≤ Rej := le_trans hRneed0 hRej
  have hscales : ∀ l, t.band ≤ l → ‖(geom.determination t.sign t.band).scale l z‖ ≤
      Real.exp (Lj + 1) := by
    intro l hjl
    have hgap : 0 ≤ Lj - T'.path.referenceLog l z.re := by
      by_cases heq : t.band = l
      · subst heq
        simp [Lj]
      · have hlt : t.band < l := lt_of_le_of_ne hjl heq
        obtain ⟨e, he, heqE⟩ := T.gap_comparisons t.band l hlt
        have hmem : (e.1, max e.2 0) ∈ H₀.comparisons := by
          change (e.1, max e.2 0) ∈
            (T.threshold.comparisons.map (fun q => (q.1, max q.2 0)) ++
              (List.finRange m).map (fun q => (RateExpression.logarithm q, T₀))) ++
              [(RateExpression.logarithm last, Real.exp U)]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have h := hready (e.1, max e.2 0) hmem
        change max e.2 0 ≤ e.1.eval T'.path z.re at h
        have heval : e.1.eval T'.path z.re = Lj - T'.path.referenceLog l z.re := by
          rw [heqE]
          simp [RateExpression.eval, Lj]
          ring
        have hzero : 0 ≤ max e.2 0 := le_max_right _ _
        exact le_trans hzero (by rwa [heval] at h)
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := geom.angular_real t.sign t.band l z hjl hzRoom
    have hlogupper : ((geom.determination t.sign t.band).logarithm l z).re ≤
        T'.path.referenceLog l z.re + geom.error.value z.re := by
      linarith [(abs_le.mp hangular).2]
    linarith [hgap, herr1]
  let Splus : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin m => t.band < q),
    ((geom.determination t.sign t.band).scale q z).re
  have hSplus0 : 0 ≤ Splus := by
    exact Finset.sum_nonneg fun q hq => hRneed0.trans (hReGe q (Finset.mem_filter.mp hq).2.le)
  have habsorb : Real.exp (Acoeff + ccoeff * Lj) ≤ Kabs * Real.exp ((3 / 4) * Rej) := by
    have hG : Real.exp Lj / (T.commonBound * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
      have hbuf := geom.side_buffer t.sign t.band z hz
      have hnn : 0 ≤ geom.sideWeight * Splus := mul_nonneg geom.sideWeight_positive.le hSplus0
      have hleft : T'.path.scale t.band z.re /
          (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
        rw [FreePath.scale]
        have hbuf' : geom.sideWeight * Splus +
            Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
          rw [FreePath.scale] at hbuf
          dsimp only [Splus, Lj, Rej]
          exact hbuf
        exact le_trans (le_add_of_nonneg_left hnn) hbuf'
      have hden : geom.constant * Real.rpow Lj (geom.sidePower + 1) ≤
          T.commonBound * Real.rpow Lj (geom.sidePower + 1) :=
        mul_le_mul_of_nonneg_right (T.geometry_bound i)
          (Real.rpow_nonneg (by linarith) _)
      have hdiv := div_le_div_of_nonneg_left (Real.exp_pos Lj).le
        (mul_pos geom.constant_positive
          (Real.rpow_pos_of_pos (zero_lt_one.trans hLj1) (geom.sidePower + 1))) hden
      rw [FreePath.scale] at hleft
      exact (hdiv.trans hleft)
    exact habsorb Lj Rej geom.sidePower (le_trans hT₀Tabs hLj)
      (le_trans (by norm_num : (0 : ℝ) ≤ 2) geom.sidePower_lower) geom.sidePower_upper hG
  refine ⟨?_, hscaleEq, hscales, hReGe, herr, habsorb⟩
  change complexOrdinaryPart x0 ∈ X.planRoom array W0
  rw [hOrd]
  exact hplan

end Hilbert16.MixedLayers.FinalTransitionProof
