import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleAll
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.Retest.FormalArray
/-!
# Family label growth of the prefix labels on the weighted bands
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The weighted scale estimate of one label for a fixed order bound `N`, packaged as a pair of
nonnegative constants `(A, B)`. -/
private theorem additivePrefix_weighted_constants
    (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hw : additiveWeightedBand hmodel G j) (N : ℕ) :
    ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ p.1 + p.2 * t := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    additivePrefix_weightedScaleBound_free hmodel X G word sign j hj α hlead hw N
  exact ⟨(A, B), hA, hB, h⟩

/-- Post-lead family label growth on the weighted bands (bin series in the outer or inner anchor),
on arbitrary controlled families. Source: `06-additive.tex:780–781,970–976,1209–1300,1449–1450`. -/
theorem additivePrefix_weighted_packetGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ∃ K_pref : PacketRequest m n k b → ℝ,
      (∀ L, 0 ≤ K_pref L) ∧
      ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
        (Ev : ∀ i, PacketEvaluation
          ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
            (additiveMap_nodes_pos hmodel G))
          (Tf.test i))
        (L : PacketRequest m n k b),
        (∀ i, ChartBackgroundEvaluation
          (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
          (additiveMap_nodes_pos hmodel G) (Ev i)) →
        L.GrowthDemandRefines R →
        ∃ H : RateThreshold m,
          (∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1) ∧
          ∀ idx sign (j : Fin m) (α : Space j.val),
            L.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
            additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
            additiveWeightedBand hmodel G j.val →
            ∀ w ∈ L.derivatives, ∀ z,
              z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
              z ∈ (Ev idx).domain sign ⟨j.castSucc, α⟩ →
              H.Ready (Tf.test idx).path z.re →
              logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
                K_pref L * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
  classical
  let E := additiveChartExtension G
  have hm_pos : 0 < m := additiveMap_nodes_pos hmodel G
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  -- the weighted constants of one label, for jets of order at most `N`
  let wcf : ℕ → (sign : Bool) → (j : Fin m) → Space j.val → ℝ × ℝ :=
    fun N sign j α =>
      if h : (additiveOuterLeadNode hmodel G).val < j.val ∧
          additiveWeightedBand hmodel G j.val then
        Classical.choose
          (additivePrefix_weighted_constants hmodel X G word sign j.val j.isLt.le α h.1 h.2 N)
      else (0, 0)
  -- the same for the labels of a request
  let wcl : ℕ → Bool × PacketLabel m → ℝ × ℝ := fun N l =>
    if h : l.2.1.val < m then wcf N l.1 ⟨l.2.1.val, h⟩ l.2.2 else (0, 0)
  have wcf_spec : ∀ (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val),
      0 ≤ (wcf N sign j α).1 ∧ 0 ≤ (wcf N sign j α).2 := by
    intro N sign j α
    dsimp only [wcf]
    split_ifs with h
    · have hspec := Classical.choose_spec
        (additivePrefix_weighted_constants hmodel X G word sign j.val j.isLt.le α h.1 h.2 N)
      exact ⟨hspec.1, hspec.2.1⟩
    · exact ⟨le_rfl, le_rfl⟩
  have wcf_bound : ∀ (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val),
      (additiveOuterLeadNode hmodel G).val < j.val → additiveWeightedBand hmodel G j.val →
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j.val,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j.val ≤ l.val → ‖flagScales E x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j.val ≤ l.val → |(flagScales E x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀) ≤
            (wcf N sign j α).1 + (wcf N sign j α).2 * t := by
    intro N sign j α hlead hwb x₀ hx₀ hord t ht hWx hsx w hw
    dsimp only [wcf]
    rw [dif_pos (show (additiveOuterLeadNode hmodel G).val < j.val ∧
      additiveWeightedBand hmodel G j.val from ⟨hlead, hwb⟩)]
    exact (Classical.choose_spec
      (additivePrefix_weighted_constants hmodel X G word sign j.val j.isLt.le α hlead hwb N)).2.2
      x₀ hx₀ hord t ht hWx hsx w hw
  have wcl_apply : ∀ (N : ℕ) (sign : Bool) (j : Fin m) (α : Space j.val),
      wcl N (sign, ⟨j.castSucc, α⟩) = wcf N sign j α := by
    intro N sign j α
    show (if h : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m then
        wcf N sign ⟨(⟨j.castSucc, α⟩ : PacketLabel m).1.val, h⟩
          (⟨j.castSucc, α⟩ : PacketLabel m).2
      else (0, 0)) = wcf N sign j α
    rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
    rfl
  have wcl_spec : ∀ (N : ℕ) (l : Bool × PacketLabel m),
      0 ≤ (wcl N l).1 ∧ 0 ≤ (wcl N l).2 := by
    intro N l
    rcases l with ⟨sign, j', α'⟩
    dsimp only [wcl]
    split_ifs with h
    · exact wcf_spec N sign ⟨j'.val, h⟩ α'
    · exact ⟨le_rfl, le_rfl⟩
  -- the order bound of a request and the sums of the constants over its labels
  let Nd : PacketRequest m n k b → ℕ := fun L => L.derivatives.sup List.length
  let Asum : PacketRequest m n k b → ℝ := fun L => ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (wcl (Nd L) l).1
  let Bsum : PacketRequest m n k b → ℝ := fun L => ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (wcl (Nd L) l).2
  have hBsum_nn : ∀ L, 0 ≤ Bsum L := fun L =>
    Finset.sum_nonneg fun l _ => (wcl_spec (Nd L) l).2
  have hAl_sum : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      (wcl (Nd L) l).1 ≤ Asum L :=
    fun L l hl => Finset.single_le_sum (f := fun l => (wcl (Nd L) l).1)
      (fun l _ => (wcl_spec (Nd L) l).1) hl
  have hBl_sum : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      (wcl (Nd L) l).2 ≤ Bsum L :=
    fun L l hl => Finset.single_le_sum (f := fun l => (wcl (Nd L) l).2)
      (fun l _ => (wcl_spec (Nd L) l).2) hl
  let Kpref : PacketRequest m n k b → ℝ := fun L =>
    (|Asum L + Bsum L| + |Bsum L|) + Bsum L
  have hKpref_nn : ∀ L, 0 ≤ Kpref L := by
    intro L
    have h1 : 0 ≤ |Asum L + Bsum L| + |Bsum L| := by positivity
    have h2 : 0 ≤ Bsum L := hBsum_nn L
    dsimp only [Kpref]
    linarith
  refine ⟨Kpref, hKpref_nn, ?_⟩
  intro R ι Tf Ev L hEv hLR
  obtain ⟨T₀, hT₀_one, hT₀_abs⟩ :=
    exists_log_absorb_local (Asum L + Bsum L) (Bsum L) Tf.commonBound Tf.commonBound_positive
  obtain ⟨U_err, hU_err⟩ : ∃ U_err : ℝ, ∀ u ≥ U_err, Tf.geometry_error.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (Tf.geometry_error.tends_zero (Iic_mem_nhds zero_lt_one))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨(List.ofFn fun u : Fin m => (RateExpression.logarithm u, T₀)) ++
      (RateExpression.logarithm last, Real.exp U_err) :: allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with heL | heR
    · obtain ⟨u, rfl⟩ := List.mem_ofFn.mp heL
      obtain ⟨t, ht, hteq⟩ := Tf.logarithm_comparisons u
      exact ⟨t, ht, hteq.symm⟩
    · rcases List.mem_cons.mp heR with rfl | heGap
      · obtain ⟨t, ht, hteq⟩ := Tf.logarithm_comparisons last
        exact ⟨t, ht, hteq.symm⟩
      · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons_local.mp heGap
        obtain ⟨t, ht, hteq⟩ := Tf.gap_comparisons a' b' hab
        exact ⟨t, ht, hteq.symm⟩
  · intro idx sign j α hαL hprefix hwb w hwL z hz hz_ev hr
    let T' := Tf.test idx
    let u : ℝ := z.re
    let Lj : ℝ := T'.path.referenceLog j u
    let s : ℝ := ((T'.geometry.determination sign j).scale j z).re
    let x₀ : ComplexSpace (n + k) := T'.input z
    let W : ℝ := Real.exp (Lj + 1)
    have hz_dom : z ∈ (T'.geometry.room sign j).domain := hz.1
    have hlead : (additiveOuterLeadNode hmodel G).val < j.val := hprefix.2.2
    -- the raw function of a prefix label is the prefix value
    have hstruct : additivePrefixRaw hmodel X G word sign ⟨j.castSucc, α⟩ =
        { Representative := FlagLift F
          tag := id
          domain := fun _ => additivePrefixRawDomain hmodel X G sign j.val
          domain_open := fun _ => isOpen_additivePrefixRawDomain hmodel X G sign j.val
          value := fun _ => additivePrefixValue hmodel X G word sign j.val j.isLt.le α
          smooth := fun _ =>
            contDiffOn_additivePrefixValue_rawDomain hmodel X G word sign j.val j.isLt.le α
          overlap := fun _ _ _ _ _ => rfl } :=
      additivePrefixRaw_eq_of_gt hmodel X G word sign ⟨j.castSucc, α⟩ (by simpa using hlead)
    have hraw_eq : (J.toCore hm_pos).raw sign ⟨j.castSucc, α⟩ =
        { Representative := FlagLift F
          tag := id
          domain := fun _ => additivePrefixRawDomain hmodel X G sign j.val
          domain_open := fun _ => isOpen_additivePrefixRawDomain hmodel X G sign j.val
          value := fun _ => additivePrefixValue hmodel X G word sign j.val j.isLt.le α
          smooth := fun _ =>
            contDiffOn_additivePrefixValue_rawDomain hmodel X G word sign j.val j.isLt.le α
          overlap := fun _ _ _ _ _ => rfl } := by
      show additiveRaw X (additiveChartData G) word (additiveTree X G word pd) pd.raw
          sign ⟨j.castSucc, α⟩ = _
      unfold additiveRaw
      rw [if_neg (by
            intro h0
            exact hprefix.1 (by simpa using congrArg Fin.val h0)),
          if_neg hprefix.2.1,
          dif_neg (by
            intro hlast
            have hv := congrArg Fin.val hlast
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega)]
      exact hstruct
    obtain ⟨r', hx₀_dom, hjet_eq⟩ :=
      liftedEvaluation_jet_of_eq_local hraw_eq ((Ev idx).raw sign ⟨j.castSucc, α⟩) hz_ev
    have hjet : ((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
          (T'.input z) := by
      rw [hjet_eq w]
    have hx₀_pref : x₀ ∈ additivePrefixDomain hmodel X G sign j.val := hx₀_dom.1
    have hx₀_ord :
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
      hx₀_dom.2
    -- readiness consequences
    have hLj_T₀ : T₀ ≤ Lj := by
      have hmem : (RateExpression.logarithm j, T₀) ∈ H.comparisons :=
        List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      have h := hr _ hmem
      change T₀ ≤ T'.path.referenceLog j u at h
      exact h
    have hstart : T'.path.start < u := by
      have h1 := hz_dom.1
      rw [T'.geometry.common_start] at h1
      exact lt_of_le_of_lt T'.geometry.path_start h1
    have herr_le : T'.geometry.error.value u ≤ 1 := by
      have hlast : T'.path.smallestNode = last := by
        apply Fin.ext
        have := T'.path.smallest_last
        simp only [last]
        omega
      have hmem : (RateExpression.logarithm last, Real.exp U_err) ∈ H.comparisons :=
        List.mem_append_right _ List.mem_cons_self
      have h2 := hr _ hmem
      change Real.exp U_err ≤ T'.path.referenceLog last u at h2
      rw [← hlast, T'.path.smallest_log u hstart, Real.exp_le_exp] at h2
      exact (Tf.geometry_error_bound idx u (T'.cut_le_re_of_mem_room hz_dom)).trans (hU_err u h2)
    have hLpos : 1 < Lj := T'.geometry.reference_positive sign j j u hz_dom.1
    have hL_nonneg : 0 ≤ Lj := by linarith
    have hgap : ∀ l : Fin m, j.val < l.val → T'.path.referenceLog l u ≤ Lj := by
      intro l hjl
      have hlt : j < l := Fin.lt_iff_val_lt_val.mpr hjl
      have hmem : (gapExpression j l, (0 : ℝ)) ∈ H.comparisons :=
        List.mem_append_right _ (List.mem_cons_of_mem _
          (mem_allGapComparisons_local.mpr ⟨j, l, hlt, rfl⟩))
      have h := hr _ hmem
      change 0 ≤ T'.path.referenceLog j u + (-1) * T'.path.referenceLog l u at h
      dsimp only [Lj]
      linarith
    -- the scales at the test input are the band scales
    have hbg_eq := chartBackground_of_evaluation_local J hm_pos (Ev idx) sign j z hz_dom
    have hscale_eq : ∀ l : Fin m, flagScales E x₀ l =
        (T'.geometry.determination sign j).scale l z := by
      intro l
      exact flagScales_input_eq_scale_local E T' hz_dom hbg_eq l
    have hre_pos : ∀ l : Fin m, j ≤ l →
        0 < ((T'.geometry.determination sign j).scale l z).re := by
      intro l hjl
      have hbuf := T'.geometry.retained_buffer sign j l z hjl hz_dom
      have hpos : 0 < T'.path.scale l u / (1 + T'.path.referenceLog l u) ^ T'.geometry.bufferPower := by
        apply div_pos
        · simp only [FreePath.scale]
          exact Real.exp_pos _
        · exact pow_pos (by linarith [T'.geometry.reference_positive sign j l u hz_dom.1]) _
      exact lt_of_lt_of_le hpos hbuf
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact hre_pos j le_rfl
    have hs_nonneg : 0 ≤ s := hs_pos.le
    -- norm bounds on the scales from the own node on
    have hWx : ∀ l : Fin m, j.val ≤ l.val → ‖flagScales E x₀ l‖ ≤ W := by
      intro l hjl
      rw [hscale_eq l]
      have hLl : T'.path.referenceLog l u ≤ Lj := by
        rcases eq_or_lt_of_le hjl with heq | hlt
        · have hlj : l = j := Fin.ext heq.symm
          subst hlj
          exact le_rfl
        · exact hgap l hlt
      have hlog := T'.geometry.angular_real sign j l z (Fin.le_iff_val_le_val.mpr hjl) hz_dom
      have hre : ((T'.geometry.determination sign j).logarithm l z).re ≤ Lj + 1 := by
        have h1 : ((T'.geometry.determination sign j).logarithm l z).re ≤
            T'.path.referenceLog l u + T'.geometry.error.value u := by
          linarith [(abs_le.mp hlog).2]
        linarith
      have hnorm : ‖(T'.geometry.determination sign j).scale l z‖ =
          Real.exp (((T'.geometry.determination sign j).logarithm l z).re) := by
        rw [BandDetermination.scale]
        exact Complex.norm_exp _
      rw [hnorm]
      exact Real.exp_le_exp.mpr hre
    -- the real parts of the scales from the own node on
    have hsx : ∀ l : Fin m, j.val ≤ l.val → |(flagScales E x₀ l).re| ≤ s := by
      intro l hjl
      rw [hscale_eq l]
      by_cases hlj : l = j
      · subst hlj
        dsimp only [s]
        rw [abs_of_pos hs_pos]
      · have hlt : j < l := by
          apply Fin.lt_iff_val_lt_val.mpr
          exact lt_of_le_of_ne hjl (by intro h; exact hlj (Fin.ext h.symm))
        have hposl : 0 < ((T'.geometry.determination sign j).scale l z).re :=
          hre_pos l (le_of_lt hlt)
        rw [abs_of_pos hposl]
        have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re := by
          apply Finset.sum_nonneg
          intro i hi
          rw [Finset.mem_filter] at hi
          exact (hre_pos i (le_of_lt hi.2)).le
        have hsingle : ((T'.geometry.determination sign j).scale l z).re ≤
            ∑ i ∈ Finset.univ.filter (j < ·),
              ((T'.geometry.determination sign j).scale i z).re :=
          Finset.single_le_sum
            (f := fun i : Fin m => ((T'.geometry.determination sign j).scale i z).re)
            (s := Finset.univ.filter (j < ·)) (a := l)
            (fun i hi => by
              rw [Finset.mem_filter] at hi
              exact (hre_pos i (le_of_lt hi.2)).le)
            (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt⟩)
        have hin := T'.geometry.inward_buffer sign j z hz_dom hz.2
        simp only [FreePath.scale] at hin
        have hterm : 0 < Real.exp (T'.path.referenceLog j u) /
            (T'.geometry.constant *
              Real.rpow (T'.path.referenceLog j u) (T'.geometry.sidePower + 1)) := by
          apply div_pos (Real.exp_pos _)
          exact mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [T'.geometry.reference_positive sign j j u hz_dom.1]) _)
        have hsw : T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          dsimp only [s]
          linarith
        have hsum_le : (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) ≤ s := by
          have hsw1 : 1 ≤ T'.geometry.sideWeight := le_trans (by norm_num) T'.geometry.sideWeight_large
          nlinarith
        exact hsingle.trans hsum_le
    -- the inward buffer in the form used by the log absorption
    have hbufG : Real.exp Lj /
        (Tf.commonBound * Real.rpow Lj (T'.geometry.sidePower + 1)) ≤ s := by
      have hin := T'.geometry.inward_buffer sign j z hz_dom hz.2
      simp only [FreePath.scale] at hin
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
          ((T'.geometry.determination sign j).scale i z).re := by
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_filter] at hi
        exact (hre_pos i (le_of_lt hi.2)).le
      have hconst_le : T'.geometry.constant ≤ Tf.commonBound := Tf.geometry_bound idx
      have hrpow_nonneg : 0 ≤ Real.rpow Lj (T'.geometry.sidePower + 1) :=
        Real.rpow_nonneg hL_nonneg _
      have hterm_le : Real.exp Lj /
            (Tf.commonBound * Real.rpow Lj (T'.geometry.sidePower + 1)) ≤
          Real.exp Lj /
            (T'.geometry.constant * Real.rpow Lj (T'.geometry.sidePower + 1)) := by
        apply div_le_div_of_nonneg_left (Real.exp_pos Lj).le
        · exact mul_pos T'.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith) _)
        · exact mul_le_mul_of_nonneg_right hconst_le hrpow_nonneg
      have hle1 : Real.exp Lj /
          (T'.geometry.constant * Real.rpow Lj (T'.geometry.sidePower + 1)) ≤ s := by
        have hside_nonneg : 0 ≤ T'.geometry.sideWeight := T'.geometry.sideWeight_positive.le
        have hprod_nonneg : 0 ≤ T'.geometry.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
            ((T'.geometry.determination sign j).scale i z).re) :=
          mul_nonneg hside_nonneg hsum_nonneg
        dsimp only [s]
        linarith
      exact hterm_le.trans hle1
    -- the weighted estimate at `x₀`, with the parameter `t := (L + 1) + s`
    have hwlen : w.length ≤ Nd L := Finset.le_sup (f := List.length) hwL
    have hWt : ∀ l : Fin m, j.val ≤ l.val → ‖flagScales E x₀ l‖ ≤ Real.exp ((Lj + 1) + s) := by
      intro l hjl
      exact (hWx l hjl).trans (Real.exp_le_exp.mpr (by linarith))
    have hst : ∀ l : Fin m, j.val ≤ l.val → |(flagScales E x₀ l).re| ≤ (Lj + 1) + s := by
      intro l hjl
      exact (hsx l hjl).trans (by linarith)
    have hwbound := wcf_bound (Nd L) sign j α hlead hwb x₀ hx₀_pref hx₀_ord
      ((Lj + 1) + s) (by linarith) hWt hst w hwlen
    -- the constants of this label lie below the sums over the request
    have hbc := wcl_apply (Nd L) sign j α
    have hA_le : (wcf (Nd L) sign j α).1 ≤ Asum L := by
      rw [← hbc]
      exact hAl_sum L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    have hB_le : (wcf (Nd L) sign j α).2 ≤ Bsum L := by
      rw [← hbc]
      exact hBl_sum L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    -- absorption of the affine part by the inward buffer
    have hab := hT₀_abs Lj T'.geometry.sidePower hLj_T₀
      (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
    have hKs : (|Asum L + Bsum L| + |Bsum L|) * (Real.exp Lj /
        (Tf.commonBound * Real.rpow Lj (T'.geometry.sidePower + 1))) ≤
        (|Asum L + Bsum L| + |Bsum L|) * s :=
      mul_le_mul_of_nonneg_left hbufG (by positivity)
    have hB_mulL : (wcf (Nd L) sign j α).2 * Lj ≤ Bsum L * Lj :=
      mul_le_mul_of_nonneg_right hB_le hL_nonneg
    have hB_muls : (wcf (Nd L) sign j α).2 * s ≤ Bsum L * s :=
      mul_le_mul_of_nonneg_right hB_le hs_nonneg
    have hexp : (wcf (Nd L) sign j α).1 + (wcf (Nd L) sign j α).2 * ((Lj + 1) + s) =
        ((wcf (Nd L) sign j α).1 + (wcf (Nd L) sign j α).2) +
          (wcf (Nd L) sign j α).2 * Lj + (wcf (Nd L) sign j α).2 * s := by
      ring
    have hKdef : Kpref L * s =
        (|Asum L + Bsum L| + |Bsum L|) * s + Bsum L * s := by
      dsimp only [Kpref]
      ring
    have hfin : (wcf (Nd L) sign j α).1 + (wcf (Nd L) sign j α).2 * ((Lj + 1) + s) ≤
        Kpref L * s := by
      rw [hexp, hKdef]
      linarith
    rw [hjet]
    exact hwbound.trans hfin

end Hilbert16.AdditiveA
