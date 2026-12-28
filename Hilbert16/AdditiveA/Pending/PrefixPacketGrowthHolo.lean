import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBall
import Hilbert16.AdditiveA.Pending.PrefixValueHolo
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
# Family label growth of the prefix labels on the holomorphic bands
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A norm bound by an exponential gives the same bound for `log⁺`. -/
private theorem logPlusNorm_le_of_norm_le_exp {x : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ≤ Real.exp t) : logPlusNorm x ≤ t := by
  unfold logPlusNorm
  rw [Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))]
  exact max_le (by simpa using Real.one_le_exp ht) h

/-- The ball estimate of a label, packaged as a four-tuple `(C₀, ε₀, M, c)`, including the
ordinary-ball hypothesis of `additivePrefix_ball`. -/
private theorem additivePrefix_ball_constants
    (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlead : (additiveOuterLeadNode hmodel G).val < j)
    (hw : ¬ additiveWeightedBand hmodel G j) :
    ∃ p : ℝ × ℝ × ℝ × ℝ, 1 ≤ p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 ≤ p.2.2.2 ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
          complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
          (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
          (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
          AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
            (Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ (p.2.1 * Real.exp (-(p.2.2.2 * s)) / (p.1 * W) ^ (m + 1)),
            ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤ p.2.2.1 * Real.exp (p.2.2.2 * s) := by
  obtain ⟨C₀, ε₀, M, c, h1, h2, h3, h4, h5⟩ :=
    additivePrefix_ball hmodel X G word sign j hj α hlead hw
  exact ⟨(C₀, ε₀, M, c), h1, h2, h3, h4, h5⟩

/-- Post-lead family label growth on the bands without bin weights, on arbitrary controlled
families. Source: `06-additive.tex:1385–1434`; `07-regular.tex:528–533,568–600`. -/
theorem additivePrefix_holomorphic_packetGrowth (hmodel : IsAdditiveModel model)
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
            ¬ additiveWeightedBand hmodel G j.val →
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
  -- the ball constants of one label, with harmless defaults off the late unweighted bands
  let bcf : (sign : Bool) → (j : Fin m) → Space j.val → ℝ × ℝ × ℝ × ℝ :=
    fun sign j α =>
      if h : (additiveOuterLeadNode hmodel G).val < j.val ∧
          ¬ additiveWeightedBand hmodel G j.val then
        Classical.choose
          (additivePrefix_ball_constants hmodel X G word sign j.val j.isLt.le α h.1 h.2)
      else (1, 1, 0, 0)
  let bcl : Bool × PacketLabel m → ℝ × ℝ × ℝ × ℝ := fun l =>
    if h : l.2.1.val < m then bcf l.1 ⟨l.2.1.val, h⟩ l.2.2 else (1, 1, 0, 0)
  have bcf_bounds : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      1 ≤ (bcf sign j α).1 ∧ 0 < (bcf sign j α).2.1 ∧
        0 ≤ (bcf sign j α).2.2.1 ∧ 0 ≤ (bcf sign j α).2.2.2 := by
    intro sign j α
    dsimp only [bcf]
    split_ifs with h
    · have hspec := Classical.choose_spec
        (additivePrefix_ball_constants hmodel X G word sign j.val j.isLt.le α h.1 h.2)
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
    · exact ⟨le_rfl, one_pos, le_rfl, le_rfl⟩
  have bcl_bounds : ∀ l : Bool × PacketLabel m,
      1 ≤ (bcl l).1 ∧ 0 < (bcl l).2.1 ∧ 0 ≤ (bcl l).2.2.1 ∧ 0 ≤ (bcl l).2.2.2 := by
    intro l
    rcases l with ⟨sign, j', α'⟩
    dsimp only [bcl]
    split_ifs with h
    · exact bcf_bounds sign ⟨j'.val, h⟩ α'
    · exact ⟨le_rfl, one_pos, le_rfl, le_rfl⟩
  have bcl_apply : ∀ (sign : Bool) (j : Fin m) (α : Space j.val),
      bcl (sign, ⟨j.castSucc, α⟩) = bcf sign j α := by
    intro sign j α
    show (if h : (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m then
        bcf sign ⟨(⟨j.castSucc, α⟩ : PacketLabel m).1.val, h⟩
          (⟨j.castSucc, α⟩ : PacketLabel m).2
      else (1, 1, 0, 0)) = bcf sign j α
    rw [dif_pos (show (⟨j.castSucc, α⟩ : PacketLabel m).1.val < m from j.isLt)]
    rfl
  have bcf_spec : ∀ (sign : Bool) (j : Fin m) (α : Space j.val)
      (hlead : (additiveOuterLeadNode hmodel G).val < j.val)
      (hwu : ¬ additiveWeightedBand hmodel G j.val),
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
        ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j.val,
          complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
          (∀ l : Fin m, j.val ≤ l.val → ‖flagScales E x₀ l‖ ≤ W) →
          (∀ l : Fin m, j.val ≤ l.val → |(flagScales E x₀ l).re| ≤ s) →
          AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
            (Metric.ball x₀ ((bcf sign j α).2.1 *
              Real.exp (-((bcf sign j α).2.2.2 * s)) / ((bcf sign j α).1 * W) ^ (m + 1))) ∧
          ∀ x ∈ Metric.ball x₀ ((bcf sign j α).2.1 *
              Real.exp (-((bcf sign j α).2.2.2 * s)) / ((bcf sign j α).1 * W) ^ (m + 1)),
            ‖additivePrefixValue hmodel X G word sign j.val j.isLt.le α x‖ ≤
              (bcf sign j α).2.2.1 * Real.exp ((bcf sign j α).2.2.2 * s) := by
    intro sign j α hlead hwu W s hW hs x₀ hx₀ hord hWx hsx
    dsimp only [bcf]
    rw [dif_pos (show ((additiveOuterLeadNode hmodel G).val < j.val ∧
      ¬ additiveWeightedBand hmodel G j.val) from ⟨hlead, hwu⟩)]
    exact (Classical.choose_spec
      (additivePrefix_ball_constants hmodel X G word sign j.val j.isLt.le α hlead hwu)).2.2.2.2
      W s hW hs x₀ hx₀ hord hWx hsx
  -- the request constants
  let Cbar : PacketRequest m n k b → ℝ := fun L => 1 + ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).1
  let Ebar : PacketRequest m n k b → ℝ := fun L => 1 / (1 + ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1)
  let Mbar : PacketRequest m n k b → ℝ := fun L => max 1 (∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).2.2.1)
  let ccbar : PacketRequest m n k b → ℝ := fun L => ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).2.2.2
  let nmax : PacketRequest m n k b → ℕ := fun L => L.derivatives.sup List.length
  let Aaf : PacketRequest m n k b → ℝ := fun L =>
    Real.log (Mbar L) + (nmax L : ℝ) * (Real.log ((nmax L : ℝ) + 1) +
      (-Real.log (Ebar L) + ((m : ℝ) + 1) * (Real.log (Cbar L) + 1)))
  let ccf : PacketRequest m n k b → ℝ := fun L => (nmax L : ℝ) * ((m : ℝ) + 1)
  let Kpref : PacketRequest m n k b → ℝ := fun L =>
    (1 + (nmax L : ℝ)) * ccbar L + (|Aaf L| + |ccf L|)
  have hCbar_one : ∀ L, 1 ≤ Cbar L := by
    intro L
    have h : 0 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).1 := Finset.sum_nonneg fun l _ => le_trans zero_le_one (bcl_bounds l).1
    dsimp only [Cbar]
    linarith
  have hCbar_pos : ∀ L, 0 < Cbar L := fun L => lt_of_lt_of_le one_pos (hCbar_one L)
  have hEbar_pos : ∀ L, 0 < Ebar L := by
    intro L
    have h : 0 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1 :=
      Finset.sum_nonneg fun l _ => le_of_lt (one_div_pos.mpr (bcl_bounds l).2.1)
    dsimp only [Ebar]
    exact div_pos one_pos (by linarith)
  have hEbar_one : ∀ L, Ebar L ≤ 1 := by
    intro L
    have h : 0 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1 :=
      Finset.sum_nonneg fun l _ => le_of_lt (one_div_pos.mpr (bcl_bounds l).2.1)
    dsimp only [Ebar]
    rw [div_le_one (by linarith)]
    linarith
  have hMbar_one : ∀ L, 1 ≤ Mbar L := fun L => le_max_left _ _
  have hMbar_pos : ∀ L, 0 < Mbar L := fun L => lt_of_lt_of_le one_pos (hMbar_one L)
  have hccbar_nn : ∀ L, 0 ≤ ccbar L :=
    fun L => Finset.sum_nonneg fun l _ => (bcl_bounds l).2.2.2
  have hCbar_l : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      (bcl l).1 ≤ Cbar L := by
    intro L l hl
    have h0 : 0 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).1 := Finset.sum_nonneg fun l _ => le_trans zero_le_one (bcl_bounds l).1
    have h1 : (bcl l).1 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, (bcl l).1 :=
      Finset.single_le_sum (f := fun l => (bcl l).1)
        (fun l _ => le_trans zero_le_one (bcl_bounds l).1) hl
    dsimp only [Cbar]
    linarith
  have hEbar_l : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      Ebar L ≤ (bcl l).2.1 := by
    intro L l hl
    have hpos : 0 < (bcl l).2.1 := (bcl_bounds l).2.1
    have hsingle : 1 / (bcl l).2.1 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1 :=
      Finset.single_le_sum (f := fun l => 1 / (bcl l).2.1)
        (fun l _ => le_of_lt (one_div_pos.mpr (bcl_bounds l).2.1)) hl
    have hnn : 0 ≤ ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1 :=
      Finset.sum_nonneg fun l _ => le_of_lt (one_div_pos.mpr (bcl_bounds l).2.1)
    have hden : 0 < 1 + ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1 := by linarith
    dsimp only [Ebar]
    rw [div_le_iff₀ hden]
    calc (1 : ℝ) = (bcl l).2.1 * (1 / (bcl l).2.1) := by field_simp
      _ ≤ (bcl l).2.1 * (1 + ∑ l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L, 1 / (bcl l).2.1) := by
          apply mul_le_mul_of_nonneg_left _ hpos.le
          linarith
  have hMbar_l : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      (bcl l).2.2.1 ≤ Mbar L := by
    intro L l hl
    dsimp only [Mbar]
    exact (Finset.single_le_sum (f := fun l => (bcl l).2.2.1)
      (fun l _ => (bcl_bounds l).2.2.1) hl).trans (le_max_right _ _)
  have hccbar_l : ∀ (L : PacketRequest m n k b) (l : Bool × PacketLabel m), l ∈ Hilbert16.OwningSymbols.tailGrowthLabels L →
      (bcl l).2.2.2 ≤ ccbar L := by
    intro L l hl
    dsimp only [ccbar]
    exact Finset.single_le_sum (f := fun l => (bcl l).2.2.2) (fun l _ => (bcl_bounds l).2.2.2) hl
  have hKpref_nn : ∀ L, 0 ≤ Kpref L := by
    intro L
    have h1 : 0 ≤ (1 + (nmax L : ℝ)) * ccbar L := mul_nonneg (by positivity) (hccbar_nn L)
    have h2 : 0 ≤ |Aaf L| + |ccf L| := by positivity
    dsimp only [Kpref]
    linarith
  refine ⟨Kpref, hKpref_nn, ?_⟩
  intro R ι Tf Ev L hEv hLR
  obtain ⟨T₀, hT₀_one, hT₀_abs⟩ :=
    exists_log_absorb_local (Aaf L) (ccf L) Tf.commonBound Tf.commonBound_positive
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
  · intro idx sign j α hαL hprefix hwu w hwL z hz hz_ev hr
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
    have hW_one : 1 ≤ W := by
      dsimp only [W]
      exact Real.one_le_exp (by linarith)
    have hW_pos : 0 < W := lt_of_lt_of_le one_pos hW_one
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
    -- the selected ball constants of this label
    have hbc := bcl_apply sign j α
    have hC_le : (bcf sign j α).1 ≤ Cbar L := by
      rw [← hbc]
      exact hCbar_l L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    have hE_le : Ebar L ≤ (bcf sign j α).2.1 := by
      rw [← hbc]
      exact hEbar_l L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    have hM_le : (bcf sign j α).2.2.1 ≤ Mbar L := by
      rw [← hbc]
      exact hMbar_l L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    have hc_le : (bcf sign j α).2.2.2 ≤ ccbar L := by
      rw [← hbc]
      exact hccbar_l L _ (Hilbert16.OwningSymbols.mem_tailGrowthLabels hαL)
    -- both conjuncts of the raw domain: the prefix domain, and the ordinary ball
    have hx₀_pref : x₀ ∈ additivePrefixDomain hmodel X G sign j.val := hx₀_dom.1
    have hx₀_ord :
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) :=
      hx₀_dom.2
    have hball_at :=
      bcf_spec sign j α hlead hwu W s hW_one hs_nonneg x₀ hx₀_pref hx₀_ord hWx hsx
    let r : ℝ := Ebar L * Real.exp (-(ccbar L * s)) / (Cbar L * W) ^ (m + 1)
    have hr_pos : 0 < r := by
      dsimp only [r]
      have hden : 0 < (Cbar L * W) ^ (m + 1) :=
        pow_pos (mul_pos (hCbar_pos L) hW_pos) _
      exact div_pos (mul_pos (hEbar_pos L) (Real.exp_pos _)) hden
    have hr_le : r ≤ (bcf sign j α).2.1 *
        Real.exp (-((bcf sign j α).2.2.2 * s)) /
        ((bcf sign j α).1 * W) ^ (m + 1) := by
      dsimp only [r]
      have hnn1 : 0 ≤ (bcf sign j α).2.1 * Real.exp (-((bcf sign j α).2.2.2 * s)) :=
        mul_nonneg (le_of_lt (bcf_bounds sign j α).2.1) (Real.exp_pos _).le
      have hle1 : Ebar L * Real.exp (-(ccbar L * s)) ≤
          (bcf sign j α).2.1 * Real.exp (-((bcf sign j α).2.2.2 * s)) :=
        mul_le_mul hE_le (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
          (le_of_lt (bcf_bounds sign j α).2.1)
      have hden : 0 < ((bcf sign j α).1 * W) ^ (m + 1) :=
        pow_pos (mul_pos (by linarith [(bcf_bounds sign j α).1]) hW_pos) _
      have hpow : ((bcf sign j α).1 * W) ^ (m + 1) ≤ (Cbar L * W) ^ (m + 1) :=
        pow_le_pow_left₀ (mul_nonneg (le_trans zero_le_one (bcf_bounds sign j α).1) hW_pos.le)
          (mul_le_mul_of_nonneg_right hC_le hW_pos.le) _
      exact div_le_div₀ hnn1 hle1 hden hpow
    have hana_lab := hball_at.1
    have hbnd_lab := hball_at.2
    have hana : AnalyticOnNhd ℂ
        (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) (Metric.ball x₀ r) :=
      fun x hx => hana_lab x (Metric.ball_subset_ball hr_le hx)
    have hbnd : ∀ x ∈ Metric.ball x₀ r,
        ‖additivePrefixValue hmodel X G word sign j.val j.isLt.le α x‖ ≤
          Mbar L * Real.exp (ccbar L * s) := by
      intro x hx
      have h1 := hbnd_lab x (Metric.ball_subset_ball hr_le hx)
      have hexp : Real.exp ((bcf sign j α).2.2.2 * s) ≤ Real.exp (ccbar L * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖additivePrefixValue hmodel X G word sign j.val j.isLt.le α x‖
          ≤ (bcf sign j α).2.2.1 * Real.exp ((bcf sign j α).2.2.2 * s) := h1
        _ ≤ Mbar L * Real.exp (ccbar L * s) :=
            mul_le_mul hM_le hexp (Real.exp_pos _).le (le_of_lt (hMbar_pos L))
    -- Cauchy estimates with one radius share per derivative order
    let δ : ℝ := r / ((w.length : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
    have hcenter : x₀ ∈ Metric.ball x₀ (r - (w.length : ℝ) * δ) := by
      rw [Metric.mem_ball, dist_self]
      have hNpos : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
      have hfrac : (w.length : ℝ) / ((w.length : ℝ) + 1) < 1 := by
        rw [div_lt_one hNpos]
        linarith
      have hmul : (w.length : ℝ) * δ = r * ((w.length : ℝ) / ((w.length : ℝ) + 1)) := by
        dsimp only [δ]
        field_simp
      rw [hmul]
      nlinarith
    have hcauchy := complexIndependentJet_bound_of_ball_local hana hbnd w hδ_pos hcenter
    have hNw_le : (w.length : ℝ) ≤ (nmax L : ℝ) := by
      have h := Finset.le_sup (s := L.derivatives) (f := List.length) hwL
      dsimp only [nmax]
      exact_mod_cast h
    have hlog_r : Real.log r = Real.log (Ebar L) - ccbar L * s -
        ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1)) := by
      dsimp only [r]
      have h1 : Ebar L * Real.exp (-(ccbar L * s)) ≠ 0 :=
        (mul_pos (hEbar_pos L) (Real.exp_pos _)).ne'
      have h2 : (Cbar L * W) ^ (m + 1) ≠ 0 :=
        (pow_pos (mul_pos (hCbar_pos L) hW_pos) _).ne'
      rw [Real.log_div h1 h2, Real.log_mul (hEbar_pos L).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow]
      have h3 : Real.log (Cbar L * W) = Real.log (Cbar L) + (Lj + 1) := by
        rw [Real.log_mul (hCbar_pos L).ne' hW_pos.ne']
        dsimp only [W]
        rw [Real.log_exp]
      rw [h3]
      push_cast
      ring
    have hlog_δ : Real.log δ = Real.log r - Real.log ((w.length : ℝ) + 1) := by
      dsimp only [δ]
      exact Real.log_div hr_pos.ne' (by positivity)
    have hlogN_nonneg : 0 ≤ Real.log ((w.length : ℝ) + 1) :=
      Real.log_nonneg (by linarith)
    have hlogE_nonpos : Real.log (Ebar L) ≤ 0 := Real.log_nonpos (hEbar_pos L).le (hEbar_one L)
    have hlogC_nonneg : 0 ≤ Real.log (Cbar L) := Real.log_nonneg (hCbar_one L)
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hcs_nonneg : 0 ≤ ccbar L * s := mul_nonneg (hccbar_nn L) hs_nonneg
    have hrest_nonneg : 0 ≤ -Real.log (Ebar L) + ccbar L * s +
        ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1)) := by
      have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1)) :=
        mul_nonneg hm1_nonneg (by linarith)
      linarith
    have hlogN_le : Real.log ((w.length : ℝ) + 1) ≤ Real.log ((nmax L : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      linarith
    have hkey : (w.length : ℝ) *
        (Real.log ((w.length : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
          ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) ≤
        (nmax L : ℝ) *
        (Real.log ((nmax L : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
          ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) := by
      have h1 : (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) ≤
          (nmax L : ℝ) * Real.log ((nmax L : ℝ) + 1) :=
        mul_le_mul hNw_le hlogN_le (by positivity) (by positivity)
      have h2 : (w.length : ℝ) * (-Real.log (Ebar L) + ccbar L * s +
          ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) ≤
          (nmax L : ℝ) * (-Real.log (Ebar L) + ccbar L * s +
            ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) :=
        mul_le_mul_of_nonneg_right hNw_le hrest_nonneg
      have hwsplit : (w.length : ℝ) *
          (Real.log ((w.length : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
            ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) =
          (w.length : ℝ) * Real.log ((w.length : ℝ) + 1) +
            (w.length : ℝ) * (-Real.log (Ebar L) + ccbar L * s +
              ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) := by ring
      have hnsplit : (nmax L : ℝ) *
          (Real.log ((nmax L : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
            ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) =
          (nmax L : ℝ) * Real.log ((nmax L : ℝ) + 1) +
            (nmax L : ℝ) * (-Real.log (Ebar L) + ccbar L * s +
              ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) := by ring
      rw [hwsplit, hnsplit]
      linarith
    have hlog_cauchy : Real.log ((Mbar L * Real.exp (ccbar L * s)) / δ ^ w.length) ≤
        Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := by
      have hMpos : 0 < Mbar L := hMbar_pos L
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hnum_pos : 0 < Mbar L * Real.exp (ccbar L * s) := mul_pos hMpos (Real.exp_pos _)
      have hmain : Real.log ((Mbar L * Real.exp (ccbar L * s)) / δ ^ w.length) =
          Real.log (Mbar L) + ccbar L * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
                ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) := by
        rw [Real.log_div hnum_pos.ne' hδpowpos.ne', Real.log_mul hMpos.ne'
          (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, hlog_δ, hlog_r]
        ring
      have hright : Real.log (Mbar L) + ccbar L * s +
            (nmax L : ℝ) *
              (Real.log ((nmax L : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
                ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) =
          Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := by
        dsimp only [Aaf, ccf]
        ring
      rw [hmain]
      calc Real.log (Mbar L) + ccbar L * s +
            (w.length : ℝ) *
              (Real.log ((w.length : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
                ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1)))
          ≤ Real.log (Mbar L) + ccbar L * s +
              (nmax L : ℝ) *
                (Real.log ((nmax L : ℝ) + 1) - Real.log (Ebar L) + ccbar L * s +
                  ((m : ℝ) + 1) * (Real.log (Cbar L) + (Lj + 1))) := by
            linarith [hkey]
        _ = Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := hright
    have hexp_bound : ‖complexIndependentJet w
        (additivePrefixValue hmodel X G word sign j.val j.isLt.le α) x₀‖ ≤
        Real.exp (Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj)) := by
      have hδpowpos : 0 < δ ^ w.length := pow_pos hδ_pos _
      have hrhs_pos : 0 < (Mbar L * Real.exp (ccbar L * s)) / δ ^ w.length :=
        div_pos (mul_pos (hMbar_pos L) (Real.exp_pos _)) hδpowpos
      refine hcauchy.trans ?_
      rw [← Real.exp_log hrhs_pos]
      exact Real.exp_le_exp.mpr hlog_cauchy
    have ht_nonneg : 0 ≤ Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := by
      have hnm : (0 : ℝ) ≤ (nmax L : ℝ) := by positivity
      have hlogM : 0 ≤ Real.log (Mbar L) := Real.log_nonneg (hMbar_one L)
      have hlognmax : 0 ≤ Real.log ((nmax L : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hlogE : Real.log (Ebar L) ≤ 0 := hlogE_nonpos
      have hlogC : 0 ≤ Real.log (Cbar L) := hlogC_nonneg
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := hm1_nonneg
      have hcs : 0 ≤ ccbar L * s := hcs_nonneg
      have hinner : 0 ≤ -Real.log (Ebar L) + ((m : ℝ) + 1) * (Real.log (Cbar L) + 1) := by
        have hprod : 0 ≤ ((m : ℝ) + 1) * (Real.log (Cbar L) + 1) :=
          mul_nonneg hm1 (by linarith)
        linarith
      have hterm1 : 0 ≤ (nmax L : ℝ) * Real.log ((nmax L : ℝ) + 1) :=
        mul_nonneg hnm hlognmax
      have hterm2 : 0 ≤ (nmax L : ℝ) *
          (-Real.log (Ebar L) + ((m : ℝ) + 1) * (Real.log (Cbar L) + 1)) :=
        mul_nonneg hnm hinner
      have hterm3 : 0 ≤ (nmax L : ℝ) * ((m : ℝ) + 1) * Lj :=
        mul_nonneg (mul_nonneg hnm hm1) hL_nonneg
      have hterm4 : 0 ≤ (nmax L : ℝ) * (ccbar L * s) := mul_nonneg hnm hcs
      have hexp : Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) =
          Real.log (Mbar L) + (nmax L : ℝ) * Real.log ((nmax L : ℝ) + 1) +
            (nmax L : ℝ) * (-Real.log (Ebar L) + ((m : ℝ) + 1) * (Real.log (Cbar L) + 1)) +
            ccbar L * s + (nmax L : ℝ) * (ccbar L * s) +
            (nmax L : ℝ) * ((m : ℝ) + 1) * Lj := by
        dsimp only [Aaf, ccf]
        ring
      rw [hexp]
      linarith
    have hlogPlus : logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
        Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := by
      rw [hjet]
      exact logPlusNorm_le_of_norm_le_exp ht_nonneg hexp_bound
    -- the inward buffer absorbs the affine logarithm
    have habs := hT₀_abs Lj T'.geometry.sidePower hLj_T₀
      (by linarith [T'.geometry.sidePower_lower]) T'.geometry.sidePower_upper
    calc logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z)
        ≤ Aaf L + ((ccbar L + (nmax L : ℝ) * ccbar L) * s + ccf L * Lj) := hlogPlus
      _ = (ccbar L + (nmax L : ℝ) * ccbar L) * s + (Aaf L + ccf L * Lj) := by ring
      _ ≤ (ccbar L + (nmax L : ℝ) * ccbar L) * s + (|Aaf L| + |ccf L|) * s := by
          have h2 : (Aaf L + ccf L * Lj) ≤ (|Aaf L| + |ccf L|) * s :=
            habs.trans (mul_le_mul_of_nonneg_left hbufG (by positivity))
          linarith
      _ = Kpref L * s := by
          dsimp only [Kpref]
          ring

end Hilbert16.AdditiveA
