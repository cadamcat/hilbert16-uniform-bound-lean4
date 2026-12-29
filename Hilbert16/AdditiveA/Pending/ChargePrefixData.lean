import Hilbert16.AdditiveA.Pending.PrefixColumnStructure
import Hilbert16.AdditiveA.Pending.PrefixPacketGrowth
import Hilbert16.AdditiveA.Pending.PrefixCoverageChart
import Hilbert16.AdditiveA.Pending.PrefixRoomKeeps
import Hilbert16.OneRateLayers.CoveredGrowth
/-!
# Prefix data of an additive charge dispersal
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem additivePrefix_growth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    ∃ g : PacketRequest m n k b → ℝ,
      FamilyLabelGrowth
        (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
        (additiveMap_nodes_pos hmodel G) g := by
  obtain ⟨K_ca, hK_ca1, hca⟩ := additiveCentral_and_absent_packetGrowth hmodel X G word
  obtain ⟨K_pref, hK_pref0, hpref⟩ := additivePrefix_afterLead_packetGrowth hmodel X G word
  let g (L : PacketRequest m n k b) : ℝ := max (K_ca L) (K_pref L)
  refine ⟨g, fun R ι Tf Ev L hEv hLR covered => ?_⟩
  obtain ⟨H₁, hH₁_expr, h₁_bd⟩ := hca R ι Tf Ev L hLR
  obtain ⟨H₂, hH₂_expr, h₂_bd⟩ := hpref R ι Tf Ev L hEv hLR
  obtain ⟨H₃, hH₃_expr, h₃_bd⟩ := additiveBackground_packetGrowth hmodel X G word R ι Tf Ev L hEv
  let H : RateThreshold m := ⟨(H₁.comparisons ++ H₂.comparisons) ++ H₃.comparisons⟩
  have hH_expr : ∀ e ∈ H.comparisons, ∃ t ∈ Tf.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · exact hH₁_expr e he1
      · exact hH₂_expr e he2
    · exact hH₃_expr e he3
  have hg1 : 1 ≤ g L := (hK_ca1 L).trans (le_max_left _ _)
  have hg0 : 0 ≤ g L := by linarith
  have hraw_side : ∀ idx sign (j : Fin m) (α : Space j.val),
      L.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ w ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
        z ∈ (Ev idx).domain sign ⟨j.castSucc, α⟩ →
        H.Ready (Tf.test idx).path z.re →
        logPlusNorm (((Ev idx).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
          g L * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
    intro idx sign j α hα w hw z hz admitted hr
    have hr1 : H₁.Ready (Tf.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hr2 : H₂.Ready (Tf.test idx).path z.re :=
      fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))
    obtain ⟨hLj1, hbuf_re⟩ := belowSide_scale_re_lower_local (Tf.test idx) (Tf.geometry_bound idx) hz
    have hre_nn : 0 ≤ (((Tf.test idx).geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow ((Tf.test idx).path.referenceLog j z.re)
          ((Tf.test idx).geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) (mul_pos Tf.commonBound_positive hrp)).le.trans hbuf_re
    rcases additiveLabel_cover hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α with hcent | (hp | habs)
    · exact (h₁_bd idx sign j α hα (Or.inl hcent) w hw z hz admitted hr1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre_nn)
    · exact (h₂_bd idx sign j α hα hp w hw z hz admitted hr2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hre_nn)
    · exact (h₁_bd idx sign j α hα (Or.inr habs) w hw z hz admitted hr1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hre_nn)
  have hbg_side : ∀ idx sign (j : Fin m) (α : Space j.val) l,
      RequestedBackgroundLabel L sign j α l →
      ∀ w ∈ L.derivatives, ∀ z,
        z ∈ ((Tf.test idx).geometry.room sign j).belowSide →
        H.Ready (Tf.test idx).path z.re →
        logPlusNorm (((Ev idx).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤
          g L * (((Tf.test idx).geometry.determination sign j).scale j z).re := by
    intro idx sign j α l hreq w hw z hz hr
    have hr3 : H₃.Ready (Tf.test idx).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    obtain ⟨hLj1, hbuf_re⟩ := belowSide_scale_re_lower_local (Tf.test idx) (Tf.geometry_bound idx) hz
    have hre_nn : 0 ≤ (((Tf.test idx).geometry.determination sign j).scale j z).re := by
      have hrp : 0 < Real.rpow ((Tf.test idx).path.referenceLog j z.re)
          ((Tf.test idx).geometry.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
      exact (div_pos (Real.exp_pos _) (mul_pos Tf.commonBound_positive hrp)).le.trans hbuf_re
    exact (h₃_bd idx sign j α l hreq w hw z hz hr3).trans
      (mul_le_mul_of_nonneg_right hg1 hre_nn)
  obtain ⟨U, hU, ready, domain⟩ := covered.growthWindow H hH_expr
  refine ⟨U, hU, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro idx sign j α w hw z hz
    exact (hraw_side idx sign j α hz.2.requestedMainLabel w hw z hz.1.1
      (domain ⟨w, hw⟩ idx sign j α z hz) (ready idx _ hz.1.2)).trans
      (le_add_of_nonneg_right (mul_nonneg hg0 (enteringExceptional_nonneg_local j)))
  · intro idx sign j α w hw z hz demand
    have below := BandRoom.fringe_subset_belowSide _ hz.1
    exact hraw_side idx sign j α demand.requestedMainLabel w hw z below
      (domain ⟨w, hw⟩ idx sign j α z ⟨⟨below, hz.2⟩, demand⟩) (ready idx _ hz.2)
  · intro idx sign j α l hreq w hw z hz time _
    exact (hbg_side idx sign j α l hreq w hw z hz (ready idx _ time)).trans
      (le_add_of_nonneg_right (mul_nonneg hg0 (enteringExceptional_nonneg_local j)))
  · intro idx sign j α l hreq w hw z hz time _
    exact hbg_side idx sign j α l hreq w hw z
      (BandRoom.fringe_subset_belowSide _ hz) (ready idx _ time)

theorem additivePrefix_roomGrowth (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      RawRoomGrowthOn T E' (additiveLabelPresent X G word (additivePrefixData_mk hmodel X G word)) := by
  intro pd R' ι T seed E' hT hrooms hE
  refine rawRoomGrowthOn_of_cover_local T E'
    (P₁ := additiveLabelCentral hmodel X G word (additivePrefixData_mk hmodel X G word))
    (P₂ := additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word)) ?_
    (additiveCentral_roomGrowth hmodel X G word R' T E')
    (additivePrefix_afterLead_roomGrowth hmodel X G word R' T seed E' hT hrooms hE)
  intro sign j α ⟨hj0, hpres⟩
  by_cases hle : j.val ≤ (additiveOuterLeadNode hmodel G).val
  · exact Or.inl (Or.inr ⟨hpres, hle⟩)
  · exact Or.inr ⟨hj0, hpres, Nat.lt_of_not_ge hle⟩

/-- Use the same covered transitions for the dispersal as for the columns.
Source: 03-separation.tex:91–147, 04-calculus.tex:95–158 and 06-additive.tex:1300–1460. -/
theorem additivePrefix_transitions (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      EventuallyInThreshold T fun K H =>
        ∀ t (ht : t ∈ (additivePrefixPlan hmodel X G word pd R').working.transitions),
          ∃ U : UniformTransition T E' t H K,
            U.truncation =
              (additivePrefixPlan hmodel X G word pd R').truncation t ht :=
  additivePrefix_columnTransitions hmodel X G word

/-- Use the same covered sources for the dispersal as for the columns.
Source: 03-separation.tex:91–147, 04-calculus.tex:95–158 and 06-additive.tex:1300–1460. -/
theorem additivePrefix_sources (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) :
    let pd := additivePrefixData_mk hmodel X G word
    ∀ (R' : PacketRequest m n k b) {ι : Type}
      (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word pd R').working ι)
      (seed E' : ∀ i, PacketEvaluation
        ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G))
        (T.test i)),
      T.Covers (additivePrefixPlan hmodel X G word pd R').comparisons →
      (∀ i, ChartTestRooms (additiveChartExtension G) (T.test i)) →
      (∀ i, ChartReevaluation (additivePrefixJet hmodel X G word pd)
        (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) →
      PacketFamilyCoverage T seed →
      EventuallyInThreshold T fun K H =>
        Nonempty (RawSourceBounds T E' H K
          (fun i sign r _ => chartNormalization (E' i) sign r)) :=
  additivePrefix_columnSources hmodel X G word

end Hilbert16.AdditiveA
