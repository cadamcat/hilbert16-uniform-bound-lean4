import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockMotion
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.EventuallyNormClockValues
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilySectorPower
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LeadingRealClockBall
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-! # Complete expansion domains on polynomial balls at leading fringes -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Every original leading fringe has one explicit polynomial ball contained in the inner
central and extraction domains, with all clock inequalities needed for the charge expansion. -/
theorem leading_expansion_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) (L₀ : ℝ) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        ∀ x ∈ Metric.ball ((T.test i).input z)
          (ε₀ / (C₀ * Real.exp ((T.test i).path.referenceLog t.band z.re + 1)) ^ (m + 1)),
          complexOrdinaryPart x ∈ X.boxRoom ∧
          (∀ c ∈ ((X.plan array R).truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
            ∀ j : ℕ, x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain j) ∧
          (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
            ∀ j : ℕ, x ∈ (X.pres ν hν).extractDomain j) ∧
          x ∈ mixedCentralDomain X.passage X.data ∧
          L₀ ≤ ((X.data.point x).1.1).re ∧
          ‖(X.data.point x).1.1‖ ≤ ((X.data.point x).1.1).re ^ 2 ∧
          ‖(X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1‖ ≤
            X.detuningRadius t * ‖(X.data.point x).1.1‖ ∧
          |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| ≤
            X.detuningRadius t * ((X.data.point x).1.1).re ∧
          (t.budget + 1 / 2) * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re ≤
            ((max 0 t.budget + 1) / mixedLeadCoeff A - 1 / (8 * mixedLeadCoeff A)) *
              ((X.data.point x).1.1).re := by
  let δ := min X.passage.ratioRadius (X.detuningRadius t)
  have hδ : 0 < δ := lt_min X.passage.ratioRadius_positive (X.detuningRadius_pos t)
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε1, Hr, hHrc, hHr⟩ :=
    leading_real_clock_ball X array R T seed E' hE t ht hpres hj hpre
      (max L₀ (X.passage.threshold + 1))
  obtain ⟨K₀, hK₀, Hn, hHnc, hHn⟩ := eventually_norm_clock_values X array R T E' t hj
    (clockMotionMass A 0) (detuningMotionMass A c₀) δ hδ
  obtain ⟨Hp, hHpc, hHp⟩ := eventually_family_sector_power T (mixedLeadCoeff A / 2)
    K₀ X.passage.slope (div_pos (mixedLeadCoeff_pos A) (by norm_num)) hK₀ X.passage.slope_positive.le
  let H : RateThreshold m := ⟨Hr.comparisons ++ (Hn.comparisons ++ Hp.comparisons)⟩
  refine ⟨C₀, ε₀, hC₀, hε₀, hε1, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHrc e he
    · rcases List.mem_append.mp he with he | he
      · exact hHnc e he
      · exact hHpc e he
  intro i z hz hready x hx
  have hreadyR : Hr.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hreadyN : Hn.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he))
  have hreadyP : Hp.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he))
  obtain ⟨hbox, hchild, hroot, hmL, hmH, hinner, hfloor, hlead, hredet, henergy⟩ :=
    hHr i z hz hreadyR x hx
  obtain ⟨_, hupp, hdet, hratio⟩ := hHn i z hz hreadyN x hmL hmH
  obtain ⟨hsector, hpower⟩ := hHp i t.sign t.band z hz hreadyP (X.data.point x).1.1 hlead hupp
  have hcentral : x ∈ mixedCentralDomain X.passage X.data := by
    have hbox1 : (X.data.point x).2 ∈ mixedCoefficientBox S (mixedTreeSize G).amplitude
        (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius := (X.boxRoom_sub hbox).2
    refine ⟨(X.boxRoom_sub hbox).1.1, ⟨⟨?_, hsector⟩, ?_, hinner⟩, ?_⟩
    · have h := (le_max_right L₀ (X.passage.threshold + 1)).trans hfloor
      linarith
    · exact hratio.trans_le (min_le_left _ _)
    · exact ⟨hbox1.1.trans_le (by linarith [(mixedTreeSize G).amplitude_positive]),
        hbox1.2.1.trans_le (by linarith [(mixedTreeSize G).amplitude_positive]),
        hbox1.2.2.1.trans_le (by linarith [(mixedTreeSize G).input_positive]),
        hbox1.2.2.2.trans_le (by linarith [(mixedTreeSize G).parameter_positive])⟩
  have hdet' : ‖(X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1‖ ≤
      X.detuningRadius t * ‖(X.data.point x).1.1‖ := by
    apply hdet.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hmin : δ ≤ X.detuningRadius t := min_le_right _ _
    linarith
  exact ⟨hbox, hchild, hroot, hcentral, (le_max_left _ _).trans hfloor,
    hpower, hdet', hredet, henergy⟩

end Hilbert16.MixedLayers.ChargeLeadTransition
