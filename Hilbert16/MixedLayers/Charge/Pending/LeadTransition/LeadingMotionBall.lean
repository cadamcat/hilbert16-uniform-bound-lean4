import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockMotion
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.DetuningClock
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.EvaluatedExtractionBall
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.EventuallyInnerRealMargin
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Extraction domains and inner real detuning on a common motion ball -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Enlarging the positive motion constant decreases its polynomial radius. -/
theorem polynomial_motion_radius_le {C D W ε : ℝ} {p : ℕ}
    (hD : 0 < D) (hDC : D ≤ C) (hW : 0 < W) (hε : 0 ≤ ε) :
    ε / (C * W) ^ p ≤ ε / (D * W) ^ p := by
  exact div_le_div_of_nonneg_left hε (pow_pos (mul_pos hD hW) p)
    (pow_le_pow_left₀ (mul_nonneg hD.le hW.le)
      (mul_le_mul_of_nonneg_right hDC hW.le) p)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A single polynomial ball retains every required extraction domain, the ordinary box,
bounded full clock motion and the strict inner real detuning. -/
theorem leading_motion_extraction_ball (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (hpre : t.prefixValues = 0) :
    ∃ C₀ ε₀ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re → ∀ W, 1 ≤ W →
        (∀ l, mixedLeadNode A ≤ l → ‖flagScales X.extension ((T.test i).input z) l‖ ≤ W) →
        ∀ x ∈ Metric.ball ((T.test i).input z) (ε₀ / (C₀ * W) ^ (m + 1)),
          complexOrdinaryPart x ∈ X.boxRoom ∧
          (∀ c ∈ ((X.plan array R).truncation t ht).terms, ∀ hν : 0 ≤ c / mixedLeadCoeff A,
            ∀ j : ℕ, x ∈ (X.pres (c / mixedLeadCoeff A) hν).extractDomain j) ∧
          (∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < (max 0 t.budget + 1) / mixedLeadCoeff A →
            ∀ j : ℕ, x ∈ (X.pres ν hν).extractDomain j) ∧
          ‖(X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1‖ ≤ clockMotionMass A 0 ∧
          ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
            ((X.data.point ((T.test i).input z)).1.2 -
              (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1)‖ ≤ detuningMotionMass A c₀ ∧
          |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| <
            X.passage.ratioRadius * ((X.data.point x).1.1).re := by
  obtain ⟨Cm, hCm, hmotion⟩ := X.point_motion
  obtain ⟨Ce, ε, hCe, hε, hε1, He, hHec, hHe⟩ := evaluated_retained_extraction_ball X array R
    t ht hj hpre T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨Hr, hHrc, hHr⟩ := eventually_leading_inner_real_detuning_after_motion X array R T seed E' hE
    t ht hpres hj (clockMotionMass A 0) (detuningMotionMass A c₀)
  let C₀ := max Ce Cm
  let H : RateThreshold m := ⟨He.comparisons ++ Hr.comparisons⟩
  refine ⟨C₀, ε, hCe.trans (le_max_left _ _), hε, hε1, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases hHec e he with ⟨j, hej⟩ | ⟨j, l, hjl, hejl⟩
      · obtain ⟨q, hq, hqe⟩ := T.logarithm_comparisons j
        exact ⟨q, hq, hej.trans hqe.symm⟩
      · obtain ⟨q, hq, hqe⟩ := T.gap_comparisons j l hjl
        exact ⟨q, hq, hejl.trans hqe.symm⟩
    · exact hHrc e he
  intro i z hz hready W hW hZ x hx
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hreadyE : He.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_left _ he)
  have hreadyR : Hr.Ready (T.test i).path z.re :=
    fun e he => hready e (List.mem_append_right _ he)
  have hxE : x ∈ Metric.ball ((T.test i).input z) (ε / (Ce * W) ^ (m + 1)) :=
    (Metric.ball_subset_ball (polynomial_motion_radius_le (zero_lt_one.trans_le hCe)
      (le_max_left Ce Cm) hWpos hε.le)) hx
  let ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i).errorFromStart :=
    { E' i with }
  obtain ⟨hbox, hchild, hroot⟩ := hHe (T.test i).errorFromStart ev (T.geometry_bound i)
    ((T.buffer_bound i).trans (le_max_left _ _))
    ((T.polylog_bound i).trans (le_max_right _ _)) (T.errorFromStart_error_le i) t.sign z
    (by simpa only [hj, PacketTest.errorFromStart_room] using hz) hreadyE W hW hZ x hxE
  have hOrd : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hOrdBall : complexOrdinaryPart ((T.test i).input z) ∈
      Metric.ball (fun l => (b l : ℂ)) X.radius := by
    rw [hOrd]
    exact (X.boxRoom_sub (original_room_ordinary_mem_box X array R (T.test i) hz.1)).1.2
  have hxM : ‖x - (T.test i).input z‖ < ε / (Cm * W) ^ (m + 1) := by
    have hnorm : ‖x - (T.test i).input z‖ < ε / (C₀ * W) ^ (m + 1) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    exact hnorm.trans_le (polynomial_motion_radius_le (zero_lt_one.trans_le hCm)
      (le_max_right Ce Cm) hWpos hε.le)
  obtain ⟨_, _, _, ho, hs⟩ := hmotion (mixedLeadNode A) W ε hW hε hε1
    ((T.test i).input z) x hOrdBall hZ hxM
  have hfull := full_clock_norm_motion X ((T.test i).input z) x hε.le ho hs
  have hL : ‖(X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1‖ ≤ clockMotionMass A 0 :=
    hfull.1.trans (by simpa using mul_le_mul_of_nonneg_left hε1 (clockMotionMass_pos A 0).le)
  have hmass : 0 ≤ detuningMotionMass A c₀ :=
    add_nonneg (clockMotionMass_pos A 1).le (mul_nonneg (abs_nonneg _) (clockMotionMass_pos A 0).le)
  have hdet : ‖((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
      ((X.data.point ((T.test i).input z)).1.2 -
        (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1)‖ ≤ detuningMotionMass A c₀ :=
    hfull.2.2.trans (by simpa using mul_le_mul_of_nonneg_left hε1 hmass)
  refine ⟨hbox, hchild, hroot, hL, hdet, hHr i z hz hreadyR x ?_ ?_⟩
  · simpa only [Complex.sub_re] using (Complex.abs_re_le_norm
      ((X.data.point x).1.1 - (X.data.point ((T.test i).input z)).1.1)).trans hL
  · simpa only [Complex.sub_re] using (Complex.abs_re_le_norm
      (((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1) -
        ((X.data.point ((T.test i).input z)).1.2 -
          (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1))).trans hdet

end Hilbert16.MixedLayers.ChargeLeadTransition
