import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.NormalizationPointGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.RawPointGrowth
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.SourceDominance
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
/-!
# The fixed losses at the cutoff sources of the additive prefix data

At a point of band `j` beyond a threshold and a cutoff node `r` of the band, the simple cost
`U = exp (Re f_r)` dominates every fixed loss: `U` itself is large, and the logarithmic sizes of the
requested raws on the rooms of their own bands, of the normalizations of the band, and of the current
scales of every band room containing the point are `o (U)`. This is the source dominance
`U / |Z_j| → ∞` of the four cases of the source, together with the raw growth on the bands and the
fringe comparison for the scales of earlier bands (`04-calculus.tex:455–489`).
Source: `06-additive.tex:1458–1518`; `04-calculus.tex:455–489`; `03-separation.tex:174–205`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At every ready point of a band room and every cutoff node of the band, the simple cost of the
node dominates the fixed losses of the request with one vanishing modulus: the cost is large, the
requested raws on their own rooms, the band normalizations and the current scales of the band rooms
containing the point have logarithmic size at most the modulus times the cost.
Source: `06-additive.tex:1458–1518`; `04-calculus.tex:455–489`; `03-separation.tex:174–205`. -/
theorem additivePrefix_weightedSourceLosses (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i)) :
    EventuallyInThreshold T fun K H => ∃ loss : VanishingModulus,
      ∀ i sign (j r : Fin m), r ∈ cutoffNodes F j → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        (1 ≤ loss.value z.re *
            Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re) ∧
        (∀ sign' α',
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α' →
          ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
          z ∈ (E' i).lossDomain sign' α' →
            logPlusNorm (((E' i).raw sign' α').jet w' z) ≤ loss.value z.re *
              Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re) ∧
        (∀ r_n (_ : r_n ∈
            (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations),
          r_n.band = j →
          ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
            logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z) ≤ loss.value z.re *
              Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re) ∧
        (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
          |(((T.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
            loss.value z.re *
              Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re + K) := by
  classical
  -- the side weights of the plan dominate the dependent rows
  have hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight := by
    intro i u hu
    let Pinit := buildInitialPlan_local
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) R'
    have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
      le_max_right _ _
    have hwbounds := additivePrefixSideWeight_bounds hmodel X G word Pinit.working
      (hwplan.trans (T.test i).side_weight_guard)
    exact hwbounds.2.2.2.2.1 u hu
  obtain ⟨ψ, H₁, hH₁, hgeo⟩ := chart_sourceDominance (additiveChartExtension G) T hrooms hside
  obtain ⟨Ar, Br, hAr, hBr, H₂, hH₂, hrg⟩ :=
    additivePrefix_rawPointGrowth hmodel X G word R' T seed E' hT hrooms hE
  obtain ⟨An, Bn, hAn, hBn, H₃, hH₃, hng⟩ :=
    additivePrefix_normalizationPointGrowth hmodel X G word R' T seed E' hrooms hE
  set c : ℝ := Ar + An + (Br + Bn) * m + 1 with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ (Br + Bn) * (m : ℝ) := mul_nonneg (add_nonneg hBr hBn) (Nat.cast_nonneg _)
    linarith
  let loss : VanishingModulus :=
    { value := fun u => c * ψ.value u
      nonnegative := fun u => mul_nonneg (by linarith) (ψ.nonnegative u)
      tends_zero := by simpa using ψ.tends_zero.const_mul c }
  refine ⟨0, ⟨(H₁.comparisons ++ H₂.comparisons) ++ H₃.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hH₁ e he
      · exact hH₂ e he
    · exact hH₃ e he
  intro K H hK hH
  have hH₁' : ∀ e ∈ H₁.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ (List.mem_append_left _ he))
  have hH₂' : ∀ e ∈ H₂.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ (List.mem_append_right _ he))
  have hH₃' : ∀ e ∈ H₃.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ he)
  refine ⟨loss, ?_⟩
  intro i sign j r hr z hz hready
  set S := flagScales (additiveChartExtension G) ((T.test i).input z) with hS
  have hU : Real.exp (((T.test i).geometry.determination sign j).logarithm r z).re = ‖S r‖ := by
    rw [hS, flagScales_input_eq_scale (additiveChartExtension G) (T.test i) hz
      ((hrooms i).1 sign j z hz) r, BandDetermination.scale, Complex.norm_exp]
  rw [hU]
  obtain ⟨h1, hsc⟩ := hgeo H hH₁' i sign j r hr z hz hready
  have hψU : 0 ≤ ψ.value z.re * ‖S r‖ := by linarith
  -- the scale mass of a room containing the point
  have hmass : ∀ (sign' : Bool) (j' : Fin m), z ∈ ((T.test i).geometry.room sign' j').domain →
      chartScaleMass (additiveChartExtension G) ((T.test i).input z) j'.val ≤
        m * (ψ.value z.re * ‖S r‖) := by
    intro sign' j' hz'
    unfold chartScaleMass
    calc (∑ l ∈ Finset.univ.filter (fun l : Fin m => j'.val ≤ l.val),
          (|(S l).re| + logPlusNorm (S l)))
        ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin m => j'.val ≤ l.val), ψ.value z.re * ‖S r‖ :=
          Finset.sum_le_sum fun l hl =>
            hsc sign' j' l (Fin.le_def.mpr (Finset.mem_filter.mp hl).2) hz'
      _ = ((Finset.univ.filter (fun l : Fin m => j'.val ≤ l.val)).card : ℝ) *
            (ψ.value z.re * ‖S r‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (ψ.value z.re * ‖S r‖) := by
          gcongr
          have := Finset.card_le_univ (Finset.univ.filter (fun l : Fin m => j'.val ≤ l.val))
          simp only [Fintype.card_fin] at this
          exact_mod_cast this
  have hlossU : loss.value z.re * ‖S r‖ = c * (ψ.value z.re * ‖S r‖) := by
    show c * ψ.value z.re * ‖S r‖ = _
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlossU]
    nlinarith
  · intro sign' α' hα' w' hw' hz'
    have hgrow := hrg H hH₂' i sign j z hz hready sign' α' hα' w' hw' hz'
    have hm : chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val ≤
        m * (ψ.value z.re * ‖S r‖) := by
      by_cases hlt : α'.1.val < m
      · exact hmass sign' ⟨α'.1.val, hlt⟩
          ((E' i).mem_room_of_mem_lossDomain hlt hz')
      · have h0 : chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val = 0 := by
          unfold chartScaleMass
          refine Finset.sum_eq_zero fun l hl => ?_
          exact absurd (lt_of_le_of_lt (Finset.mem_filter.mp hl).2 l.isLt) hlt
        rw [h0]
        exact mul_nonneg (Nat.cast_nonneg _) hψU
    rw [hlossU]
    calc logPlusNorm (((E' i).raw sign' α').jet w' z)
        ≤ Ar + Br * chartScaleMass (additiveChartExtension G) ((T.test i).input z) α'.1.val := hgrow
      _ ≤ Ar * (ψ.value z.re * ‖S r‖) + Br * (m * (ψ.value z.re * ‖S r‖)) := by
          gcongr
          nlinarith
      _ ≤ c * (ψ.value z.re * ‖S r‖) := by
          rw [hc]
          have : 0 ≤ An * (ψ.value z.re * ‖S r‖) := mul_nonneg hAn hψU
          have : 0 ≤ Bn * (m * (ψ.value z.re * ‖S r‖)) :=
            mul_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) hψU)
          nlinarith
  · intro r_n hr_n hband w' hw'
    have hz' : z ∈ ((T.test i).geometry.room sign r_n.band).domain := by rw [hband]; exact hz
    have hgrow := hng H hH₃' i sign r_n hr_n w' hw' z hz' hready
    have hm := hmass sign r_n.band hz'
    rw [hlossU]
    calc logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z)
        ≤ An + Bn * chartScaleMass (additiveChartExtension G) ((T.test i).input z) r_n.band.val :=
          hgrow
      _ ≤ An * (ψ.value z.re * ‖S r‖) + Bn * (m * (ψ.value z.re * ‖S r‖)) := by
          gcongr
          nlinarith
      _ ≤ c * (ψ.value z.re * ‖S r‖) := by
          rw [hc]
          have : 0 ≤ Ar * (ψ.value z.re * ‖S r‖) := mul_nonneg hAr hψU
          have : 0 ≤ Br * (m * (ψ.value z.re * ‖S r‖)) :=
            mul_nonneg hBr (mul_nonneg (Nat.cast_nonneg _) hψU)
          nlinarith
  · intro sign' j' l hjl hz'
    have heq : ((T.test i).geometry.determination sign' j').scale l z = S l := by
      rw [hS, flagScales_input_eq_scale (additiveChartExtension G) (T.test i) hz'
        ((hrooms i).1 sign' j' z hz') l]
    rw [heq, hlossU]
    have := hsc sign' j' l hjl hz'
    nlinarith

end Hilbert16.AdditiveA
