import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Charge.ChartBounds
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ArgumentMotion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
/-! # Small charge arguments under bounded motion at the leading node -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Every argument of a requested charge is uniformly small at all points reached by unit motion
of the late scales. The ordinary factors are bounded independently of their values at the centre. -/
theorem arguments_small_after_motion (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (ν : ℝ) (hν : 0 ≤ ν)
    (hlab : ∃ l : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel l.1 l.2 ∧ mixedLeadCharge A l.2.2 = ν)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working,
        ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign z, z ∈ (T.geometry.room sign (mixedLeadNode A)).domain → H.Ready T.path z.re →
          ∀ x : ComplexSpace (n + k),
            complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) →
            (∀ l, mixedLeadNode A ≤ l →
              ‖flagScales X.extension x l - flagScales X.extension (T.input z) l‖ ≤ 1) →
            ∀ s, ‖(X.pres ν hν).argument s x‖ ≤ δ := by
  classical
  let P := X.rawPres ν hν
  let Q : FlagPresentation X.extension :=
    { P with factor := fun _ _ => 1, factor_analytic := fun _ => analyticOnNhd_const }
  obtain ⟨Kf, hKf⟩ := X.exists_factor_bound ν hν
  let Kbound := max 1 Kf
  have hKbound : 0 < Kbound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let mass : ℝ := ∑ s : Fin P.count, ∑ l : Fin m, |P.exponent s l|
  have hmass : ∀ s : Fin P.count, (∑ l : Fin m, |P.exponent s l|) ≤ mass := by
    intro s
    exact Finset.single_le_sum (f := fun s => ∑ l : Fin m, |P.exponent s l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hsmall : 0 < δ / (Kbound * Real.exp mass) :=
    div_pos hδ (mul_pos hKbound (Real.exp_pos _))
  obtain ⟨lab, hlab, hcharge⟩ := hlab
  have hside := X.requested_sideWeight array R' hlab
  have hlw : X.labelWeight lab = (X.pres ν hν).sideWeight := by
    subst hcharge
    simp only [MixedChargeChart.labelWeight, dif_pos hν]
  rw [hlw] at hside
  have hQfactor : ∀ (T : PacketTest F n b (X.plan array R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain → ∀ s, ‖Q.factor s (T.ordinary.value z)‖ ≤ 1 := by
    intro T sign j z hz s
    change ‖(1 : ℂ)‖ ≤ 1
    norm_num
  have hQside : ∀ s (h : flagFirstIndex (Q.exponent s) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (Q.exponent s), h⟩ then 0
        else Q.exponent s l / Q.exponent s ⟨flagFirstIndex (Q.exponent s), h⟩| ≤
          (X.plan array R').working.minimumSideWeight := by
    intro s h
    exact (FlagPresentation.le_sideWeight (X.pres ν hν) s h).trans hside
  obtain ⟨H, hHc, hH⟩ := presentation_argument_small Q (X.plan array R').working 1
    hQfactor hQside M p ε hsmall
  refine ⟨H, hHc, ?_⟩
  intro T hT hM hb hp hε sign z hz hReady x hx hmove s
  have hbefore : ∀ l : Fin m, l < mixedLeadNode A → P.exponent s l = 0 :=
    X.exponent_before ν hν s
  have hnotEarly : ¬ Q.Early (mixedLeadNode A).val s :=
    not_lt_of_ge (firstIndex_ge_of_zero_before (P.exponent s) (mixedLeadNode A) hbefore)
  have hshift := hH T hT hM hb hp hε sign (mixedLeadNode A) z hz hReady s hnotEarly
  have hQargument : Q.argument s (T.input z) =
      flagShiftFrom X.extension 0 (P.exponent s) (T.input z) := by
    change flagShiftFrom X.extension 0 (P.exponent s) (T.input z) * 1 = _
    exact mul_one _
  rw [hQargument] at hshift
  have hfactor : ‖P.factor s (complexOrdinaryPart x)‖ ≤ Kbound :=
    (hKf _ hx s).trans (le_max_right _ _)
  exact argument_small_of_motion P s (mixedLeadNode A) (T.input z) x Kbound mass δ
    hKbound (hmass s) hbefore hmove hshift hfactor

end Hilbert16.MixedLayers.ChargeLeadTransition
