import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ExtractBallScaled
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.BallFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.Coefficients
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall.Near
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.MatchesFinite
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

set_option maxHeartbeats 1600000 in
/-- On meromorphic bands the Cauchy radius and value bound retain a finite pole loss. All constants precede the bin and the positive separation parameter. Source: `08-mixed.tex:553–570,607–610,646–675,1299–1303`. -/
theorem smallPreChart_prefix_pole_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (j : Fin m) (α : Space j.val),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∀ (hν : 0 ≤ weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α),
            ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ) (c : ℝ) (N : ℕ),
              1 ≤ C₀ ∧
                0 < ε₀ ∧
                  0 ≤ M ∧
                    0 ≤ c ∧
                      ∀ (p : ℤ) (W s delta : ℝ),
                        1 ≤ W →
                          0 ≤ s →
                            0 < delta →
                              delta ≤ 1 →
                                ∀
                                  x₀ ∈
                                    (((smallBasePres g (fastChartData A)
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  hν).withRoomValue
                                              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                false p)
                                              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                false p)
                                              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                (weightedCharge (g.leadingNode 0)
                                                  (g.leadingCoeff 0) α)
                                                false p)
                                              (AnalyticOnNhd.mono
                                                (smallValue_analytic_wide G g I κ word
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  false p)
                                                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  false p))).restrictBall
                                          κ.radius κ.radius_pos).extractDomain
                                      j.val,
                                  binModulus (fastExtension D) g.ratioNode x₀ ∈ binRange p →
                                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                                      (∀ (l : Fin m), j ≤ l → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
                                        (fastPoleRatio g (fastExtension D)).Regular
                                            ((smallBasePres g (fastChartData A)
                                                  (weightedCharge (g.leadingNode 0)
                                                    (g.leadingCoeff 0) α)
                                                  hν).pointAt
                                              j.val x₀) →
                                          poleRatioSector (smallPoleInverseRadius S (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α))
                                              ((fastPoleRatio g (fastExtension D)).value
                                                ((smallBasePres g (fastChartData A)
                                                      (weightedCharge (g.leadingNode 0)
                                                        (g.leadingCoeff 0) α)
                                                      hν).pointAt
                                                  j.val x₀)) →
                                            (smallPoleLattices S
                                                    (weightedCharge (g.leadingNode 0)
                                                      (g.leadingCoeff 0) α)).Separated
                                                ((fastPoleRatio g (fastExtension D)).value
                                                  ((smallBasePres g (fastChartData A)
                                                        (weightedCharge (g.leadingNode 0)
                                                          (g.leadingCoeff 0) α)
                                                        hν).pointAt
                                                    j.val x₀))
                                                delta →
                                              AnalyticOnNhd ℂ
                                                  (((smallBasePres g (fastChartData A)
                                                            (weightedCharge (g.leadingNode 0)
                                                              (g.leadingCoeff 0) α)
                                                            hν).withRoomValue
                                                        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                          (weightedCharge (g.leadingNode 0)
                                                            (g.leadingCoeff 0) α)
                                                          false p)
                                                        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                          (weightedCharge (g.leadingNode 0)
                                                            (g.leadingCoeff 0) α)
                                                          false p)
                                                        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                          (weightedCharge (g.leadingNode 0)
                                                            (g.leadingCoeff 0) α)
                                                          false p)
                                                        (AnalyticOnNhd.mono
                                                          (smallValue_analytic_wide G g I κ word
                                                            (weightedCharge (g.leadingNode 0)
                                                              (g.leadingCoeff 0) α)
                                                            false p)
                                                          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                            (weightedCharge (g.leadingNode 0)
                                                              (g.leadingCoeff 0) α)
                                                            false p))).extract
                                                    j.val (LT.lt.le j.isLt) α)
                                                  (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta)) ∧
                                                ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s delta),
                                                  ‖((smallBasePres g (fastChartData A)
                                                                (weightedCharge (g.leadingNode 0)
                                                                  (g.leadingCoeff 0) α)
                                                                hν).withRoomValue
                                                            (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                                                              (weightedCharge (g.leadingNode 0)
                                                                (g.leadingCoeff 0) α)
                                                              false p)
                                                            (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                                                              (weightedCharge (g.leadingNode 0)
                                                                (g.leadingCoeff 0) α)
                                                              false p)
                                                            (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                                                              (weightedCharge (g.leadingNode 0)
                                                                (g.leadingCoeff 0) α)
                                                              false p)
                                                            (AnalyticOnNhd.mono
                                                              (smallValue_analytic_wide G g I κ word
                                                                (weightedCharge (g.leadingNode 0)
                                                                  (g.leadingCoeff 0) α)
                                                                false p)
                                                              (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                                                                (weightedCharge (g.leadingNode 0)
                                                                  (g.leadingCoeff 0) α)
                                                                false p))).extract
                                                        j.val (LT.lt.le j.isLt) α x‖ ≤
                                                    M * W ^ N * delta⁻¹ ^ N * Real.exp (c * s) := by
  classical
  intro j α _ hjk hν
  let ν := weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α
  let B := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  obtain ⟨C₀, ε₀, K₁, U, ca, hC₀, hε₀, hK₁, hU, hca, hfacts⟩ :=
    SmallPrefixPoleBall.ball_facts g κ ν hν
  have hcoeffAll := fun β : Fin B.count → ℕ =>
    SmallPrefixPoleBall.coefficient_bound g G I κ word ν hν
      β
  choose Mβ Nβ hMβ hcoef using hcoeffAll
  have hfin := B.matches_finite j.val (LT.lt.le j.isLt) α
  let Nmax := hfin.toFinset.sup Nβ
  let N := Nmax + 1
  let Mb := fun β => Mβ β * (2 * U) ^ Nmax
  obtain ⟨M, cb, hM, hcb, hball⟩ := B.extract_ball_of_scaled_bounds j.val (LT.lt.le j.isLt) α K₁ Mb
  let c := ca + cb
  have hc : 0 ≤ c := by dsimp [c]; linarith
  refine ⟨C₀, ε₀, M, c, N, hC₀, hε₀, hM, hc, ?_⟩
  intro p W s δ hW hs hδ hδ1 x₀ hx₀ hbin hscale hre _hreg hsector hsep
  have hW0 : 0 < W := by linarith
  have hslots : ∀ t, ‖(B.pointAt j.val x₀).1 t‖ ≤ κ.slot := fun t => (hx₀.2.1.2.2.1 t).le
  have hx₀o : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius := hx₀.1.2
  have hj : j.val ≤ g.ratioNode.val := Fin.le_iff_val_le_val.mp hjk
  have hscale' : ∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W :=
    fun l hl => hscale l (Fin.le_iff_val_le_val.mpr hl)
  have hre' : ∀ l : Fin m, j.val ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s :=
    fun l hl => hre l (Fin.le_iff_val_le_val.mpr hl)
  have hrle : poleCauchyRadius m N C₀ ε₀ c W s δ ≤ poleCauchyRadius m N C₀ ε₀ ca W s δ := by
    unfold poleCauchyRadius
    gcongr
    dsimp [c]
    nlinarith
  have hxfacts := fun x (hx : x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ)) =>
    hfacts N (by dsimp [N]; omega) j.val hj p W s δ hW hs hδ hδ1 x₀ hx₀o hslots hbin
      hscale' hre' hsector hsep x (Metric.ball_subset_ball hrle hx)
  have hUW : 1 ≤ U * W := one_le_mul_of_one_le_of_one_le hU hW
  have hwide : ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ),
      B.pointAt j.val x ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p := by
    intro x hx
    obtain ⟨hxb, hslot, hinv, hbig, hsec, hlow, hup, hsepx, -, -⟩ := hxfacts x hx
    exact (SmallPrefixPoleBall.near_room g κ I ν p (U * W) (δ / 2) hUW (by positivity) (by linarith)
      (B.pointAt j.val x) (B.pointAt j.val x) hxb hslot hinv hbig hsec hlow hup hsepx rfl rfl
      (fun t => by rw [sub_self, norm_zero]; positivity [κ.slot_pos])).1
  let Λ := W ^ Nmax * δ⁻¹ ^ Nmax
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  obtain ⟨han, hbd⟩ := hball
    (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
    (smallValue_analytic_wide G g I κ word ν false p)
    (Metric.ball x₀ (poleCauchyRadius m N C₀ ε₀ c W s δ)) s Λ hs (by dsimp [Λ]; positivity)
    (fun x hx => ⟨κ.ball_inside (Metric.closedBall_subset_ball (by nlinarith [κ.radius_pos]) (hxfacts x hx).1), hwide x hx⟩)
    (fun β hmatch x hx => by
      obtain ⟨hxb, hslot, hinv, hbig, hsec, hlow, hup, hsepx, -, -⟩ := hxfacts x hx
      have hlate : ¬ B.Early j.val Q.inverseSlot :=
        smallNeighbour_inverse_late g ν hν j.val (hj.trans (Fin.le_iff_val_le_val.mp g.ratio_lt_retirement.le))
      have hβ0 : β Q.inverseSlot = 0 := hmatch.1 Q.inverseSlot hlate
      have h := hcoef β hβ0 p (U * W) (δ / 2) hUW (by positivity) (by linarith)
        (B.pointAt j.val x) hxb hslot hinv hbig hsec hlow hup hsepx
      have hle : Nβ β ≤ Nmax := Finset.le_sup ((Set.Finite.mem_toFinset hfin).2 hmatch)
      let X := 2 * U * W * δ⁻¹
      have hX1 : 1 ≤ X := by
        have h2 : 1 ≤ 2 * U * W := by nlinarith
        exact one_le_mul_of_one_le_of_one_le h2 hδinv
      have hpow : (U * W) ^ Nβ β * (δ / 2)⁻¹ ^ Nβ β = X ^ Nβ β := by
        rw [← mul_pow]
        congr 1
        dsimp [X]
        field_simp
      have hXeq : X ^ Nmax = (2 * U) ^ Nmax * Λ := by
        dsimp [X, Λ]
        rw [mul_pow, mul_pow]
        ring
      calc ‖smallTaylorCoeff (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
            (B.pointAt j.val x) β‖ ≤ Mβ β * X ^ Nβ β := by simpa only [mul_assoc, hpow] using h
        _ ≤ Mβ β * X ^ Nmax := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hle) (hMβ β)
        _ = Λ * Mb β := by rw [hXeq]; dsimp [Mb]; ring)
    (fun x hx => (hxfacts x hx).2.2.2.2.2.2.2.2.1)
    (fun x hx => (hxfacts x hx).2.2.2.2.2.2.2.2.2)
  refine ⟨han, fun x hx => (hbd x hx).trans ?_⟩
  have hNle : Nmax ≤ N := by dsimp [N]; omega
  calc Λ * M * Real.exp (cb * s) ≤ Λ * M * Real.exp (c * s) := by
        gcongr
        dsimp [c]
        nlinarith
    _ = M * W ^ Nmax * δ⁻¹ ^ Nmax * Real.exp (c * s) := by dsimp [Λ]; ring
    _ ≤ M * W ^ N * δ⁻¹ ^ N * Real.exp (c * s) := by
        gcongr

end Hilbert16.MixedLayers
