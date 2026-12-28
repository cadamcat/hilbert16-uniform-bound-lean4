import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastMechanismCost
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.Arith
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.Assembly
import Hilbert16.MixedLayers.Weighted.Pending.FastNeighbourClose.ShiftMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNoneBandExtract
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNext
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNormAt
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueTruncationDiff
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
/-!
# Neighbouring bins agree up to the mechanism's cost
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem sourceMechanism_none_band {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {j : Fin m}
    (hlead : g.leadingNode 1 < j) (hret : j.val < g.retirementNode.val + 1)
    (hnone : g.sourceMechanism j.val = none) :
    g.leadingNode 0 < j ∧ j.val ≤ g.ratioNode.val := by
  have hret' : j.val ≤ g.retirementNode.val := by omega
  have hnone' := hnone
  dsimp [MixedUnbalancedGeometry.sourceMechanism, otherMixedClock] at hnone'
  by_cases hfirst : g.leadingNode 1 < j ∧ j ≤ g.leadingNode 0 ∧ j ≤ g.ratioNode
  · simp [hfirst] at hnone'
  · by_cases hsecond : g.ratioNode < j ∧ j ≤ g.retirementNode
    · simp [hfirst, hsecond] at hnone'
    · have hjratio : j.val ≤ g.ratioNode.val := by
        by_contra h
        exact hsecond ⟨by omega, hret'⟩
      have hjratio' : j ≤ g.ratioNode := Fin.le_iff_val_le_val.mpr hjratio
      have hnot : ¬ j.val ≤ (g.leadingNode 0).val := by
        intro hj0
        exact hfirst ⟨hlead, Fin.le_iff_val_le_val.mpr hj0, hjratio'⟩
      exact ⟨Fin.lt_iff_val_lt_val.mpr (lt_of_not_ge hnot), hjratio⟩

private theorem sourceMechanism_after_ratio {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {j : Fin m}
    (hret : j.val < g.retirementNode.val + 1)
    (hafter : g.ratioNode.val < j.val) :
    g.sourceMechanism j.val = some (g.ratioNode, none) := by
  have hret' : j.val ≤ g.retirementNode.val := by omega
  have hnot : ¬ j.val ≤ g.ratioNode.val := not_le_of_gt hafter
  dsimp [MixedUnbalancedGeometry.sourceMechanism, otherMixedClock]
  simp [hafter, hret', hnot]

private theorem sourceMechanism_leading_band {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {j node other : Fin m}
    (hsource : g.sourceMechanism j.val = some (node, some other)) :
    node = g.leadingNode 1 ∧ other = g.leadingNode 0 ∧
      j.val ≤ (g.leadingNode 0).val ∧ j.val ≤ g.ratioNode.val := by
  dsimp [MixedUnbalancedGeometry.sourceMechanism, otherMixedClock] at hsource
  by_cases hfirst : g.leadingNode 1 < j ∧ j ≤ g.leadingNode 0 ∧ j ≤ g.ratioNode
  · simp [hfirst] at hsource
    rcases hsource with ⟨hnode, hother⟩
    subst node
    subst other
    exact ⟨rfl, rfl, Fin.le_iff_val_le_val.mp hfirst.2.1,
      Fin.le_iff_val_le_val.mp hfirst.2.2⟩
  · by_cases hsecond : g.ratioNode < j ∧ j ≤ g.retirementNode
    · simp [hfirst, hsecond] at hsource
    · simp [hfirst, hsecond] at hsource

private theorem sourceMechanism_ratio_band {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {j node : Fin m}
    (hsource : g.sourceMechanism j.val = some (node, none)) :
    node = g.ratioNode ∧ g.ratioNode.val < j.val ∧ j.val ≤ g.retirementNode.val := by
  dsimp [MixedUnbalancedGeometry.sourceMechanism, otherMixedClock] at hsource
  by_cases hfirst : g.leadingNode 1 < j ∧ j ≤ g.leadingNode 0 ∧ j ≤ g.ratioNode
  · simp [hfirst] at hsource
  · by_cases hsecond : g.ratioNode < j ∧ j ≤ g.retirementNode
    · have hnode : node = g.ratioNode := by
        simp [hfirst, hsecond] at hsource
        exact hsource.symm
      subst node
      exact ⟨rfl, Fin.lt_iff_val_lt_val.mp hsecond.1,
        Fin.le_iff_val_le_val.mp hsecond.2⟩
    · simp [hfirst, hsecond] at hsource

private theorem mixedOutputJet_zero_fun (C : MixedCertificate K S) (word : List (Fin a)) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      simp [mixedOutputJet, ih]

private theorem fastValue_zero_of_not_natural {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (aword : List (Fin a)) (ν : ℝ)
    (hν : ¬ ∃ r : ℕ, (r : ℝ) = ν) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage p y = 0 := by
  unfold fastValue
  have hshift : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν stage p y = fun _ => 0 := by
    funext v
    simp [fastValueShift, fastBaseValueAt, hν]
  rw [hshift]
  exact congrFun (mixedOutputJet_zero_fun C aword) 0

private theorem smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ : (Fin p → ℂ) × ComplexSpace n => (0 : ℂ)) y β = 0 := by
  simp [smallTaylorCoeff]

private theorem flagPresentation_extract_zero_of_value_zero
    {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => (0 : ℂ)) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    P.extract j hj α = fun _ => 0 := by
  classical
  funext x
  simp [FlagPresentation.extract, hP, smallTaylorCoeff_zero]

private theorem complexIndependentJet_zero_fun {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      simp [Hilbert16.Blueprint.complexIndependentJet, ih]

/-- Independent jets at a point depend only on the germ of the function there. -/
private theorem nb_jet_congr {d : ℕ} {f g : ComplexSpace d → ℂ} {O : Set (ComplexSpace d)}
    (hO : IsOpen O) (hfg : Set.EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot d), Set.EqOn (complexIndependentJet word f)
      (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[nhds z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact nb_jet_congr hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

/-- The Cauchy estimate at the centre of a ball, with the radius share `R / (|word| + 1)`. -/
private theorem nb_jet_of_ball {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d} {R M : ℝ} (hR : 0 < R)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R)) (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet word f x‖ ≤ M * (((word.length : ℝ) + 1) / R) ^ word.length := by
  have hL1 : (0 : ℝ) < (word.length : ℝ) + 1 := by positivity
  have hδ : 0 < R / ((word.length : ℝ) + 1) := div_pos hR hL1
  have hsub : R - (word.length : ℝ) * (R / ((word.length : ℝ) + 1)) = R / ((word.length : ℝ) + 1) := by
    field_simp
    ring
  have hy : x ∈ Metric.ball x (R - (word.length : ℝ) * (R / ((word.length : ℝ) + 1))) := by
    rw [Metric.mem_ball, dist_self, hsub]
    exact hδ
  have h := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana hbnd word hδ hy
  rw [div_eq_mul_inv, ← inv_pow, inv_div] at h
  exact h

/-- Every lower bound is eventually below the dyadic scale. -/
private theorem nb_eventually_two_zpow (T : ℝ) : ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p → T ≤ (2 : ℝ) ^ p := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun p hp => ?_⟩
  have h1 : (2 : ℝ) ^ (N : ℤ) ≤ (2 : ℝ) ^ p := zpow_le_zpow_right₀ (by norm_num) hp
  rw [zpow_natCast] at h1
  linarith

/-- Neighbouring bins agree up to the cost of the band's mechanism (`08-mixed.tex:695–702`). On a meromorphic band the bound carries the finite pole-preserving loss of a separation margin. On the leading band it is asked only where `Re Z_l ≤ Kr (Kr + Re R)` for the cosine node `l` and the other clock `R` (the usable-band comparison, `08-mixed.tex:111–117`): then `Re R ≥ Re Z_l / Kr - Kr`, so the omitted charges `e^{-B R}`, `B ≳ |Z_k|`, pay the cost `|Z_k| e^{Re b} Re Z_l` of the row tie after reducing the rate by a factor depending on `Kr`. Source: `08-mixed.tex:111–117,08-mixed.tex:646–675,707–768,1041–1071,1185–1222`. -/
theorem fastPreChart_neighbour_close (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) (Kr : ℝ),
      0 < Kr →
      g.leadingNode 1 < j →
        j.val < g.retirementNode.val + 1 →
          ∃ (p₀ : ℤ) (Kc : ℝ) (ac : ℝ) (N : ℕ),
            0 < ac ∧
              ∀ (p : ℤ),
                p₀ ≤ p →
                  ∀ (W delta : ℝ) (x : ComplexSpace (n + k)),
                    1 ≤ W →
                      0 < delta →
                        delta ≤ 1 →
                          (j ≤ g.ratioNode →
                              (fastPoleRatio g (fastExtension D)).Regular
                                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x) ∧
                                poleRatioSector (1 / 256)
                                    ((fastPoleRatio g (fastExtension D)).value
                                      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x)) ∧
                                  (fastPoleLattices S ν).Separated
                                    ((fastPoleRatio g (fastExtension D)).value
                                      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x))
                                    delta) →
                            complexOrdinaryPart x ∈ κ.box →
                            x ∈
                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                        (bandStage g.ratioNode j.val) p)
                                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                                        ν (bandStage g.ratioNode j.val) p)
                                      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val) p)
                                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν (bandStage g.ratioNode j.val) p)
                                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν (bandStage g.ratioNode j.val) p))).extractDomain
                                  j.val →
                              x ∈
                                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                                          (bandStage g.ratioNode j.val) (p + 1))
                                        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                          κ.parameter ν (bandStage g.ratioNode j.val) (p + 1))
                                        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν (bandStage g.ratioNode j.val)
                                          (p + 1))
                                        (AnalyticOnNhd.mono
                                          (fastValue_analytic_wide g Φ κ aword ν (bandStage g.ratioNode j.val)
                                            (p + 1))
                                          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                            κ.parameter ν (bandStage g.ratioNode j.val) (p + 1)))).extractDomain
                                    j.val →
                                binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
                                  (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count),
                                      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted j.val t x‖ ≤ W) →
                                    (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                                    (∀ (node l : Fin m), g.sourceMechanism j.val = some (node, some l) →
                                        (flagScales (fastExtension D) x l).re ≤
                                          Kr * (Kr + (flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 1))
                                            ((fastChartData A).clock (otherMixedClock 1)) x).re)) →
                                    ‖complexIndependentJet word
                                          (fun (y : ComplexSpace (n + k)) =>
                                            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                                    (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                      κ.parameter ν (bandStage g.ratioNode j.val) p)
                                                    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                      κ.state κ.parameter ν (bandStage g.ratioNode j.val) p)
                                                    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν
                                                      (bandStage g.ratioNode j.val) p)
                                                    (AnalyticOnNhd.mono
                                                      (fastValue_analytic_wide g Φ κ aword ν (bandStage g.ratioNode j.val) p)
                                                      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                        κ.state κ.parameter ν (bandStage g.ratioNode j.val) p))).extract
                                                j.val (LT.lt.le j.isLt) α y -
                                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                                                    (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state
                                                      κ.parameter ν (bandStage g.ratioNode j.val) (p + 1))
                                                    (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                      κ.state κ.parameter ν (bandStage g.ratioNode j.val)
                                                      (p + 1))
                                                    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν
                                                      (bandStage g.ratioNode j.val) (p + 1))
                                                    (AnalyticOnNhd.mono
                                                      (fastValue_analytic_wide g Φ κ aword ν (bandStage g.ratioNode j.val)
                                                        (p + 1))
                                                      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                        κ.state κ.parameter ν (bandStage g.ratioNode j.val)
                                                        (p + 1)))).extract
                                                j.val (LT.lt.le j.isLt) α y)
                                          x‖ ≤
                                      match g.sourceMechanism j.val with
                                      | none => 0
                                      | some (node, cos) =>
                                        Kc * delta⁻¹ ^ N * W ^ N *
                                          Real.exp (-(ac * mechanismCost (fastExtension D) node cos x)) := by
  intro ν hν j α word Kr hKr hjlead hjret
  by_cases hnat : ∃ r : ℕ, (r : ℝ) = ν
  · have hother : otherMixedClock (1 : Fin 2) = 0 := by norm_num [otherMixedClock]
    rcases hsrc : g.sourceMechanism j.val with _ | ⟨node, _ | l⟩
    · -- after the leading node of the other clock: the two extractions agree near `x`
      obtain ⟨hlead0, hjk⟩ := sourceMechanism_none_band g hjlead hjret hsrc
      have hstage : bandStage g.ratioNode j.val = false := by
        simp only [bandStage, decide_eq_false_iff_not, not_lt]
        exact hjk
      rw [hstage]
      obtain ⟨p₀, hp₀⟩ := fastPreChart_extract_eq_of_shift_early h g Φ κ aword ν hν j α hlead0
      refine ⟨p₀, 0, 1, 0, one_pos, ?_⟩
      intro p hp W δ x _hW _hδ _hδ1 _hratio _hbox hx hx' _hbin _hshift _hscale _hcmp
      set P₀ := (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))
        with hP₀
      set P₁ := (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1))
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1))
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false (p + 1))
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false (p + 1))
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
            (p + 1)))
        with hP₁
      have hO : IsOpen (P₀.extractDomain j.val ∩ P₁.extractDomain j.val) :=
        (P₀.isOpen_extractDomain j.val).inter (P₁.isOpen_extractDomain j.val)
      have hEq : Set.EqOn
          (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y - P₁.extract j.val (LT.lt.le j.isLt) α y)
          (fun _ => (0 : ℂ)) (P₀.extractDomain j.val ∩ P₁.extractDomain j.val) := by
        intro y hy
        show P₀.extract j.val (LT.lt.le j.isLt) α y - P₁.extract j.val (LT.lt.le j.isLt) α y = 0
        rw [hp₀ p (p + 1) hp (by omega) y hy.1 hy.2, sub_self]
      have hjet := nb_jet_congr hO hEq word ⟨hx, hx'⟩
      rw [hjet, complexIndependentJet_zero_fun]
      simp
    · -- the ratio band: neighbouring truncations
      obtain ⟨hnode, hkj, hjr⟩ := sourceMechanism_ratio_band g hsrc
      subst hnode
      have hstage : bandStage g.ratioNode j.val = true := by
        simp only [bandStage, decide_eq_true_eq]
        exact hkj
      rw [hstage]
      obtain ⟨Kb, c₀, T₀, N₁, hKb, hc₀, hT₀, hball⟩ := fastNeighbour_ratio_ball g Φ κ aword ν hν j α hjr
      obtain ⟨K₃, ac, hac, hK₃, harith⟩ := fastNeighbour_ratio_arith κ.gevrey word.length κ.gevrey_pos
      obtain ⟨p₀, hp₀⟩ := nb_eventually_two_zpow (max T₀ 1)
      refine ⟨p₀, Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃, ac,
        N₁ + (m + 1) * word.length, hac, ?_⟩
      intro p hp W δ x hW hδ hδ1 _hratio hbox hx _hx' hbin hshift hscale _hcmp
      have hpT := hp₀ p hp
      have hT1 : 1 ≤ (2 : ℝ) ^ p := (le_max_right _ _).trans hpT
      obtain ⟨hana, hbnd⟩ := hball p W x ((le_max_left _ _).trans hpT) hW hbox hx.2 hbin hshift hscale
      have hWpos : 0 < W := zero_lt_one.trans_le hW
      have hT0 : 0 < (2 : ℝ) ^ p := by positivity
      have hR : 0 < c₀ / (W ^ (m + 1) * 2 ^ p) := by positivity
      have hjet := nb_jet_of_ball hR hana hbnd word
      refine hjet.trans ?_
      show _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃ *
        δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
        Real.exp (-(ac * mechanismCost (fastExtension D) g.ratioNode none x))
      have hcost : mechanismCost (fastExtension D) g.ratioNode none x =
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by
        simp [mechanismCost]
      rw [hcost]
      have hz : ‖flagScales (fastExtension D) x g.ratioNode‖ ≤ 4 * (2 : ℝ) ^ p := by
        have h1 : ‖flagScales (fastExtension D) x g.ratioNode‖ ≤ (2 : ℝ) ^ (p + 2) := hbin.2
        have h2 : (2 : ℝ) ^ (p + 2) = 4 * 2 ^ p := by
          rw [zpow_add₀ two_ne_zero, mul_comm]; norm_num
        linarith
      have hA : ((2 : ℝ) ^ p) ^ word.length * (1 / 2) ^ fastGevreyDegree κ.gevrey p ≤
          K₃ * Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖)) :=
        harith ((2 : ℝ) ^ p) ‖flagScales (fastExtension D) x g.ratioNode‖ hT1 hz
      have hRinv : ((word.length : ℝ) + 1) / (c₀ / (W ^ (m + 1) * 2 ^ p)) =
          ((word.length : ℝ) + 1) * c₀⁻¹ * W ^ (m + 1) * 2 ^ p := by
        field_simp
      have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
      have hδN : 1 ≤ δ⁻¹ ^ (N₁ + (m + 1) * word.length) := one_le_pow₀ hd1
      have hE := Real.exp_pos (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖))
      calc Kb * W ^ N₁ * (1 / 2) ^ fastGevreyDegree κ.gevrey p *
            (((word.length : ℝ) + 1) / (c₀ / (W ^ (m + 1) * 2 ^ p))) ^ word.length =
          Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            W ^ (N₁ + (m + 1) * word.length) *
            (((2 : ℝ) ^ p) ^ word.length * (1 / 2) ^ fastGevreyDegree κ.gevrey p) := by
            have hWp : W ^ (N₁ + (m + 1) * word.length) = W ^ N₁ * (W ^ (m + 1)) ^ word.length := by
              rw [pow_add, pow_mul]
            rw [hRinv, mul_pow, mul_pow, mul_pow, hWp]
            ring
        _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length *
            W ^ (N₁ + (m + 1) * word.length) *
            (K₃ * Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖))) := by
          gcongr
        _ = Kb * ((word.length : ℝ) + 1) ^ word.length * c₀⁻¹ ^ word.length * K₃ * 1 *
            W ^ (N₁ + (m + 1) * word.length) *
            Real.exp (-(ac * ‖flagScales (fastExtension D) x g.ratioNode‖)) := by ring
        _ ≤ _ := by gcongr
    · -- the leading band: neighbouring cutoffs
      obtain ⟨hnode, hl, hj0, hjk⟩ := sourceMechanism_leading_band g hsrc
      subst hnode
      subst hl
      have hstage : bandStage g.ratioNode j.val = false := by
        simp only [bandStage, decide_eq_false_iff_not, not_lt]
        exact hjk
      rw [hstage]
      have hjlead' : j.val ≤ (g.leadingNode (otherMixedClock 1)).val := by rw [hother]; exact hj0
      have hjr : j.val ≤ g.retirementNode.val := by omega
      obtain ⟨Kb, c, U₀, T₀, N₁, hKb, hc, hU₀, hT₀, hball⟩ :=
        fastNeighbour_lead_ball h g Φ κ aword ν hν j α hjlead' hjr
      have hω0 : 0 < (fastOmega S : ℝ) := fastOmega_pos S
      have hBc : 0 < 4 * Real.exp (3 * κ.backgroundBound) := by positivity
      obtain ⟨T₁, K₃, ac, hT₁, hac, hK₃, harith⟩ :=
        fastNeighbour_lead_arith κ.cutoff (fastOmega S : ℝ) Kr (4 * Real.exp (3 * κ.backgroundBound)) U₀
          word.length N₁ κ.cutoff_pos hω0 hKr hBc hU₀
      obtain ⟨p₀, hp₀⟩ := nb_eventually_two_zpow (max T₀ T₁)
      refine ⟨p₀, Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * K₃, ac,
        N₁ + (m + 1) * word.length, hac, ?_⟩
      intro p hp W δ x hW hδ hδ1 hratio hbox hx _hx' hbin hshift hscale hcmp
      have hpT := hp₀ p hp
      have hpT₁ : T₁ ≤ (2 : ℝ) ^ p := (le_max_right _ _).trans hpT
      have hjk' : j ≤ g.ratioNode := Fin.le_iff_val_le_val.mpr hjk
      obtain ⟨_hreg, hsec, hsep⟩ := hratio hjk'
      obtain ⟨hana, hbnd⟩ :=
        hball p W δ x ((le_max_left _ _).trans hpT) hW hδ hδ1 hsec hsep hbox hx.2 hbin hshift hscale
      have hWpos : 0 < W := zero_lt_one.trans_le hW
      have hT0 : 0 < (2 : ℝ) ^ p := by positivity
      have hR : 0 < c * δ / (W ^ (m + 1) * 2 ^ p) := by positivity
      have hjet := nb_jet_of_ball hR hana hbnd word
      refine hjet.trans ?_
      show _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * K₃ *
        δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
        Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 1) (some (g.leadingNode 0)) x))
      -- the damping argument at the centre and the other clock
      set Rx := flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 1))
        ((fastChartData A).clock (otherMixedClock 1)) x with hRx
      set Λ : ℝ := (fastOmega S : ℝ) * Rx.re with hΛ
      have hDX : ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1
          .shift trivial‖ = Real.exp (-Λ) := by
        rw [fastNeighbour_shift_eq g ν hν j.val hjlead' x, Complex.norm_exp, ← hRx]
        congr 1
        simp [hΛ, Complex.mul_re]
      have hDsmall : ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1
          .shift trivial‖ < 1 / 16 := by
        have h1 : ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x).1
            (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < κ.slot := hx.2.2.2.2.2.1 _
        have h2 := κ.slot_le
        unfold fastSlotAt
        linarith
      have hΛ16 : Real.log 16 ≤ Λ := by
        rw [hDX] at hDsmall
        have h1 : Real.exp (-Λ) < Real.exp (-Real.log 16) := by
          rw [Real.exp_neg (Real.log 16), Real.exp_log (by norm_num)]
          linarith
        have := Real.exp_lt_exp.mp h1
        linarith
      have hΛpos : 0 < Λ := lt_of_lt_of_le (Real.log_pos (by norm_num)) hΛ16
      have hRre : Rx.re = Λ / (fastOmega S : ℝ) := by
        rw [hΛ]; field_simp
      -- the cost of the leading mechanism
      have hcost : mechanismCost (fastExtension D) (g.leadingNode 1) (some (g.leadingNode 0)) x ≤
          4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p * (Kr * (Kr + Λ / (fastOmega S : ℝ))) := by
        rw [fastMechanismCost_lead_eq g x]
        have hbm0 : 0 ≤ binModulus (fastExtension D) g.ratioNode x := norm_nonneg _
        have hbm : binModulus (fastExtension D) g.ratioNode x ≤ 4 * (2 : ℝ) ^ p := by
          have h1 : binModulus (fastExtension D) g.ratioNode x ≤ (2 : ℝ) ^ (p + 2) := hbin.2
          have h2 : (2 : ℝ) ^ (p + 2) = 4 * 2 ^ p := by
            rw [zpow_add₀ two_ne_zero, mul_comm]; norm_num
          linarith
        set w := complexOrdinaryPart x
        have hB1 := κ.box_background w hbox (g.leadingNode 1)
        have hB0 := κ.box_background w hbox (g.leadingNode 0)
        have hBk := κ.box_background w hbox g.ratioNode
        have hexpB : ‖Complex.exp ((fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w (g.leadingNode 0) -
            (fastExtension D).background w g.ratioNode)‖ ≤ Real.exp (3 * κ.backgroundBound) := by
          refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
          have h1 := norm_sub_le ((fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w (g.leadingNode 0)) ((fastExtension D).background w g.ratioNode)
          have h2 := norm_sub_le ((fastExtension D).background w (g.leadingNode 1))
            ((fastExtension D).background w (g.leadingNode 0))
          linarith
        have hE0 : 0 ≤ ‖Complex.exp ((fastExtension D).background w (g.leadingNode 1) -
            (fastExtension D).background w (g.leadingNode 0) -
            (fastExtension D).background w g.ratioNode)‖ := norm_nonneg _
        have hKK : 0 < Kr * (Kr + Λ / (fastOmega S : ℝ)) := by positivity
        have hcm := hcmp (g.leadingNode 1) (g.leadingNode 0) rfl
        rw [hRre] at hcm
        rcases le_or_gt 0 (flagScales (fastExtension D) x (g.leadingNode 0)).re with hre | hre
        · calc binModulus (fastExtension D) g.ratioNode x *
                ‖Complex.exp ((fastExtension D).background w (g.leadingNode 1) -
                  (fastExtension D).background w (g.leadingNode 0) -
                  (fastExtension D).background w g.ratioNode)‖ *
                (flagScales (fastExtension D) x (g.leadingNode 0)).re ≤
                (4 * (2 : ℝ) ^ p) * Real.exp (3 * κ.backgroundBound) *
                  (Kr * (Kr + Λ / (fastOmega S : ℝ))) := by gcongr
            _ = 4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p * (Kr * (Kr + Λ / (fastOmega S : ℝ))) := by
                ring
        · have h1 : binModulus (fastExtension D) g.ratioNode x *
              ‖Complex.exp ((fastExtension D).background w (g.leadingNode 1) -
                (fastExtension D).background w (g.leadingNode 0) -
                (fastExtension D).background w g.ratioNode)‖ *
              (flagScales (fastExtension D) x (g.leadingNode 0)).re ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hbm0 hE0) hre.le
          have h2 : 0 ≤ 4 * Real.exp (3 * κ.backgroundBound) * (2 : ℝ) ^ p *
              (Kr * (Kr + Λ / (fastOmega S : ℝ))) := by positivity
          linarith
      have hA := harith ((2 : ℝ) ^ p) Λ (mechanismCost (fastExtension D) (g.leadingNode 1)
        (some (g.leadingNode 0)) x) hpT₁ hΛ16 hcost
      rw [hDX]
      have hRinv : ((word.length : ℝ) + 1) / (c * δ / (W ^ (m + 1) * 2 ^ p)) =
          ((word.length : ℝ) + 1) * c⁻¹ * δ⁻¹ * W ^ (m + 1) * 2 ^ p := by
        field_simp
      have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
      have hδN : δ⁻¹ ^ (N₁ + word.length) ≤ δ⁻¹ ^ (N₁ + (m + 1) * word.length) :=
        pow_le_pow_right₀ hd1 (by nlinarith)
      have hA' : ((2 : ℝ) ^ p) ^ word.length * (1 + U₀ * 2 ^ p) ^ N₁ *
          (6 * Real.exp (-Λ)) ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ≤
          K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 1)
            (some (g.leadingNode 0)) x)) := hA
      have hE := Real.exp_pos (-(ac * mechanismCost (fastExtension D) (g.leadingNode 1)
        (some (g.leadingNode 0)) x))
      calc Kb * δ⁻¹ ^ N₁ * W ^ N₁ * (1 + U₀ * 2 ^ p) ^ N₁ *
            (6 * Real.exp (-Λ)) ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) *
            (((word.length : ℝ) + 1) / (c * δ / (W ^ (m + 1) * 2 ^ p))) ^ word.length =
          Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ (N₁ + word.length) *
            W ^ (N₁ + (m + 1) * word.length) *
            (((2 : ℝ) ^ p) ^ word.length * (1 + U₀ * 2 ^ p) ^ N₁ *
              (6 * Real.exp (-Λ)) ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1)) := by
            have hWp : W ^ (N₁ + (m + 1) * word.length) = W ^ N₁ * (W ^ (m + 1)) ^ word.length := by
              rw [pow_add, pow_mul]
            have hδp : δ⁻¹ ^ (N₁ + word.length) = δ⁻¹ ^ N₁ * δ⁻¹ ^ word.length := pow_add _ _ _
            have hpw : (((word.length : ℝ) + 1) * c⁻¹ * δ⁻¹ * W ^ (m + 1) * 2 ^ p) ^ word.length =
                ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ word.length *
                  (W ^ (m + 1)) ^ word.length * ((2 : ℝ) ^ p) ^ word.length := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow]
            rw [hRinv, hpw, hWp, hδp]
            ring
        _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length * δ⁻¹ ^ (N₁ + word.length) *
            W ^ (N₁ + (m + 1) * word.length) *
            (K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 1)
              (some (g.leadingNode 0)) x))) := by
          gcongr
        _ ≤ Kb * ((word.length : ℝ) + 1) ^ word.length * c⁻¹ ^ word.length *
            δ⁻¹ ^ (N₁ + (m + 1) * word.length) * W ^ (N₁ + (m + 1) * word.length) *
            (K₃ * Real.exp (-(ac * mechanismCost (fastExtension D) (g.leadingNode 1)
              (some (g.leadingNode 0)) x))) := by
          gcongr
        _ = _ := by ring
  · refine ⟨0, 0, 1, 0, by norm_num, ?_⟩
    intro p hp W delta x hW hdelta hdelta1 hratio _hbox hx hx' hbin hshift _hscale _hcmp
    let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    let stage := bandStage g.ratioNode j.val
    let P₀ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage p)
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage p)
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν stage p)
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage p))
    let P₁ := B.withRoomValue
      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage (p + 1))
      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage (p + 1))
      (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν stage (p + 1))
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν stage (p + 1))
        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν stage (p + 1)))
    have hP₀ : P₀.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₀, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat stage p y
    have hP₁ : P₁.value = fun _ => (0 : ℂ) := by
      funext y
      dsimp [P₁, B, FlagPresentation.withRoomValue]
      exact fastValue_zero_of_not_natural g Φ κ aword ν hnat stage (p + 1) y
    have hE₀ := flagPresentation_extract_zero_of_value_zero P₀ hP₀ j.val (LT.lt.le j.isLt) α
    have hE₁ := flagPresentation_extract_zero_of_value_zero P₁ hP₁ j.val (LT.lt.le j.isLt) α
    have hdiff : (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y -
        P₁.extract j.val (LT.lt.le j.isLt) α y) = fun _ => (0 : ℂ) := by
      funext y
      simp [hE₀, hE₁]
    change ‖complexIndependentJet word
      (fun y => P₀.extract j.val (LT.lt.le j.isLt) α y -
        P₁.extract j.val (LT.lt.le j.isLt) α y) x‖ ≤ _
    rw [hdiff, complexIndependentJet_zero_fun]
    cases hsource : g.sourceMechanism j.val <;> simp [hsource]

end Hilbert16.MixedLayers
