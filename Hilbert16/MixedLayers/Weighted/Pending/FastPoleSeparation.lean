import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.EnteringHeight
import Hilbert16.MixedLayers.Weighted.Pending.FastRateTie
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastPoleSeparation_shapePoint {E : FlagChartExtension D}
    {box : Set (ComplexSpace n)} {kb j : Fin m}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus}
    {T : PacketTest F n b W} (hT : ChartControlledTest E box M pw εm T)
    {sign : Bool} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    {V : ℂ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hU : ∃ U : ℂ, V = flagScales E (T.input z) kb * U ∧ c₁ ≤ ‖U‖ ∧ ‖U‖ ≤ c₁⁻¹ ∧
      |Complex.arg U| ≤ 1 / 16 * |z.im| * T.path.rate kb z.re)
    (hZ : 1 ≤ ((T.geometry.determination sign j).scale kb z).re ∧ 1 ≤ T.path.rate kb z.re ∧
      |z.im| * T.path.rate kb z.re / 2 ≤
        |Complex.arg ((T.geometry.determination sign j).scale kb z)|) :
    c₁ * (|z.im| * T.path.rate kb z.re / (2 * Real.pi)) ≤ |V.im| ∧
      -(‖V‖ / 4) ≤ V.re ∧
      c₁ * ((T.geometry.determination sign j).scale kb z).re ≤ ‖V‖ := by
  obtain ⟨U, hV, hU1, -, hUarg⟩ := hU
  obtain ⟨hZre, hrate, hZarg⟩ := hZ
  have hscale := flagScales_input_eq_scale E T hz (hT.2.1 sign j z hz) kb
  rw [hscale] at hV
  set Z := (T.geometry.determination sign j).scale kb z
  have hφ : 0 ≤ |z.im| * T.path.rate kb z.re :=
    mul_nonneg (abs_nonneg _) (by linarith)
  have hZ1 : 1 ≤ ‖Z‖ := hZre.trans (Complex.re_le_norm Z)
  have hUarg' : |Complex.arg U| ≤ |z.im| * T.path.rate kb z.re / 16 := by linarith
  subst hV
  refine ⟨im_mul_lower hZ1 (by linarith) hU1 hc₁.le hφ hZarg hUarg',
    re_mul_lower_quarter (by linarith) hφ hZarg hUarg', ?_⟩
  rw [norm_mul]
  calc c₁ * Z.re ≤ ‖U‖ * ‖Z‖ :=
        mul_le_mul hU1 (Complex.re_le_norm Z) (by linarith) (norm_nonneg _)
    _ = ‖Z‖ * ‖U‖ := by ring

/-- On a meromorphic band the retained ratio at the evaluated room points of a controlled test with the chart rooms is separated from the
pole lattices by a fixed multiple of the reciprocal angular speed of the other clock's leading node, beyond common
thresholds. Source: `08-mixed.tex:118–140,595–613`. -/
theorem fastPreChart_pole_separation (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), g.leadingNode 1 < j → j ≤ g.ratioNode →
      ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
        ∃ (a₀ : ℝ) (H : RateThreshold m), 0 < a₀ ∧ (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W,
            ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
              ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                (fastPoleLattices S ν).Separated
                  ((fastPoleRatio g (fastExtension D)).value
                    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val (T.input z)))
                  (a₀ / (2 + T.path.rate (g.leadingNode (otherMixedClock 1)) z.re)) := by
  intro ν hν j hj hjk W hW M pw εm
  let E := (fastExtension D).restrict κ.radius κ.radius_pos
  let V : ComplexSpace (n + k) → ℂ := fun x =>
    (fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val x)
  obtain ⟨c₁, hc₁, hshape⟩ := fastPreChart_ratio_shape h g Φ κ ν hν j hj hjk
  obtain ⟨Hshape, hHshape, hshapePoint⟩ := hshape W hW M pw εm (1 / 16) (by norm_num)
  obtain ⟨Hband, hHband, hband⟩ := bandScale_phase j g.ratioNode hjk W M pw εm 1
  have hjval : 0 < j.val := by
    have hval := Fin.lt_iff_val_lt_val.mp hj
    omega
  obtain ⟨Henter, hHenter, henter⟩ := entering_height_lower j hjval W M pw εm
  obtain ⟨Kr, Htie, hHtie, hrateTie⟩ := fastPreChart_rate_tie g Φ κ j W M pw εm
  let H := thresholdJoin Hshape (thresholdJoin Hband (thresholdJoin Henter Htie))
  have hH : ∀ e ∈ H.comparisons, ChartComparison e :=
    thresholdJoin_comparisons hHshape
      (thresholdJoin_comparisons hHband (thresholdJoin_comparisons hHenter hHtie))
  let L := fastPoleLattices S ν
  let B : ℝ := (1 + Finset.univ.sum (fun i : Fin L.count => (L.multiple i)⁻¹))⁻¹
  let A₀ : ℝ := B * (c₁ / (2 * Real.pi))
  let a₀ : ℝ := A₀ / (2 * (1 + |Kr|))
  have hsum : 0 ≤ Finset.univ.sum (fun i : Fin L.count => (L.multiple i)⁻¹) := by
    apply Finset.sum_nonneg
    intro i hi
    exact (inv_pos.mpr (L.multiple_positive i)).le
  have hB : 0 < B := by
    dsimp [B]
    exact inv_pos.mpr (by linarith)
  have hA₀ : 0 < A₀ := by
    dsimp [A₀]
    positivity
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    positivity
  refine ⟨a₀, H, ha₀, hH, ?_⟩
  have hboxDomain : κ.box ⊆ E.domain := by
    intro w hw
    have hrestricted := ((fastChartData A).mem_restrict_ordinaryDomain κ.radius κ.radius_pos).mp
      (κ.box_sub hw).1
    change w ∈ (fastExtension D).domain ∩ Metric.ball (complexify b) κ.radius
    exact ⟨hrestricted.1.1.1.1, hrestricted.2⟩
  intro T hT sign z hz hready hrooms
  have hTc : ChartControlledTest E E.domain M pw εm T := hT.mono hboxDomain
  simp only [H, ready_thresholdJoin] at hready
  obtain ⟨rshape, ⟨rband, ⟨renter, rtie⟩⟩⟩ := hready
  obtain ⟨U, hVeq, hUlo, hUhi, hUarg⟩ := hshapePoint T hTc sign z hz rshape hrooms
  obtain ⟨hZre, hrateKb, hZarg⟩ := hband T hTc.testControls sign z hz rband
  have hgeomStart : (T.geometry.room sign j).start < z.re := hz.1
  let hp : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  have hlp : g.leadingNode 1 ≤ hp := Fin.le_iff_val_le_val.mpr (by
    have hval := Fin.lt_def.mp hj
    simp only [hp]
    omega)
  have hratep : T.path.rate hp z.re ≤ T.path.rate (g.leadingNode 1) z.re := by
    rcases lt_or_eq_of_le hlp with hlt | heq
    · exact (T.geometry.real_rate_order sign j (g.leadingNode 1) hp z.re hgeomStart hlt).le
    · rw [heq]
  have henter0 := henter T hTc.testControls sign z hz renter
  have henter : 1 ≤ 2 * |z.im| * T.path.rate hp z.re := by
    simpa [hp] using henter0
  have henterLead : 1 ≤ 2 * |z.im| * T.path.rate (g.leadingNode 1) z.re := by
    calc
      1 ≤ 2 * |z.im| * T.path.rate hp z.re := henter
      _ ≤ 2 * |z.im| * T.path.rate (g.leadingNode 1) z.re :=
        mul_le_mul_of_nonneg_left hratep (by positivity)
  have hrateTie' := hrateTie T hT sign z hz rtie
  let x := T.path.rate (g.leadingNode (otherMixedClock 1)) z.re
  let y := T.path.rate g.ratioNode z.re
  have hstartOther : (T.geometry.room sign (g.leadingNode (otherMixedClock 1))).start < z.re := by
    have hcommon : T.geometry.commonStart < z.re := by
      rw [← T.geometry.common_start sign j]
      exact hgeomStart
    calc
      (T.geometry.room sign (g.leadingNode (otherMixedClock 1))).start = T.geometry.commonStart :=
        T.geometry.common_start sign (g.leadingNode (otherMixedClock 1))
      _ < z.re := hcommon
  have hx : 0 ≤ x := (T.geometry.rates_positive sign (g.leadingNode (otherMixedClock 1))
    z.re hstartOther).le
  have hy : 1 ≤ y := hrateKb
  have hK : 0 ≤ |Kr| := abs_nonneg Kr
  have hphase : 1 ≤ 2 * |z.im| * (x + y + Kr) := by
    calc
      1 ≤ 2 * |z.im| * T.path.rate (g.leadingNode 1) z.re := henterLead
      _ ≤ 2 * |z.im| * (x + y + Kr) :=
        mul_le_mul_of_nonneg_left hrateTie' (by positivity)
  have hsumRate : x + y + Kr ≤ y * (x + 2 + |Kr|) := by
    have hxy : x ≤ x * y := by
      nlinarith [mul_nonneg hx (sub_nonneg.mpr (by linarith : y - 1 ≥ 0))]
    have hKy : Kr ≤ y * |Kr| := by
      calc
        Kr ≤ |Kr| := le_abs_self Kr
        _ ≤ y * |Kr| := by
          nlinarith [mul_nonneg hK (sub_nonneg.mpr (by linarith : y - 1 ≥ 0))]
    calc
      x + y + Kr ≤ x * y + y + y * |Kr| := add_le_add (add_le_add hxy le_rfl) hKy
      _ ≤ y * (x + 2 + |Kr|) := by nlinarith [hy]
  have hfactor : 1 ≤ 2 * |z.im| * (y * (x + 2 + |Kr|)) := by
    calc
      1 ≤ 2 * |z.im| * (x + y + Kr) := hphase
      _ ≤ 2 * |z.im| * (y * (x + 2 + |Kr|)) :=
        mul_le_mul_of_nonneg_left hsumRate (by positivity)
  have hdenpos : 0 < 2 * (x + 2 + |Kr|) := by positivity
  have hrecip : 1 / (2 * (x + 2 + |Kr|)) ≤ |z.im| * y := by
    apply (div_le_iff₀ hdenpos).2
    calc
      1 ≤ 2 * |z.im| * (y * (x + 2 + |Kr|)) := hfactor
      _ = (|z.im| * y) * (2 * (x + 2 + |Kr|)) := by ring
  have hden : 2 * (x + 2 + |Kr|) ≤ 2 * (1 + |Kr|) * (2 + x) := by
    nlinarith [mul_nonneg hK hx]
  have hrecip' : 1 / (2 * (1 + |Kr|) * (2 + x)) ≤ |z.im| * y := by
    have hleft : 1 / (2 * (1 + |Kr|) * (2 + x)) ≤
        1 / (2 * (x + 2 + |Kr|)) := by
      apply (div_le_div_iff₀ (by positivity) hdenpos).2
      nlinarith [hden]
    exact hleft.trans hrecip
  have htargetA : a₀ / (2 + x) ≤ A₀ * (|z.im| * y) := by
    dsimp [a₀]
    calc
      A₀ / (2 * (1 + |Kr|)) / (2 + x) =
          A₀ * (1 / (2 * (1 + |Kr|) * (2 + x))) := by field_simp <;> ring
      _ ≤ A₀ * (|z.im| * y) := mul_le_mul_of_nonneg_left hrecip' hA₀.le
  have hshapePoint' := fastPoleSeparation_shapePoint hTc hz hc₁
    ⟨U, hVeq, hUlo, hUhi, hUarg⟩ ⟨hZre, hrateKb, hZarg⟩
  have him := hshapePoint'.1
  have hmargin : a₀ / (2 + x) ≤ B * |(V (T.input z)).im| := by
    calc
      a₀ / (2 + x) ≤ A₀ * (|z.im| * y) := htargetA
      _ = B * (c₁ * (|z.im| * y / (2 * Real.pi))) := by
        dsimp [A₀]
        ring
      _ ≤ B * |(V (T.input z)).im| := by
        exact mul_le_mul_of_nonneg_left him hB.le
  have hsep : L.Separated (V (T.input z)) (a₀ / (2 + x)) := by
    apply L.separated_of_im
    simpa [B] using hmargin
  simpa [V, L, x, fastPoleRatio, fastBasePres, fastSlotEquiv] using hsep

end Hilbert16.MixedLayers
