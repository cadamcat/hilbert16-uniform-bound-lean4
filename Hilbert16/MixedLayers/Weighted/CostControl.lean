import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BackgroundBoundRestrict
import Hilbert16.MixedLayers.Weighted.Pending.ErrorSmall
import Hilbert16.MixedLayers.Weighted.Pending.ExpDominatesLog
import Hilbert16.MixedLayers.Weighted.Pending.LogRowTie
import Hilbert16.MixedLayers.Weighted.Pending.ReferenceRowTie
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-!
# The entering speed against the cost of the leading source

Before the first of the two later clock nodes is passed, the entering angular speed of a band is at
most the speed of the leading node, which by the logarithmic row identity
`f_lead = f_o + f_k + O(1)` is polylogarithmic in `f_o + f_k`. The cost of the leading source
mechanism is `|Z_lead| cos (arg Z_o) = |Z_k| Re Z_o · e^{O(1)}`, of size `exp (f_o + f_k)` up to a
polynomial buffer. The logarithm of the speed is therefore negligible against the cost.
Source: `08-mixed.tex:651–662,1185–1203`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The flag scales of two extensions with the same backgrounds agree. -/
theorem flagScales_congr_background {E E' : FlagChartExtension D} (h : E'.background = E.background) :
    flagScales E' = flagScales E := by
  funext x
  unfold flagScales
  rw [h]

/-- For three dependent nodes with a row tie `c_i = c_o + c_k` and a band `j` with `i < j ≤ o, k`, the
logarithm of the entering speed is negligible against the cost `|Z_i| cos (arg Z_o)` of the source with
node `i` and cosine node `o`, on every box where the chart backgrounds are bounded.
Source: `08-mixed.tex:651–662,1185–1203`. -/
theorem enteringSpeedCostControl_of_rowTie {E E' : FlagChartExtension D}
    (hEE' : E'.background = E.background) {box : Set (ComplexSpace n)} {B : ℝ}
    (hB : ∀ w ∈ box, ∀ l, ‖E.background w l‖ ≤ B) {i o kr j : Fin m}
    (hi : i ∉ Set.range F.freeNode) (ho : o ∉ Set.range F.freeNode) (hk : kr ∉ Set.range F.freeNode)
    (htie : F.coefficient i = F.coefficient o + F.coefficient kr) (hij : i < j) (hjo : j ≤ o)
    (hjk : j ≤ kr) :
    EnteringSpeedCostControl E E' box j i (some o) := by
  have hm : 0 < m := i.pos
  set B' := max B 0 with hB'def
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  refine ⟨0, fun W M pw εm eps heps => ?_⟩
  obtain ⟨F₀, hF₀1, hF₀⟩ := exists_log_polylog_le_exp (max M 0) (3 * B' + 3)
    (eps * Real.exp (-(3 * B' + 1))) pw (le_max_right _ _) (by positivity) (by positivity)
  obtain ⟨He, hHe, hE⟩ := vanishingModulus_le_of_ready (F := F) hm εm 1 one_pos
  refine ⟨thresholdJoin ⟨[(.logarithm o, F₀)]⟩ He, thresholdJoin_comparisons ?_ hHe, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl ⟨o, rfl⟩
  intro T hT sign z hz hready
  rw [ready_thresholdJoin] at hready
  obtain ⟨hr1, hr2⟩ := hready
  have hFo : F₀ ≤ T.path.referenceLog o z.re := hr1 _ (List.mem_singleton_self _)
  obtain ⟨hconst, hbuf, hpoly, herr⟩ := hT.testControls
  set u := z.re with hudef
  have hstartj : (T.geometry.room sign j).start < u := hz.1
  have hcs : T.geometry.commonStart < u := by rw [← T.geometry.common_start sign j]; exact hstartj
  have hPs : T.path.start < u := lt_of_le_of_lt T.geometry.path_start hcs
  have herr1 : T.geometry.error.value u ≤ 1 := (herr u hcs.le).trans (hE T.path u hPs hr2)
  have herr0 : 0 ≤ T.geometry.error.value u := T.geometry.error.nonnegative u
  -- backgrounds of every room are bounded
  have hbgB : ∀ sign' (j' : Fin m) z', z' ∈ (T.geometry.room sign' j').domain → ∀ l,
      ‖(T.geometry.determination sign' j').background z' l‖ ≤ B := by
    intro sign' j' z' hz' l
    rw [hT.2.1 sign' j' z' hz' l]
    exact hB _ (hT.1 sign' j' z' hz') l
  -- the reference row tie
  have hio : i ≤ o := (le_of_lt hij).trans hjo
  have hik : i ≤ kr := (le_of_lt hij).trans hjk
  have htieR := referenceLog_row_tie_le T.geometry hi ho hk htie hio hik B
    (fun z' hz' l => hbgB true i z' hz' l) u hcs
  -- positivity of the logarithms
  have hfi : 1 < T.path.referenceLog i u := T.geometry.reference_positive sign j i u hstartj
  have hfo : 1 < T.path.referenceLog o u := T.geometry.reference_positive sign j o u hstartj
  have hfk : 1 < T.path.referenceLog kr u := T.geometry.reference_positive sign j kr u hstartj
  set Fs := T.path.referenceLog o u + T.path.referenceLog kr u with hFsdef
  set X := Fs + (3 * B' + 3) with hXdef
  have hfiX : T.path.referenceLog i u ≤ X := by
    have : 3 * B + 3 * T.geometry.error.value u ≤ 3 * B' + 3 := by nlinarith
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive hconst
  have hMmax : max M 0 = M := max_eq_left hMpos.le
  -- the entering speed is at most the speed of node i
  set p : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ with hpdef
  have hip : i ≤ p := by
    show i.val ≤ j.val - 1
    have := hij
    rw [Fin.lt_def] at this
    omega
  have hratep : 0 < T.path.rate p u := by
    apply T.geometry.rates_positive sign p u
    rw [T.geometry.common_start sign p]; exact hcs
  have hpi : T.path.rate p u ≤ T.path.rate i u := by
    rcases eq_or_lt_of_le hip with h | h
    · rw [h]
    · exact (T.geometry.real_rate_order sign j i p u hstartj h).le
  -- polylogarithmic bound of the speed of node i
  have hrb := (T.geometry.real_rate_bounds sign j i u hstartj).2
  have hlogfi : 0 ≤ Real.log (T.path.referenceLog i u) := Real.log_nonneg hfi.le
  have hX1 : 1 ≤ X := by linarith
  have hlogX : Real.log (T.path.referenceLog i u) ≤ Real.log X :=
    Real.log_le_log (by linarith) hfiX
  have hpowi : (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower ≤
      (1 + Real.log X) ^ pw := by
    calc (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower
        ≤ (1 + Real.log (T.path.referenceLog i u)) ^ pw :=
          pow_le_pow_right₀ (by linarith) hpoly
      _ ≤ (1 + Real.log X) ^ pw := by
          apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hspeed : T.path.rate p u ≤ M * X * (1 + Real.log X) ^ pw := by
    calc T.path.rate p u ≤ T.path.rate i u := hpi
      _ ≤ T.geometry.constant * T.path.referenceLog i u * (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := hrb
      _ ≤ M * X * (1 + Real.log X) ^ pw := by
          have h1 : 0 ≤ (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower := by positivity
          have h2 : T.geometry.constant * T.path.referenceLog i u ≤ M * X :=
            mul_le_mul hconst hfiX (by linarith) hMpos.le
          calc T.geometry.constant * T.path.referenceLog i u * (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower
              ≤ M * X * (1 + Real.log (T.path.referenceLog i u)) ^ T.geometry.polylogPower :=
                mul_le_mul_of_nonneg_right h2 h1
            _ ≤ M * X * (1 + Real.log X) ^ pw :=
                mul_le_mul_of_nonneg_left hpowi (by positivity)
  have hlhs : Real.log (2 + T.path.rate p u) ≤
      eps * Real.exp (-(3 * B' + 1)) * Real.exp Fs / (1 + Fs) ^ pw := by
    calc Real.log (2 + T.path.rate p u) ≤ Real.log (2 + M * X * (1 + Real.log X) ^ pw) :=
          Real.log_le_log (by linarith) (by linarith)
      _ ≤ _ := by
          have := hF₀ Fs (by linarith)
          rw [hMmax] at this
          exact this
  -- the cost from below
  have hzd : z ∈ (T.geometry.determination sign j).domain := T.geometry.domain_inside sign j hz
  have hscale : ∀ l, flagScales E' (T.input z) l = (T.geometry.determination sign j).scale l z := by
    intro l
    rw [flagScales_congr_background hEE']
    exact flagScales_input_eq_scale E T hz (hT.2.1 sign j z hz) l
  have hlog := logarithm_row_tie (T.geometry.determination sign j) hi ho hk htie hzd
  set Zo := (T.geometry.determination sign j).scale o z with hZodef
  set Zk := (T.geometry.determination sign j).scale kr z with hZkdef
  set bgd := (T.geometry.determination sign j).background z i - (T.geometry.determination sign j).background z o -
    (T.geometry.determination sign j).background z kr with hbgddef
  have hZi : (T.geometry.determination sign j).scale i z = Zo * Zk * Complex.exp bgd := by
    simp only [BandDetermination.scale, hZodef, hZkdef, hlog, Complex.exp_add]
  have hbgdre : -(3 * B') ≤ bgd.re := by
    have h1 := hbgB sign j z hz i
    have h2 := hbgB sign j z hz o
    have h3 := hbgB sign j z hz kr
    have a1 := Complex.abs_re_le_norm ((T.geometry.determination sign j).background z i)
    have a2 := Complex.abs_re_le_norm ((T.geometry.determination sign j).background z o)
    have a3 := Complex.abs_re_le_norm ((T.geometry.determination sign j).background z kr)
    simp only [hbgddef, Complex.sub_re]
    have := abs_le.mp a1
    have := abs_le.mp a2
    have := abs_le.mp a3
    linarith
  have hZo0 : Zo ≠ 0 := Complex.exp_ne_zero _
  have hZonorm : 0 < ‖Zo‖ := norm_pos_iff.mpr hZo0
  have hcost : mechanismCost E' i (some o) (T.input z) = ‖Zk‖ * Real.exp bgd.re * Zo.re := by
    simp only [mechanismCost, hscale, hZi, norm_mul, Complex.norm_exp, ← hZodef]
    field_simp
  have hZkre : Real.exp (T.path.referenceLog kr u - 1) ≤ ‖Zk‖ := by
    have h := T.geometry.angular_real sign j kr z hjk hz
    rw [hZkdef, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have := abs_le.mp h
    linarith
  have hZore : Real.exp (T.path.referenceLog o u) / (1 + Fs) ^ pw ≤ Zo.re := by
    have h := T.geometry.retained_buffer sign j o z hjo hz
    have hpos : 0 < (1 + T.path.referenceLog o u) ^ T.geometry.bufferPower := by positivity
    calc Real.exp (T.path.referenceLog o u) / (1 + Fs) ^ pw
        ≤ Real.exp (T.path.referenceLog o u) / (1 + T.path.referenceLog o u) ^ T.geometry.bufferPower := by
          apply div_le_div_of_nonneg_left (Real.exp_pos _).le hpos
          calc (1 + T.path.referenceLog o u) ^ T.geometry.bufferPower ≤ (1 + T.path.referenceLog o u) ^ pw :=
                pow_le_pow_right₀ (by linarith) hbuf
            _ ≤ (1 + Fs) ^ pw := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = T.path.scale o u / (1 + T.path.referenceLog o u) ^ T.geometry.bufferPower := rfl
      _ ≤ Zo.re := h
  have hcostlow : Real.exp (-(3 * B' + 1)) * Real.exp Fs / (1 + Fs) ^ pw ≤
      mechanismCost E' i (some o) (T.input z) := by
    rw [hcost]
    have he1 : Real.exp (-(3 * B')) ≤ Real.exp bgd.re := Real.exp_le_exp.mpr hbgdre
    have hsplit : Real.exp (-(3 * B' + 1)) * Real.exp Fs / (1 + Fs) ^ pw =
        Real.exp (T.path.referenceLog kr u - 1) * Real.exp (-(3 * B')) *
          (Real.exp (T.path.referenceLog o u) / (1 + Fs) ^ pw) := by
      rw [hFsdef]
      have : Real.exp (-(3 * B' + 1)) * Real.exp (T.path.referenceLog o u + T.path.referenceLog kr u) =
          Real.exp (T.path.referenceLog kr u - 1) * Real.exp (-(3 * B')) * Real.exp (T.path.referenceLog o u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [mul_div_assoc', this]
    rw [hsplit]
    have h0 : 0 ≤ Real.exp (T.path.referenceLog o u) / (1 + Fs) ^ pw := by positivity
    exact mul_le_mul (mul_le_mul hZkre he1 (Real.exp_pos _).le (norm_nonneg _)) hZore h0
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  calc Real.log (2 + T.path.rate p z.re)
      ≤ eps * Real.exp (-(3 * B' + 1)) * Real.exp Fs / (1 + Fs) ^ pw := hlhs
    _ = eps * (Real.exp (-(3 * B' + 1)) * Real.exp Fs / (1 + Fs) ^ pw) := by ring
    _ ≤ eps * mechanismCost E' i (some o) (T.input z) :=
        mul_le_mul_of_nonneg_left hcostlow heps.le
    _ = 0 + eps * mechanismCost E' i (some o) (T.input z) := by ring

/-- The cost control of an unbalanced geometry: on a meromorphic band with a source mechanism, which is
then the leading source with the other clock as cosine node, the entering speed is negligible against
its cost. Source: `08-mixed.tex:651–662,1185–1214`. -/
theorem MixedUnbalancedGeometry.enteringSpeedCostControl {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E E' : FlagChartExtension D}
    (hEE' : E'.background = E.background) {box : Set (ComplexSpace n)} {B : ℝ}
    (hB : ∀ w ∈ box, ∀ l, ‖E.background w l‖ ≤ B) (j : Fin m) (hj : j ≤ g.ratioNode)
    (node : Fin m) (cos : Option (Fin m)) (hsrc : g.sourceMechanism j.val = some (node, cos)) :
    EnteringSpeedCostControl E E' box j node cos := by
  unfold MixedUnbalancedGeometry.sourceMechanism at hsrc
  split_ifs at hsrc with h1 h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsrc).symm
    obtain ⟨hl, hle⟩ := h1
    exact enteringSpeedCostControl_of_rowTie hEE' hB (g.leading_dependent d)
      (g.leading_dependent _) g.ratio_dependent g.log_row_tie (Fin.lt_def.mpr hl)
      (Fin.le_def.mpr ((le_min_iff.mp hle).1)) hj
  · exact absurd (Fin.lt_def.mpr h2.1) (not_lt.mpr hj)

/-- The cost-control field of a weighted pre-chart over an unbalanced geometry, on a restricted chart whose
doubled ball lies in the chart domain. Source: `08-mixed.tex:651–662,1185–1214`. -/
theorem MixedUnbalancedGeometry.enteringSpeedCostControl_restrict {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (fun j => (b j : ℂ)) (2 * ρ) ⊆ E.domain) (j : Fin m) (hj : j ≤ g.ratioNode)
    (node : Fin m) (cos : Option (Fin m)) (hsrc : g.sourceMechanism j.val = some (node, cos)) :
    EnteringSpeedCostControl (E.restrict ρ hρ) E (E.restrict ρ hρ).domain j node cos := by
  obtain ⟨B, -, hB⟩ := exists_background_bound_restrict E hρ hball
  exact g.enteringSpeedCostControl (E := E.restrict ρ hρ) (E' := E) rfl hB j hj node cos hsrc

end Hilbert16.MixedLayers
