import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeafBridgeAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalCoefficient
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalLeafBall
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
set_option maxHeartbeats 1600000

/-!
# Scales on the fringe of a band of a stable test

On the fringe of band `j` of a controlled test, beyond fixed numerical
thresholds of the family, the flag scales at the test input are the scales of
the band determination; the real parts of the scales of the nodes from `j` on
are as large as required; the later nodes take only the fraction `1 / sideWeight`
of the current real scale (side dominance) and each later real scale is small
against every earlier later one; the moduli of the scales from `j` on are at most
the square of the current real scale; the ordinary values lie in the plan room.

Source: `02-flags.tex:581–774` (retained buffer, side dominance, later ratios);
`07-regular.tex:449–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- An evaluation of a chart core along a test forces the band determinations of
the test to carry the chart backgrounds at its ordinary values on every room. -/
private theorem fringe_chartBackground {a : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C} {word : List (Fin a)}
    {array : PairedArray m n b} {E : FlagChartExtension C}
    (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  obtain ⟨W, r, -, hzW, -, hpt⟩ := (Ev.background sign j l).locally_represented z hz
  have h1 := (hpt z ⟨hzW, hz⟩).2 []
  rw [Ev.background_identity sign j l z hz] at h1
  have h2 : ((J.toCore hm).background sign j l).value r (T.input z) =
      E.background (complexOrdinaryPart (T.input z)) l :=
    FlagRawJet.flagBackgroundRaw_zero (E := E) l j.castSucc r (T.input z)
  simp only [complexIndependentJet, h2] at h1
  rwa [show complexOrdinaryPart (T.input z) = T.ordinary.value z from by
    funext q; simp [complexOrdinaryPart, PacketTest.input]] at h1

private theorem fringe_mem_allGapComparisons {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} :
    e ∈ allGapComparisons m g ↔ ∃ a b : Fin m, a < b ∧ e = (gapExpression a b, g) := by
  unfold allGapComparisons
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, -, hb⟩
    rw [List.mem_filterMap] at hb
    obtain ⟨b, -, hb⟩ := hb
    by_cases hab : a < b
    · rw [if_pos hab] at hb
      exact ⟨a, b, hab, (Option.some.inj hb).symm⟩
    · rw [if_neg hab] at hb
      simp [hab] at hb
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, List.mem_finRange a, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨b, List.mem_finRange b, by rw [if_pos hab]⟩

/-- `exp L / (1 + L)^p` eventually exceeds any prescribed value. -/
private theorem fringe_exp_div_pow_ge (p : ℕ) (Bv : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ L : ℝ, T ≤ L → Bv ≤ Real.exp L / (1 + L) ^ p := by
  have hB : Tendsto (fun L : ℝ => Real.exp L / L ^ (p + 1)) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop (p + 1)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (tendsto_atTop.1 hB (2 ^ p * max Bv 0))
  refine ⟨max 1 T₀, le_trans zero_le_one (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h6 := hT₀ L ((le_max_right _ _).trans hL)
  have hLp : (0 : ℝ) < L ^ (p + 1) := pow_pos (by linarith) _
  have hpow : (1 + L) ^ p ≤ 2 ^ p * L ^ (p + 1) := by
    calc (1 + L) ^ p ≤ (2 * L) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * L ^ p := by rw [mul_pow]
      _ ≤ 2 ^ p * L ^ (p + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_right₀ hL1 (Nat.le_succ p)
  have h1p : (0 : ℝ) < (1 + L) ^ p := pow_pos (by linarith) _
  have hstep : 2 ^ p * max Bv 0 * L ^ (p + 1) ≤ Real.exp L := by
    have := (le_div_iff₀ hLp).1 h6
    linarith
  have hmain : max Bv 0 * (1 + L) ^ p ≤ Real.exp L := by
    calc max Bv 0 * (1 + L) ^ p ≤ max Bv 0 * (2 ^ p * L ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      _ = 2 ^ p * max Bv 0 * L ^ (p + 1) := by ring
      _ ≤ Real.exp L := hstep
  rw [le_div_iff₀ h1p]
  exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1p.le) hmain

/-- The working ordinary room of the initial plan of a stable request. -/
abbrev stableInitialPlanRoom (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) : Set (ComplexSpace n) :=
  stablePlanRoom X C hC A word
    (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working

/-- **Fringe geometry of a band of a stable test.** For every band `j`, every real
level `Rr` and every ratio `ε > 0` there is a threshold of family expressions
beyond which, at every fringe point `z` of band `j` of every test of the family,
with `Z := flagScales (input z)`: `Z` is the scale vector of the band
determination; `Re Z_q ≥ Rr` for `q ≥ j`; side dominance
`sideWeight · ∑_{q > j} Re Z_q ≤ Re Z_j` with the test's side weight at least the
plan's; `Re Z_l ≤ ε Re Z_f` for `j < f < l`; `‖Z_l‖ ≤ (Re Z_j)^2` for `l ≥ j`;
and the ordinary value lies in the plan room.
Source: `02-flags.tex:581–774`; `07-regular.tex:449–509`. -/
theorem stable_bandFringe (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (sign : Bool) (j : Fin m) (Rr ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : RateThreshold m, (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ r z, z ∈ ((T.test r).geometry.room sign j).fringe → H₀.Ready (T.test r).path z.re →
        (∀ l, flagScales (stableChartExtension A) ((T.test r).input z) l =
          ((T.test r).geometry.determination sign j).scale l z) ∧
        (∀ q, j ≤ q → Rr ≤ (flagScales (stableChartExtension A) ((T.test r).input z) q).re) ∧
        (T.test r).geometry.sideWeight *
            (∑ q ∈ Finset.univ.filter (j < ·),
              (flagScales (stableChartExtension A) ((T.test r).input z) q).re) ≤
          (flagScales (stableChartExtension A) ((T.test r).input z) j).re ∧
        (stableRequestPlan X C hC A word R').working.minimumSideWeight ≤ (T.test r).geometry.sideWeight ∧
        (∀ f l : Fin m, j < f → f < l →
          (flagScales (stableChartExtension A) ((T.test r).input z) l).re ≤
            ε * (flagScales (stableChartExtension A) ((T.test r).input z) f).re) ∧
        (∀ l, j ≤ l → ‖flagScales (stableChartExtension A) ((T.test r).input z) l‖ ≤
          (flagScales (stableChartExtension A) ((T.test r).input z) j).re ^ 2) ∧
        complexOrdinaryPart ((T.test r).input z) ∈ stableInitialPlanRoom X C hC A word R' := by
  classical
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  -- the error threshold
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, T.geometry_error.value u ≤ min ε 1 := by
    obtain ⟨U, hU⟩ := Filter.mem_atTop_sets.mp
      (T.geometry_error.tends_zero (Iic_mem_nhds (lt_min hε zero_lt_one)))
    exact ⟨U, fun u hu => hU u hu⟩
  -- the reference-log thresholds
  obtain ⟨T₁, hT₁0, hT₁⟩ := fringe_exp_div_pow_ge T.bufferBound (max Rr 1)
  obtain ⟨T₂, hT₂0, hT₂⟩ := fringe_exp_div_pow_ge (2 * T.bufferBound) (Real.exp 1)
  set T₀ : ℝ := max T₁ T₂ with hT₀
  let Hc : List (RateExpression m × ℝ) :=
    ((List.finRange m).map (fun q => (.logarithm q, T₀)) ++ [(.logarithm last, Real.exp U)]) ++
      allGapComparisons m 0
  refine ⟨⟨Hc⟩, ?_, ?_⟩
  · intro e he
    simp only [Hc, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with (⟨q, -, rfl⟩ | rfl) | he
    · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons q
      exact ⟨t', ht', hte.symm⟩
    · obtain ⟨t', ht', hte⟩ := T.logarithm_comparisons last
      exact ⟨t', ht', hte.symm⟩
    · obtain ⟨a, b', hab, rfl⟩ := fringe_mem_allGapComparisons.mp he
      obtain ⟨t', ht', hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t', ht', hte.symm⟩
  intro r z hz hready
  set T' := T.test r with hT'
  set geom := T'.geometry with hgeom
  have hzRoom : z ∈ (geom.room sign j).domain := hz.1
  set x₀ : ComplexSpace (n + k) := T'.input z with hx₀
  have hOrd : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext q
    simp [x₀, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hbg : ∀ l, (geom.determination sign j).background z l =
      (stableChartExtension A).background (T'.ordinary.value z) l :=
    fringe_chartBackground (stableJet X C hC A word) (stableMap_nodes_pos A) (seed r)
      sign j z hzRoom
  have hscaleEq : ∀ l, flagScales (stableChartExtension A) x₀ l =
      (geom.determination sign j).scale l z :=
    fun l => flagScales_input_eq_scale (stableChartExtension A) T' hzRoom hbg l
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [geom.common_start] at hzstart
    exact lt_of_le_of_lt geom.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hzU : U ≤ z.re := by
    have hmem : ((RateExpression.logarithm last, Real.exp U) : RateExpression m × ℝ) ∈ Hc := by
      simp [Hc]
    have h := hready _ hmem
    change Real.exp U ≤ T'.path.referenceLog last z.re at h
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at h
    exact h
  have herr : geom.error.value z.re ≤ min ε 1 :=
    (T.geometry_error_bound r z.re ((T.test r).cut_le_re_of_mem_room hzRoom)).trans (hU z.re hzU)
  have herrε : geom.error.value z.re ≤ ε := herr.trans (min_le_left _ _)
  have herr1 : geom.error.value z.re ≤ 1 := herr.trans (min_le_right _ _)
  have hLog : ∀ q : Fin m, T₀ ≤ T'.path.referenceLog q z.re := by
    intro q
    have hmem : ((RateExpression.logarithm q, T₀) : RateExpression m × ℝ) ∈ Hc := by
      simp only [Hc, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨q, List.mem_finRange q, rfl⟩)
    exact hready _ hmem
  have hgapAll : ∀ q l : Fin m, q < l →
      T'.path.referenceLog l z.re ≤ T'.path.referenceLog q z.re := by
    intro q l hql
    have hmem : (gapExpression q l, (0 : ℝ)) ∈ Hc := by
      simp only [Hc, List.mem_append]
      exact Or.inr (fringe_mem_allGapComparisons.mpr ⟨q, l, hql, rfl⟩)
    have h := hready _ hmem
    change (0 : ℝ) ≤ T'.path.referenceLog q z.re + -1 * T'.path.referenceLog l z.re at h
    linarith
  -- lower bound of the real scales from `j` on
  have hReLow : ∀ q : Fin m, j ≤ q →
      Real.exp (T'.path.referenceLog q z.re) / (1 + T'.path.referenceLog q z.re) ^ T.bufferBound ≤
        ((geom.determination sign j).scale q z).re := by
    intro q hq
    have hL0 : 0 ≤ T'.path.referenceLog q z.re := le_trans (le_trans hT₁0 (le_max_left _ _)) (hLog q)
    have hret := geom.retained_buffer sign j q z hq hzRoom
    have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound r
    have hden : (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower ≤
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith) hbuf
    have hdiv : Real.exp (T'.path.referenceLog q z.re) /
        (1 + T'.path.referenceLog q z.re) ^ T.bufferBound ≤
        T'.path.scale q z.re / (1 + T'.path.referenceLog q z.re) ^ geom.bufferPower := by
      rw [FreePath.scale]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hden
    exact hdiv.trans hret
  have hReGe : ∀ q : Fin m, j ≤ q → Rr ≤ ((geom.determination sign j).scale q z).re := by
    intro q hq
    have h1 := hT₁ (T'.path.referenceLog q z.re) ((le_max_left _ _).trans (hLog q))
    exact le_trans (le_max_left _ _) (h1.trans (hReLow q hq))
  have hReGe0 : ∀ q : Fin m, j ≤ q → 0 ≤ ((geom.determination sign j).scale q z).re := by
    intro q hq
    have h1 := hT₁ (T'.path.referenceLog q z.re) ((le_max_left _ _).trans (hLog q))
    have h2 : (0 : ℝ) ≤ max Rr 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_trans h2 (h1.trans (hReLow q hq))
  -- side dominance
  have hside : geom.sideWeight * (∑ q ∈ Finset.univ.filter (j < ·),
      ((geom.determination sign j).scale q z).re) ≤ ((geom.determination sign j).scale j z).re := by
    have hbuf := geom.side_buffer sign j z hz
    have hLj1 : 1 < T'.path.referenceLog j z.re := geom.reference_positive sign j j z.re hzRoom.1
    have hnn : 0 ≤ T'.path.scale j z.re /
        (geom.constant * Real.rpow (T'.path.referenceLog j z.re) (geom.sidePower + 1)) := by
      refine div_nonneg ?_ ?_
      · rw [FreePath.scale]
        exact (Real.exp_pos _).le
      · exact mul_nonneg geom.constant_positive.le (Real.rpow_nonneg (by linarith) _)
    linarith
  -- moduli of the scales from `j` on
  have hnorm : ∀ l : Fin m, j ≤ l → ‖(geom.determination sign j).scale l z‖ ≤
      ((geom.determination sign j).scale j z).re ^ 2 := by
    intro l hjl
    have hgap : T'.path.referenceLog l z.re ≤ T'.path.referenceLog j z.re := by
      rcases eq_or_lt_of_le hjl with h | h
      · rw [h]
      · exact hgapAll j l h
    have hup : ‖(geom.determination sign j).scale l z‖ ≤
        Real.exp (T'.path.referenceLog j z.re + 1) := by
      rw [BandDetermination.scale, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hangular := geom.angular_real sign j l z hjl hzRoom
      linarith [(abs_le.mp hangular).2]
    have hLj0 : 0 ≤ T'.path.referenceLog j z.re :=
      le_trans (le_trans hT₂0 (le_max_right _ _)) (hLog j)
    have hlow := hReLow j le_rfl
    have hsq : Real.exp (T'.path.referenceLog j z.re + 1) ≤
        (Real.exp (T'.path.referenceLog j z.re) /
          (1 + T'.path.referenceLog j z.re) ^ T.bufferBound) ^ 2 := by
      have h2 := hT₂ (T'.path.referenceLog j z.re) ((le_max_right _ _).trans (hLog j))
      have hp : (0 : ℝ) < (1 + T'.path.referenceLog j z.re) ^ (2 * T.bufferBound) :=
        pow_pos (by linarith) _
      have hp' : (0 : ℝ) < (1 + T'.path.referenceLog j z.re) ^ T.bufferBound :=
        pow_pos (by linarith) _
      have hid : (Real.exp (T'.path.referenceLog j z.re) /
          (1 + T'.path.referenceLog j z.re) ^ T.bufferBound) ^ 2 =
          Real.exp (T'.path.referenceLog j z.re) *
            (Real.exp (T'.path.referenceLog j z.re) /
              (1 + T'.path.referenceLog j z.re) ^ (2 * T.bufferBound)) := by
        rw [div_pow, ← pow_mul, mul_comm T.bufferBound 2, sq]
        ring
      rw [hid, Real.exp_add]
      exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have hlow0 : 0 ≤ Real.exp (T'.path.referenceLog j z.re) /
        (1 + T'.path.referenceLog j z.re) ^ T.bufferBound := by positivity
    exact hup.trans (hsq.trans (pow_le_pow_left₀ hlow0 hlow 2))
  -- the plan room
  have hplan : T'.ordinary.value z ∈ stableInitialPlanRoom X C hC A word R' :=
    fitPlanRoom_inside
      (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest
      (stableInitialPlanRoom X C hC A word R') (isOpen_stablePlanRoom X C hC A word _)
      (germ_mem_stablePlanRoom X C hC A word _)
      ((T'.room_ordinary_range hzRoom).2)
  refine ⟨hscaleEq, ?_, ?_, T'.side_weight_guard, ?_, ?_, ?_⟩
  · intro q hq
    rw [hscaleEq]
    exact hReGe q hq
  · simp only [hscaleEq]
    exact hside
  · intro f l hjf hfl
    rw [hscaleEq, hscaleEq]
    have hratio := geom.later_ratio sign j f l z hjf hfl hz
    have hf0 : 0 ≤ ((geom.determination sign j).scale f z).re := hReGe0 f hjf.le
    exact hratio.trans (mul_le_mul_of_nonneg_right herrε hf0)
  · intro l hl
    rw [hscaleEq, hscaleEq]
    exact hnorm l hl
  · rw [hOrd]
    exact hplan

end Hilbert16.OneRateLayers
