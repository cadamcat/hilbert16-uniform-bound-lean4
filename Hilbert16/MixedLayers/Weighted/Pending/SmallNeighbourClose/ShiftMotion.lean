import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallOmegaPos
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
/-!
# The small-damping argument on a small ball before its first index

Up to the leading node of the other clock the damping argument `D = e^{-ω L}` is not extracted, so at the band point it
is the exponential of the other clock. On a small ball about a point whose scales from the band on are at most `W`, the
other clock moves by at most `log 2 / ω`, so `D` grows by at most the factor `2`.
Source: `08-mixed.tex:105–127,646–651,1041–1048`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- An analytic function is Lipschitz on the closed ball of radius `2ρ` when the ball of radius `4ρ` lies in its domain. -/
private theorem snbs_lipschitz_closedBall
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : ComplexSpace n → Y) (U : Set (ComplexSpace n))
    {c : ComplexSpace n} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball c (4 * ρ) ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall c (2 * ρ), ∀ w' ∈ Metric.closedBall c (2 * ρ),
        ‖f w - f w'‖ ≤ L * ‖w - w'‖ := by
  let s := Metric.closedBall c (2 * ρ)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ U := by
    intro w hw
    apply hball
    exact Metric.closedBall_subset_ball (by nlinarith [hρ]) hw
  have hloc : LocallyLipschitzOn s f := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (hf w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖f w - f w'‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The backgrounds are uniformly Lipschitz on the doubled closed chart ball. -/
private theorem snbs_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
    ∃ LB : ℝ, 0 ≤ LB ∧ ∀ l : Fin m, ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ LB * ‖w - w'‖ := by
  have hsub : Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) ⊆ (fastExtension D).domain := by
    intro w hw
    have h := κ.ball_inside hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hper : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ L * ‖w - w'‖ := fun l =>
    snbs_lipschitz_closedBall (fun w => (fastExtension D).background w l) (fastExtension D).domain
      κ.radius_pos hsub ((fastExtension D).background_analytic l)
  choose Ls hLs0 hLs using hper
  refine ⟨∑ l, Ls l, Finset.sum_nonneg fun l _ => hLs0 l, ?_⟩
  intro l w hw w' hw'
  have hsingle : Ls l ≤ ∑ q, Ls q :=
    Finset.single_le_sum (f := Ls) (fun q _ => hLs0 q) (Finset.mem_univ l)
  calc
    ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤ Ls l * ‖w - w'‖ :=
      hLs l w hw w' hw'
    _ ≤ (∑ q, Ls q) * ‖w - w'‖ := mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)

/-- The ordinary clock parts are uniformly Lipschitz on the doubled closed chart ball. -/
private theorem snbs_clock_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (c : Fin 2) :
    ∃ LR : ℝ, 0 ≤ LR ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖((fastChartData A).clock c).value w - ((fastChartData A).clock c).value w'‖ ≤
            LR * ‖w - w'‖ := by
  have hsubY : (fastChartData A).ordinaryDomain ⊆ ((fastChartData A).clock c).domain := by
    intro w hw
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hw
    fin_cases c
    · exact hw.1.1.2
    · exact hw.1.2
  exact snbs_lipschitz_closedBall ((fastChartData A).clock c).value ((fastChartData A).clock c).domain
    κ.radius_pos (fun w hw => hsubY (κ.ball_inside hw)) ((fastChartData A).clock c).analytic

private theorem snbs_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
    MixedUnbalancedGeometry.clockRow, g.primary_eq c]

private theorem snbs_flagFirstIndex_smul_clockRow {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) {ω : ℝ} (hω : 0 < ω) :
    flagFirstIndex (ω • g.clockRow c) = (g.leadingNode c).val := by
  classical
  have hne : (ω • g.clockRow c) (g.leadingNode c) ≠ 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ne_of_gt (mul_pos hω (g.leading_pos c))
  have hex : ∃ l : ℕ, ∃ hl : l < m, (ω • g.clockRow c) ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode c).val, (g.leadingNode c).isLt, hne⟩
  rw [flagFirstIndex, dif_pos hex]
  refine Nat.le_antisymm (Nat.find_min' hex ⟨(g.leadingNode c).isLt, hne⟩) ?_
  by_contra hcon
  have hcon' : Nat.find hex < (g.leadingNode c).val := Nat.lt_of_not_le hcon
  obtain ⟨hlt, hz⟩ := Nat.find_spec hex
  refine hz ?_
  have hb : g.clockRow c ⟨Nat.find hex, hlt⟩ = 0 := g.leading_before c ⟨Nat.find hex, hlt⟩ hcon'
  rw [Pi.smul_apply, smul_eq_mul, hb, mul_zero]

private theorem snbs_pointAt_slot {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (x : ComplexSpace (n + k))
    (s : FastSlotIndex g) (hs : ¬ (smallBasePres g Y ν hν).Early j (fastSlotEquiv g s)) :
    ((smallBasePres g Y ν hν).pointAt j x).1 (fastSlotEquiv g s) =
      Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales E x l) *
        smallSlotFactor g Y ν s.1 (complexOrdinaryPart x) := by
  have h0 : ((smallBasePres g Y ν hν).pointAt j x).1 (fastSlotEquiv g s) =
      (smallBasePres g Y ν hν).argument (fastSlotEquiv g s) x := by
    simp [FlagPresentation.pointAt, hs]
  rw [h0]
  change flagShiftFrom E 0 (smallSlotExponent g ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1) x *
    smallSlotFactor g Y ν
      ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1 (complexOrdinaryPart x) = _
  rw [(fastSlotEquiv g).symm_apply_apply]
  rfl

/-- Up to the leading node of the other clock the damping argument at the band point is `e^{-ω L}`, `L` the other
clock. Source: `08-mixed.tex:105–127,1041–1048`. -/
theorem smallNeighbour_shift_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ (g.leadingNode (otherMixedClock 0)).val)
    (x : ComplexSpace (n + k)) :
    fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1 .shift trivial =
      Complex.exp (-((smallOmega S : ℝ) : ℂ) * flagComplexClock (fastExtension D)
        (A.clockExpression (otherMixedClock 0)) ((fastChartData A).clock (otherMixedClock 0)) x) := by
  have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
    Equiv.symm_apply_apply _ _
  have hnot : ¬ (smallBasePres g (fastChartData A) ν hν).Early j
      (fastSlotEquiv g ⟨.shift, trivial⟩) := by
    unfold FlagPresentation.Early
    simp only [smallBasePres, hsym, smallSlotExponent, fastSlotExponent]
    rw [snbs_flagFirstIndex_smul_clockRow g (otherMixedClock 0) (smallOmega_pos S)]
    omega
  unfold fastSlotAt
  rw [snbs_pointAt_slot g (fastChartData A) ν hν j x ⟨.shift, trivial⟩ hnot,
    snbs_clock_decompose g (fastChartData A) (otherMixedClock 0) x]
  simp only [smallSlotExponent, smallSlotFactor, fastSlotExponent, fastSlotFactor, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/- Proof sketch. The other clock is `L = ∑_l r_l Z_l + R(w)` (`r` the clock row, vanishing below its leading node,
which is at least `j`). On the ball the backgrounds and the free coordinates move by at most `(L_B + 1) ‖y - x‖`, so the
scales from the leading node on move by at most `(L_B + 1) ‖y - x‖ (4 (1 + ∑|c|) W)^m` (`flagScaleVector_perturb`),
and `R` moves by at most `L_R ‖y - x‖`; the radius `c₁ δ / (W^{m+1} 2^p) ≤ c₁ / W^m` makes the total at most
`log 2 / ω`. Then `‖D(y)‖ ≤ ‖D(x)‖ e^{ω ‖L(y) - L(x)‖} ≤ 2 ‖D(x)‖`. -/
/-- On a small ball about a box point whose scales from band `j ≤ lead` on are at most `W`, the other clock moves by at
most `log 2 / ω`, so the damping argument at the band point at most doubles. Source: `08-mixed.tex:105–127,646–651`. -/
theorem smallNeighbour_shift_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)),
      j ≤ (g.leadingNode (otherMixedClock 0)).val → 1 ≤ (2 : ℝ) ^ p → 1 ≤ W → 0 < δ → δ ≤ 1 →
      complexOrdinaryPart x ∈ κ.box →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
      ∀ y ∈ Metric.ball x (c₁ * δ / (W ^ (m + 1) * 2 ^ p)),
        ‖flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 0))
            ((fastChartData A).clock (otherMixedClock 0)) y -
          flagComplexClock (fastExtension D) (A.clockExpression (otherMixedClock 0))
            ((fastChartData A).clock (otherMixedClock 0)) x‖ ≤ Real.log 2 / (smallOmega S : ℝ) ∧
        ‖fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j y).1 .shift trivial‖ ≤
          2 * ‖fastSlotAt g ((smallBasePres g (fastChartData A) ν hν).pointAt j x).1
            .shift trivial‖ := by
  classical
  set o : Fin 2 := otherMixedClock 0 with ho
  obtain ⟨LB, hLB0, hLB⟩ := snbs_background_lipschitz (A := A) κ
  obtain ⟨LR, hLR0, hLR⟩ := snbs_clock_lipschitz (A := A) κ o
  set Sc : ℝ := ∑ i : Fin m, ∑ l : Fin m, |F.coefficient i l| with hSc
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  set Sr : ℝ := ∑ l : Fin m, |g.clockRow o l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun l _ => abs_nonneg _
  set Q₀ : ℝ := (4 * (1 + Sc)) ^ m with hQ₀
  have hQ₀1 : 1 ≤ Q₀ := one_le_pow₀ (by linarith)
  set ω : ℝ := (smallOmega S : ℝ) with hω
  have hω0 : 0 < ω := smallOmega_pos S
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ : ℝ := Sr * (LB + 1) * Q₀ + LR with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set c₁ : ℝ := min (κ.radius / 2) (min (1 / ((LB + 1) * Q₀)) (Real.log 2 / ω / (Λ + 1))) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by linarith [κ.radius_pos]) (lt_min (by positivity) (by positivity))
  have hc₁r : c₁ ≤ κ.radius / 2 := min_le_left _ _
  have hc₁a : c₁ ≤ 1 / ((LB + 1) * Q₀) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁b : c₁ ≤ Real.log 2 / ω / (Λ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁, hc₁0, ?_⟩
  intro ν hν j p W δ x hj hp hW hδ hδ1 hbox hscale y hy
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  set b' : ComplexSpace n := fun i => (b i : ℂ) with hb'
  have hxinner : complexOrdinaryPart x ∈ Metric.ball b' (κ.radius / 2) := κ.box_inner hbox
  set d : ℝ := ‖y - x‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hWm : 1 ≤ W ^ m := one_le_pow₀ hW
  have hyx : d * W ^ m < c₁ := by
    have h1 : d < c₁ * δ / (W ^ (m + 1) * 2 ^ p) := by rw [hd, ← dist_eq_norm]; exact Metric.mem_ball.mp hy
    have h2 : c₁ * δ / (W ^ (m + 1) * 2 ^ p) ≤ c₁ / W ^ m := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : W ^ m ≤ W ^ (m + 1) * 2 ^ p := by
        calc W ^ m = W ^ m * 1 := (mul_one _).symm
          _ ≤ W ^ m * (W * 2 ^ p) := by gcongr; nlinarith
          _ = W ^ (m + 1) * 2 ^ p := by ring
      calc c₁ * δ * W ^ m ≤ c₁ * 1 * W ^ m := by gcongr
        _ = c₁ * W ^ m := by ring
        _ ≤ c₁ * (W ^ (m + 1) * 2 ^ p) := by gcongr
    have := lt_of_lt_of_le h1 h2
    rwa [lt_div_iff₀ (by positivity)] at this
  have hdc : d ≤ c₁ := by
    have : d ≤ d * W ^ m := le_mul_of_one_le_right hd0 hWm
    linarith
  -- the ordinary parts
  have hwsub : ‖complexOrdinaryPart y - complexOrdinaryPart x‖ ≤ d := by
    refine (pi_norm_le_iff_of_nonneg hd0).mpr fun i => ?_
    have h := norm_le_pi_norm (y - x) (Fin.castAdd k i)
    simpa [complexOrdinaryPart] using h
  have hfsub : ∀ l : Fin k, ‖complexFreePart y l - complexFreePart x l‖ ≤ d := by
    intro l
    change ‖(y - x) (Fin.natAdd n l)‖ ≤ d
    exact norm_le_pi_norm (y - x) (Fin.natAdd n l)
  have hxcb : complexOrdinaryPart x ∈ Metric.closedBall b' (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxinner)
  have hycb : complexOrdinaryPart y ∈ Metric.closedBall b' (2 * κ.radius) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 : ‖complexOrdinaryPart x - b'‖ < κ.radius / 2 := by
      have := Metric.mem_ball.mp hxinner; rwa [dist_eq_norm] at this
    calc ‖complexOrdinaryPart y - b'‖ ≤ ‖complexOrdinaryPart y - complexOrdinaryPart x‖ +
          ‖complexOrdinaryPart x - b'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * κ.radius := by linarith [κ.radius_pos]
  -- the scales from the leading node of the other clock on
  set δ' : ℝ := (LB + 1) * d with hδ'
  have hδ'0 : 0 ≤ δ' := by positivity
  have hBδ : ∀ l, ‖(fastExtension D).background (complexOrdinaryPart y) l -
      (fastExtension D).background (complexOrdinaryPart x) l‖ ≤ δ' := by
    intro l
    calc _ ≤ LB * ‖complexOrdinaryPart y - complexOrdinaryPart x‖ := hLB l _ hycb _ hxcb
      _ ≤ LB * d := by gcongr
      _ ≤ (LB + 1) * d := by nlinarith
  have hXδ : ∀ l, g.leadingNode o ≤ F.freeNode l →
      ‖complexFreePart y l - complexFreePart x l‖ ≤ δ' := by
    intro l _
    calc _ ≤ d := hfsub l
      _ ≤ (LB + 1) * d := by nlinarith
  have hQpow : (4 * (1 + Sc) * W) ^ m = Q₀ * W ^ m := by rw [hQ₀, mul_pow]
  have hsmall : δ' * (4 * (1 + Sc) * W) ^ m ≤ 1 := by
    rw [hQpow]
    calc δ' * (Q₀ * W ^ m) = (LB + 1) * Q₀ * (d * W ^ m) := by rw [hδ']; ring
      _ ≤ (LB + 1) * Q₀ * c₁ := by gcongr
      _ ≤ (LB + 1) * Q₀ * (1 / ((LB + 1) * Q₀)) := by gcongr
      _ = 1 := by field_simp
  have hZ : ∀ l, g.leadingNode o ≤ l →
      ‖flagScaleVector F ((fastExtension D).background (complexOrdinaryPart x)) (complexFreePart x) l‖ ≤ W := by
    intro l hl
    have hjl : j ≤ l.val := hj.trans (Fin.le_iff_val_le_val.mp hl)
    exact hscale l hjl
  have hpert := flagScaleVector_perturb F (g.leadingNode o) hW hδ'0 hZ hBδ hXδ (by rw [← hSc]; exact hsmall)
  rw [← hSc] at hpert
  have hzeta : ∀ l, g.leadingNode o ≤ l →
      ‖flagScales (fastExtension D) y l - flagScales (fastExtension D) x l‖ ≤ (LB + 1) * Q₀ * (d * W ^ m) := by
    intro l hl
    have h := hpert l hl
    calc _ ≤ δ' * (4 * (1 + Sc) * W) ^ m := h
      _ = (LB + 1) * Q₀ * (d * W ^ m) := by rw [hQpow, hδ']; ring
  -- the clock
  have hclock : ‖flagComplexClock (fastExtension D) (A.clockExpression o) ((fastChartData A).clock o) y -
      flagComplexClock (fastExtension D) (A.clockExpression o) ((fastChartData A).clock o) x‖ ≤
        Real.log 2 / ω := by
    rw [snbs_clock_decompose g (fastChartData A) o y, snbs_clock_decompose g (fastChartData A) o x]
    have heq : (∑ l : Fin m, (g.clockRow o l : ℂ) * flagScales (fastExtension D) y l) +
          ((fastChartData A).clock o).value (complexOrdinaryPart y) -
        ((∑ l : Fin m, (g.clockRow o l : ℂ) * flagScales (fastExtension D) x l) +
          ((fastChartData A).clock o).value (complexOrdinaryPart x)) =
        (∑ l : Fin m, (g.clockRow o l : ℂ) *
          (flagScales (fastExtension D) y l - flagScales (fastExtension D) x l)) +
        (((fastChartData A).clock o).value (complexOrdinaryPart y) -
          ((fastChartData A).clock o).value (complexOrdinaryPart x)) := by
      rw [show (∑ l : Fin m, (g.clockRow o l : ℂ) *
          (flagScales (fastExtension D) y l - flagScales (fastExtension D) x l)) =
          (∑ l : Fin m, (g.clockRow o l : ℂ) * flagScales (fastExtension D) y l) -
          ∑ l : Fin m, (g.clockRow o l : ℂ) * flagScales (fastExtension D) x l by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring]
      ring
    rw [heq]
    have hterm : ∀ l : Fin m, ‖(g.clockRow o l : ℂ) *
        (flagScales (fastExtension D) y l - flagScales (fastExtension D) x l)‖ ≤
          |g.clockRow o l| * ((LB + 1) * Q₀ * (d * W ^ m)) := by
      intro l
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hlt : l < g.leadingNode o
      · have hzero : g.clockRow o l = 0 := g.leading_before o l hlt
        rw [hzero, abs_zero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hzeta l (le_of_not_gt hlt)) (abs_nonneg _)
    have hsum : ‖∑ l : Fin m, (g.clockRow o l : ℂ) *
        (flagScales (fastExtension D) y l - flagScales (fastExtension D) x l)‖ ≤
          Sr * ((LB + 1) * Q₀ * (d * W ^ m)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [hSr, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => hterm l
    have hR : ‖((fastChartData A).clock o).value (complexOrdinaryPart y) -
        ((fastChartData A).clock o).value (complexOrdinaryPart x)‖ ≤ LR * (d * W ^ m) := by
      calc _ ≤ LR * ‖complexOrdinaryPart y - complexOrdinaryPart x‖ := hLR _ hycb _ hxcb
        _ ≤ LR * d := by gcongr
        _ ≤ LR * (d * W ^ m) := by gcongr; exact le_mul_of_one_le_right hd0 hWm
    have htot : Sr * ((LB + 1) * Q₀ * (d * W ^ m)) + LR * (d * W ^ m) ≤ Real.log 2 / ω := by
      have h1 : Sr * ((LB + 1) * Q₀ * (d * W ^ m)) + LR * (d * W ^ m) = Λ * (d * W ^ m) := by
        rw [hΛ]; ring
      rw [h1]
      have hdW0 : 0 ≤ d * W ^ m := by positivity
      calc Λ * (d * W ^ m) ≤ (Λ + 1) * c₁ := by nlinarith
        _ ≤ (Λ + 1) * (Real.log 2 / ω / (Λ + 1)) := by gcongr
        _ = Real.log 2 / ω := by field_simp
    calc _ ≤ ‖∑ l : Fin m, (g.clockRow o l : ℂ) *
          (flagScales (fastExtension D) y l - flagScales (fastExtension D) x l)‖ +
          ‖((fastChartData A).clock o).value (complexOrdinaryPart y) -
            ((fastChartData A).clock o).value (complexOrdinaryPart x)‖ := norm_add_le _ _
      _ ≤ Real.log 2 / ω := by linarith
  refine ⟨hclock, ?_⟩
  rw [smallNeighbour_shift_eq g ν hν j hj y, smallNeighbour_shift_eq g ν hν j hj x, ← ho, ← hω]
  set Ly := flagComplexClock (fastExtension D) (A.clockExpression o) ((fastChartData A).clock o) y
  set Lx := flagComplexClock (fastExtension D) (A.clockExpression o) ((fastChartData A).clock o) x
  have hsplit : Complex.exp (-(ω : ℂ) * Ly) = Complex.exp (-(ω : ℂ) * Lx) * Complex.exp (-(ω : ℂ) * (Ly - Lx)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, norm_mul]
  have hexp : ‖Complex.exp (-(ω : ℂ) * (Ly - Lx))‖ ≤ 2 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω0]
    have h1 : ω * ‖Ly - Lx‖ ≤ Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hclock hω0.le
      rwa [mul_div_cancel₀ _ hω0.ne'] at this
    calc Real.exp (ω * ‖Ly - Lx‖) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h1
      _ = 2 := Real.exp_log (by norm_num)
  calc ‖Complex.exp (-(ω : ℂ) * Lx)‖ * ‖Complex.exp (-(ω : ℂ) * (Ly - Lx))‖ ≤
        ‖Complex.exp (-(ω : ℂ) * Lx)‖ * 2 := by gcongr
    _ = 2 * ‖Complex.exp (-(ω : ℂ) * Lx)‖ := by ring

end Hilbert16.MixedLayers
