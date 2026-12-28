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
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The inverse argument and the ratio unit move by a small relative amount on small balls

On complex balls of radius `ε (C₀ W)^{-(m+1)}` about a point of the inner chart ball whose scales from node `j` on are
at most `W` (with `j` at most the retirement node), the inverse argument and the ratio unit change by at most `ε κ`
times their own sizes. No exponential of the size of the scales enters.
Source: `08-mixed.tex:120–126,646–651,664–670,1144–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallUnit_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hloc : LocallyLipschitzOn s (fun w => E.background w l) := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (E.background_analytic l w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem smallUnit_inverseArgument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x =
      Complex.exp (-(∑ l, (F.coefficient g.ratioNode l : ℂ) *
        flagScales (fastExtension D) x l +
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode)) := by
  let inv : FastSlotIndex g := ⟨.inverse, by change True; trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := by
    rfl
  have hslot :
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
        FastSlot.inverse := by
    rw [hinv, Equiv.symm_apply_apply]
  have hrow :
      (smallBasePres g (fastChartData A) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change smallSlotExponent g ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1) = _
    rw [hslot]
    simp [smallSlotExponent, fastSlotExponent]
  have hfactor :
      (smallBasePres g (fastChartData A) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) =
          Complex.exp (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    change smallSlotFactor g (fastChartData A) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1)
      (complexOrdinaryPart x) = _
    rw [hslot]
    simp [smallSlotFactor, fastSlotFactor]
  change flagShiftFrom (fastExtension D) 0
      ((smallBasePres g (fastChartData A) ν hν).exponent
        ((fastPoleRatio g (fastExtension D)).inverseSlot)) x *
      (smallBasePres g (fastChartData A) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) = _
  rw [hrow, hfactor]
  simp only [flagShiftFrom, Nat.zero_le, ↓reduceIte]
  rw [show -(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l +
      (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) =
        (-(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l)) +
          (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) by ring,
    ← Complex.exp_add]

private theorem smallUnit_exp_sub_mul_le (c a b : ℂ) (M : ℝ) (hab : ‖a - b‖ ≤ M) (hM : M ≤ 1) :
    ‖c * Complex.exp a - c * Complex.exp b‖ ≤ ‖c * Complex.exp b‖ * (2 * M) := by
  have h : c * Complex.exp a - c * Complex.exp b =
      c * Complex.exp b * (Complex.exp (a - b) - 1) := by
    have hea : Complex.exp a = Complex.exp b * Complex.exp (a - b) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hea]
    ring
  have hle : ‖Complex.exp (a - b) - 1‖ ≤ 2 * M :=
    (Complex.norm_exp_sub_one_le (hab.trans hM)).trans (mul_le_mul_of_nonneg_left hab (by norm_num))
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

private theorem smallUnit_three_sub_le (p₁ p₂ p₃ q₁ q₂ q₃ : ℂ) (M : ℝ)
    (h₁ : ‖p₁ - q₁‖ ≤ M) (h₂ : ‖p₂ - q₂‖ ≤ M) (h₃ : ‖p₃ - q₃‖ ≤ M) :
    ‖(p₁ - p₂ - p₃) - (q₁ - q₂ - q₃)‖ ≤ 3 * M := by
  have e : (p₁ - p₂ - p₃) - (q₁ - q₂ - q₃) = (p₁ - q₁) - (p₂ - q₂) - (p₃ - q₃) := by ring
  rw [e]
  calc
    ‖(p₁ - q₁) - (p₂ - q₂) - (p₃ - q₃)‖ ≤ ‖(p₁ - q₁) - (p₂ - q₂)‖ + ‖p₃ - q₃‖ :=
      norm_sub_le _ _
    _ ≤ ‖p₁ - q₁‖ + ‖p₂ - q₂‖ + ‖p₃ - q₃‖ := by linarith [norm_sub_le (p₁ - q₁) (p₂ - q₂)]
    _ ≤ 3 * M := by linarith

set_option maxHeartbeats 1000000

/-- Along small balls around a point of the inner chart ball the inverse argument and the ratio unit change by a small
multiple of their own sizes, with constants independent of the scales.

Proof sketch. Inverse argument: as in the proof of `smallInverseArgument_relative_motion`
(`Weighted/Pending/SmallPrefixBall.lean:868`; as in the helpers it uses, e.g. `fastBackground_lipschitz` at
`SmallPrefixBall.lean:777`, as private lemmas here under new names). That proof takes `κ₃ := 2`, `c₃ := 0`, and never
uses the bound `s` on the real parts of the scales: the argument is `exp (-(∑_l c_l Z_l + B(w)))` with `c_l = 0` below
the retirement node (`smallPreChart_pole_inverse_first`), the ratio at `x` and `x₀` is `exp (-Δ)`,
`‖Δ‖ ≤ (∑_l |c_l| + 1) ε`, `‖exp (-Δ) - 1‖ ≤ e (∑_l |c_l| + 1) ε`. Ratio unit:
`g.ratioUnit E w = (L₀/L₁) exp (B_{lead 0}(w) - B_{lead 1}(w) - B_k(w))` (`UnbalancedGeometryDefs.lean:97`), so the ratio
at `w = complexOrdinaryPart x` and `w₀` is `exp Δ'` with `‖Δ'‖ ≤ 3 L ‖w - w₀‖ ≤ 3 L ‖x - x₀‖ ≤ 3 L ε` (the backgrounds are
`L`-Lipschitz on `closedBall (complexify b) (2 κ.radius)`; `‖x - x₀‖ < ε / (C₀ W)^(m+1) ≤ ε / C₀ ≤ κ.radius / 2` keeps
`w` in the ball), and `‖exp Δ' - 1‖ ≤ 3 e L ε`. Take `κ₃` the larger constant and `C₀` as in the copied proof.
Source: `08-mixed.tex:120–126,646–651,1144–1183`. -/
theorem smallBin_inverseUnit_relative_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G) (ν : ℝ)
    (hν : 0 ≤ ν) :
    ∃ C₀ κ₃ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₃ ∧
      ∀ (j : ℕ) (W ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x -
          (smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ ≤
          ε * κ₃ * ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ ∧
        ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x) -
          g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ ≤
          ε * κ₃ * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ := by
  choose Ls hLs using fun l : Fin m => smallUnit_background_lipschitz (A := A) (g := g) κ l
  let L : ℝ := ∑ l, Ls l
  have hLsnonneg : ∀ l : Fin m, 0 ≤ Ls l := fun l => (hLs l).1
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun l _ => hLsnonneg l
  have hL : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ l : Fin m, ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          L * ‖w - w'‖ := by
    intro w hw l w' hw'
    have hsingle : Ls l ≤ ∑ q, Ls q :=
      Finset.single_le_sum (f := Ls) (fun q _ => hLsnonneg q) (Finset.mem_univ l)
    calc
      ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          Ls l * ‖w - w'‖ := (hLs l).2 w hw w' hw'
      _ ≤ L * ‖w - w'‖ := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)
  let rowNorm : ℝ := ∑ l, |F.coefficient g.ratioNode l|
  let R : ℝ := 1 + rowNorm
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let T : ℝ := 4 * (1 + Sc)
  let C₀ : ℝ := 1 + 2 / κ.radius + (L + 1) * R * T
  have hrowNorm : 0 ≤ rowNorm := by positivity
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [hrowNorm]
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hSc : 0 ≤ Sc := by positivity
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  have hLplus : 0 ≤ L + 1 := by linarith [hLnonneg]
  have hRnonneg : 0 ≤ R := by linarith [hR]
  have hTnonneg : 0 ≤ T := by linarith [hT]
  have hprod : 0 ≤ (L + 1) * R * T :=
    mul_nonneg (mul_nonneg hLplus hRnonneg) hTnonneg
  have hinvnonneg : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [hprod, hinvnonneg]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀rad : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    calc
      2 / κ.radius ≤ 1 + 2 / κ.radius := by linarith
      _ ≤ 1 + 2 / κ.radius + (L + 1) * R * T := le_add_of_nonneg_right hprod
  have hC₀big : (L + 1) * R * T ≤ C₀ := by
    dsimp [C₀]
    have hradnonneg : 0 ≤ 1 + 2 / κ.radius := by linarith [hinvnonneg]
    calc
      (L + 1) * R * T ≤ (1 + 2 / κ.radius) + (L + 1) * R * T :=
        le_add_of_nonneg_left hradnonneg
      _ = 1 + 2 / κ.radius + (L + 1) * R * T := by ring
  have hfactorC₀ : (L + 1) * R ≤ C₀ := by
    have hnonneg : 0 ≤ (L + 1) * R := mul_nonneg hLplus hRnonneg
    have hmul := mul_le_mul_of_nonneg_left hT hnonneg
    exact le_trans (by simpa only [mul_one] using hmul) hC₀big
  have hCLR : L * R ≤ C₀ := by
    have hLR : L * R ≤ (L + 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith [hLnonneg]) hRnonneg
    exact le_trans hLR hfactorC₀
  have hC₀T : T ≤ C₀ := by
    have hfac : 1 ≤ (L + 1) * R := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ (L + 1) * R := mul_le_mul (by linarith [hLnonneg]) hR (by norm_num) hLplus
    have hmul := mul_le_mul_of_nonneg_right hfac hTnonneg
    exact le_trans (by simpa only [one_mul] using hmul) hC₀big
  refine ⟨3 * C₀, 2, by linarith, by norm_num, ?_⟩
  intro j W ε hj hW hε hεle x₀ x hx₀ hxscales hclose3
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hb3 : 1 ≤ 3 * C₀ * W := by nlinarith [hC₀, hW]
  have hden3 : den ≤ (3 * C₀ * W) ^ (m + 1) := by
    dsimp [den]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith [hC₀, hW]) (m + 1)
  have hpos3 : 0 < 3 * C₀ := by linarith
  have hpow3 : 3 * C₀ ≤ (3 * C₀ * W) ^ (m + 1) := by
    rw [pow_succ]
    have hp : 1 ≤ (3 * C₀ * W) ^ m := one_le_pow₀ hb3
    have h1 := mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ 3 * C₀ * W by nlinarith [hC₀, hW])
    have h2 := mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 3 * C₀ by linarith)
    nlinarith [h1, h2, hb3]
  have hdistx3 : ‖x - x₀‖ < ε / (3 * C₀) :=
    lt_of_lt_of_le hclose3 (div_le_div_of_nonneg_left hε.le hpos3 hpow3)
  have hdistx : ‖x - x₀‖ < ε / C₀ :=
    lt_of_lt_of_le hdistx3 (div_le_div_of_nonneg_left hε.le hC₀pos (by linarith))
  have hclose : ‖x - x₀‖ < ε / den :=
    lt_of_lt_of_le hclose3 (div_le_div_of_nonneg_left hε.le hdenpos hden3)
  have hordnorm :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < ε / C₀ :=
    lt_of_le_of_lt hordnorm hdistx
  have hInvC₀ : 1 / C₀ ≤ κ.radius / 2 := by
    have h₁ : 1 / C₀ ≤ 1 / (2 / κ.radius) :=
      one_div_le_one_div_of_le (div_pos (by norm_num) κ.radius_pos) hC₀rad
    have h₂ : 1 / (2 / κ.radius) = κ.radius / 2 := by
      field_simp [ne_of_gt κ.radius_pos]
    rw [h₂] at h₁
    exact h₁
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    exact (div_le_div_of_nonneg_right hεle hC₀pos.le).trans hInvC₀
  have hx₀ball : complexOrdinaryPart x₀ ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    exact Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hx₀)
  have hx₀center : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hwdist : dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hxball : complexOrdinaryPart x ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    have hballStrict : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) <
        2 * κ.radius := by
      calc
        dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) ≤
            dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) +
              dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) := dist_triangle _ _ _
        _ < κ.radius + ε / C₀ := add_lt_add hx₀center hwdist
        _ < 2 * κ.radius := by nlinarith [hεC₀, κ.radius_pos]
    exact hballStrict.le
  let E := fastExtension D
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let δ : ℝ := (L + 1) * ‖x - x₀‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδle : δ ≤ (L + 1) * (ε / den) := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith)
  have hbaseT : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T (by linarith [hW])
  have hpowT : (T * W) ^ m ≤ (C₀ * W) ^ m := by gcongr
  have hfactorW : (L + 1) * R ≤ C₀ * W := by
    have hC₀W : C₀ ≤ C₀ * W := by
      calc
        C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW hC₀pos.le
    exact le_trans hfactorC₀ hC₀W
  have hdenBudget : (L + 1) * R * (T * W) ^ m ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      (L + 1) * R * (T * W) ^ m ≤ (C₀ * W) * (T * W) ^ m := by gcongr
      _ ≤ (C₀ * W) * (C₀ * W) ^ m := by gcongr
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 / R := by
    rw [div_le_div_iff₀ hdenpos hRpos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdenBudget
  have hscaleBudget : δ * (T * W) ^ m ≤ ε / R := by
    calc
      δ * (T * W) ^ m ≤ ((L + 1) * (ε / den)) * (T * W) ^ m := by gcongr
      _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε / R := by ring
  have hsmall : δ * (T * W) ^ m ≤ 1 := by
    calc
      δ * (T * W) ^ m ≤ ε / R := hscaleBudget
      _ ≤ 1 := (div_le_one₀ hRpos).2 (by linarith [hεle, hR])
  have hZ : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    have hjl : j ≤ l.val := by
      have hretl : g.retirementNode.val ≤ l.val := Fin.le_def.mp hl
      omega
    simpa [flagScales, E, w₀] using hxscales l hjl
  have hB : ∀ l : Fin m, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
    intro l
    have hLip := hL w hxball l w₀ hx₀ball
    calc
      ‖E.background w l - E.background w₀ l‖ ≤ L * ‖w - w₀‖ := hLip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
      _ ≤ δ := by
        dsimp [δ]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (x - x₀))
  have hX : ∀ t : Fin k, g.retirementNode ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have hcoord : ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
      simpa [complexFreePart] using
        (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
    calc
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := hcoord
      _ ≤ δ := by
        dsimp [δ]
        have hcoeff : 1 ≤ L + 1 := by linarith [hLnonneg]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x - x₀))
  have hpert := flagScaleVector_perturb F g.retirementNode hW hδ hZ hB hX
    (by simpa [T, Sc] using hsmall)
  have hscale : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε / R := by
    intro l hl
    have := hpert l hl
    simpa [flagScales, E, w, w₀, T] using le_trans this hscaleBudget
  let H : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E y l +
      E.background (complexOrdinaryPart y) g.ratioNode
  have hHdiff : H x - H x₀ =
      (∑ l, (F.coefficient g.ratioNode l : ℂ) *
        (flagScales E x l - flagScales E x₀ l)) +
        (E.background w g.ratioNode - E.background w₀ g.ratioNode) := by
    dsimp [H]
    have hsplit :
        (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) +
          E.background (complexOrdinaryPart x) g.ratioNode -
            ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l) +
              E.background (complexOrdinaryPart x₀) g.ratioNode) =
          ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) -
            (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l)) +
              (E.background (complexOrdinaryPart x) g.ratioNode -
                E.background (complexOrdinaryPart x₀) g.ratioNode) := by abel
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hrow :
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤ rowNorm * (ε / R) := by
    calc
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤
          ∑ l, ‖(F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l, |F.coefficient g.ratioNode l| * (ε / R) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hl : g.retirementNode ≤ l
        · have hsl := hscale l hl
          calc
            ‖(F.coefficient g.ratioNode l : ℂ) *
                (flagScales E x l - flagScales E x₀ l)‖ =
                |F.coefficient g.ratioNode l| *
                  ‖flagScales E x l - flagScales E x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |F.coefficient g.ratioNode l| * (ε / R) :=
                mul_le_mul_of_nonneg_left hsl (abs_nonneg _)
        · have hlt : l < g.retirementNode := Fin.lt_def.mpr (lt_of_not_ge hl)
          have hzero := g.retirement_before l hlt
          simp [hzero]
      _ = rowNorm * (ε / R) := by
        dsimp [rowNorm]
        rw [← Finset.sum_mul]
  have hbg : ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤ ε / R := by
    have hLip := hL w hxball g.ratioNode w₀ hx₀ball
    have hLR : L / C₀ ≤ 1 / R := by
      rw [div_le_div_iff₀ hC₀pos hRpos]
      simpa only [one_mul] using hCLR
    calc
      ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤
          L * ‖w - w₀‖ := hLip
      _ ≤ L * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLnonneg
      _ = ε * (L / C₀) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hLR hε.le
      _ = ε / R := by ring
  have hH : ‖H x - H x₀‖ ≤ ε := by
    rw [hHdiff]
    calc
      ‖(∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)) +
          (E.background w g.ratioNode - E.background w₀ g.ratioNode)‖ ≤
          ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ +
              ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ := norm_add_le _ _
      _ ≤ rowNorm * (ε / R) + ε / R := add_le_add hrow hbg
      _ = ε := by
        dsimp [R]
        field_simp [ne_of_gt hRpos]
        ring
  have hargx : (smallBasePres g (fastChartData A) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x = Complex.exp (-H x) := by
    simpa [H, E, w] using smallUnit_inverseArgument_exp g ν hν x
  have harg₀ : (smallBasePres g (fastChartData A) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x₀ = Complex.exp (-H x₀) := by
    simpa [H, E, w₀] using smallUnit_inverseArgument_exp g ν hν x₀
  have hdelta : ‖-(H x - H x₀)‖ ≤ 1 := by
    rw [norm_neg]
    exact hH.trans hεle
  have hExp := Complex.norm_exp_sub_one_le hdelta
  refine ⟨?_, ?_⟩
  · calc
      ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x -
          (smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ =
        ‖Complex.exp (-H x) - Complex.exp (-H x₀)‖ := by rw [hargx, harg₀]
      _ = ‖Complex.exp (-H x₀)‖ * ‖Complex.exp (-(H x - H x₀)) - 1‖ := by
        have heq : Complex.exp (-H x) - Complex.exp (-H x₀) =
            Complex.exp (-H x₀) * (Complex.exp (-(H x - H x₀)) - 1) := by
          have hsum : -H x = -H x₀ + (-(H x - H x₀)) := by ring
          rw [hsum, Complex.exp_add]
          ring
        rw [heq, norm_mul]
      _ = ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ *
          ‖Complex.exp (-(H x - H x₀)) - 1‖ := by rw [← harg₀]
      _ ≤ ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ * (2 * ε) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hdelta' : ‖-(H x - H x₀)‖ ≤ ε := by simpa only [norm_neg] using hH
          exact hExp.trans (mul_le_mul_of_nonneg_left hdelta' (by norm_num))
      _ = ε * 2 * ‖(smallBasePres g (fastChartData A) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by ring
  · have hRU : ∀ w : ComplexSpace n, g.ratioUnit (fastExtension D) w =
        ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) *
          Complex.exp ((fastExtension D).background w (g.leadingNode 0) -
            (fastExtension D).background w (g.leadingNode (otherMixedClock 0)) -
            (fastExtension D).background w g.ratioNode) := fun w => rfl
    rw [hRU (complexOrdinaryPart x), hRU (complexOrdinaryPart x₀)]
    have hwε : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ε / (3 * C₀) :=
      (lt_of_le_of_lt hordnorm hdistx3).le
    have hLC : L ≤ C₀ := (le_mul_of_one_le_right hLnonneg hR).trans hCLR
    have hLdiv : L / C₀ ≤ 1 := (div_le_one hC₀pos).2 hLC
    have hLw := mul_le_mul_of_nonneg_left hwε hLnonneg
    have e3 : 3 * (L * (ε / (3 * C₀))) = ε * (L / C₀) := by ring
    have hεL : ε * (L / C₀) ≤ ε := by
      calc
        ε * (L / C₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left hLdiv hε.le
        _ = ε := mul_one ε
    have hΔ : ‖((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
        (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode (otherMixedClock 0)) -
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) -
        ((fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode 0) -
        (fastExtension D).background (complexOrdinaryPart x₀) (g.leadingNode (otherMixedClock 0)) -
        (fastExtension D).background (complexOrdinaryPart x₀) g.ratioNode)‖ ≤ ε := by
      have h3 := smallUnit_three_sub_le _ _ _ _ _ _ (L * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖)
        (hL (complexOrdinaryPart x) hxball (g.leadingNode 0) (complexOrdinaryPart x₀) hx₀ball)
        (hL (complexOrdinaryPart x) hxball (g.leadingNode (otherMixedClock 0))
          (complexOrdinaryPart x₀) hx₀ball)
        (hL (complexOrdinaryPart x) hxball g.ratioNode (complexOrdinaryPart x₀) hx₀ball)
      linarith [h3, hLw, e3, hεL]
    have hgoal := smallUnit_exp_sub_mul_le
      ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) _ _ ε hΔ hεle
    exact hgoal.trans_eq (by ring)

end Hilbert16.MixedLayers
