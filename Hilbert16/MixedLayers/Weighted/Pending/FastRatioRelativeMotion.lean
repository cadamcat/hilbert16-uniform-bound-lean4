import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The retained ratio moves by a small relative amount on small balls

Up to the first index of the inverse ratio scale, the retained ratio at the extraction point of band `j` changes on
balls of radius `ε (C₀ W)^{-(m+1)}` by at most `ε κ₅` times its own size: the ratio unit, the inverse slot and the two
correction factors all move relatively.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


/-- A sum of products whose second factors are bounded by `r`, with the coefficient sum at most `Sc`. -/
private theorem ratioRel_sum_le {cnt : ℕ} (c v : Fin cnt → ℂ) {Sc r : ℝ} (hS : ∑ t, ‖c t‖ ≤ Sc)
    (hr : 0 ≤ r) (hv : ∀ t, ‖v t‖ ≤ r) : ‖∑ t, c t * v t‖ ≤ Sc * r := by
  calc ‖∑ t, c t * v t‖ ≤ ∑ t, ‖c t * v t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ * r := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv t) (norm_nonneg _)
    _ = (∑ t, ‖c t‖) * r := by rw [Finset.sum_mul]
    _ ≤ Sc * r := mul_le_mul_of_nonneg_right hS hr

/-- Four factors within `δ ≤ 1/4` of one have a product within `8δ` of one. -/
private theorem ratioRel_four_mul {a b c d : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (ha : ‖a - 1‖ ≤ δ) (hb : ‖b - 1‖ ≤ δ) (hc : ‖c - 1‖ ≤ δ) (hd : ‖d - 1‖ ≤ δ) :
    ‖a * b * c * d - 1‖ ≤ 8 * δ := by
  have hA : ‖a‖ ≤ 5 / 4 := by
    have h := norm_sub_norm_le a 1
    rw [norm_one] at h
    linarith
  have hB : ‖b‖ ≤ 5 / 4 := by
    have h := norm_sub_norm_le b 1
    rw [norm_one] at h
    linarith
  have hC : ‖c‖ ≤ 5 / 4 := by
    have h := norm_sub_norm_le c 1
    rw [norm_one] at h
    linarith
  have hD : ‖d‖ ≤ 5 / 4 := by
    have h := norm_sub_norm_le d 1
    rw [norm_one] at h
    linarith
  have hCD : ‖c * d‖ ≤ 2 := by
    rw [norm_mul]
    have h1 : ‖c‖ * ‖d‖ ≤ 5 / 4 * (5 / 4) := mul_le_mul hC hD (norm_nonneg _) (by norm_num)
    linarith
  have hBCD : ‖b * c * d‖ ≤ 2 := by
    rw [norm_mul, norm_mul]
    have h1 : ‖b‖ * ‖c‖ ≤ 5 / 4 * (5 / 4) := mul_le_mul hB hC (norm_nonneg _) (by norm_num)
    have h2 : ‖b‖ * ‖c‖ * ‖d‖ ≤ 5 / 4 * (5 / 4) * (5 / 4) :=
      mul_le_mul h1 hD (norm_nonneg _) (by norm_num)
    linarith
  have e1 : ‖(a - 1) * (b * c * d)‖ ≤ δ * 2 := by
    rw [norm_mul]
    exact mul_le_mul ha hBCD (norm_nonneg _) hδ
  have e2 : ‖(b - 1) * (c * d)‖ ≤ δ * 2 := by
    rw [norm_mul]
    exact mul_le_mul hb hCD (norm_nonneg _) hδ
  have e3 : ‖(c - 1) * d‖ ≤ δ * (5 / 4) := by
    rw [norm_mul]
    exact mul_le_mul hc hD (norm_nonneg _) hδ
  have hsum : ‖(b - 1) * (c * d) + ((c - 1) * d + (d - 1))‖ ≤ δ * 2 + (δ * (5 / 4) + δ) :=
    (norm_add_le _ _).trans (add_le_add e2 ((norm_add_le _ _).trans (add_le_add e3 hd)))
  have htot : ‖(a - 1) * (b * c * d) + ((b - 1) * (c * d) + ((c - 1) * d + (d - 1)))‖ ≤
      δ * 2 + (δ * 2 + (δ * (5 / 4) + δ)) :=
    (norm_add_le _ _).trans (add_le_add e1 hsum)
  have key : a * b * c * d - 1 =
      (a - 1) * (b * c * d) + ((b - 1) * (c * d) + ((c - 1) * d + (d - 1))) := by
    ring
  rw [key]
  linarith

/-- A quotient moves by at most `η / β` when the numerator moves by at most `η` and the denominator has size
at least `β > 0`. -/
private theorem ratioRel_quot_sub_one {z z₀ : ℂ} {η β : ℝ} (hβ : 0 < β) (hz₀ : β ≤ ‖z₀‖)
    (h : ‖z - z₀‖ ≤ η) : ‖z / z₀ - 1‖ ≤ η / β := by
  have hz₀ne : z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hβ hz₀)
  have hη : 0 ≤ η := (norm_nonneg _).trans h
  rw [div_sub_one hz₀ne, norm_div, div_le_div_iff₀ (lt_of_lt_of_le hβ hz₀) hβ]
  exact mul_le_mul h hz₀ hβ.le hη

/-- If the inverse slot moves by at most `e` times its size, its ratio with the base value is `1 + O(e)`. -/
private theorem ratioRel_inv_ratio {I I₀ : ℂ} {e : ℝ} (hI₀ : I₀ ≠ 0) (he : 0 ≤ e) (he2 : e ≤ 1 / 2)
    (h : ‖I₀ - I‖ ≤ e * ‖I₀‖) : I ≠ 0 ∧ ‖I₀ / I - 1‖ ≤ 2 * e := by
  have hpos : 0 < ‖I₀‖ := norm_pos_iff.mpr hI₀
  have hlow : ‖I₀‖ / 2 ≤ ‖I‖ := by
    have h1 := norm_sub_norm_le I₀ I
    have h2 : e * ‖I₀‖ ≤ 1 / 2 * ‖I₀‖ := mul_le_mul_of_nonneg_right he2 (norm_nonneg _)
    linarith
  have hn : 0 < ‖I‖ := by linarith
  have hIne : I ≠ 0 := norm_pos_iff.mp hn
  refine ⟨hIne, ?_⟩
  rw [div_sub_one hIne, norm_div, div_le_iff₀ hn]
  have h3 : e * ‖I₀‖ ≤ e * (2 * ‖I‖) := mul_le_mul_of_nonneg_left (by linarith) he
  have h4 : e * (2 * ‖I‖) = 2 * e * ‖I‖ := by ring
  linarith
/-- The inverse ratio slot is the first extracted-late slot at the retirement node. -/
private theorem ratioRel_pole_inverse_first {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν),
      flagFirstIndex
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
            (fastPoleRatio g (fastExtension D)).inverseSlot) =
        g.retirementNode.val + 1 - 1 := by
  intro ν hν
  have hex : ∃ l : ℕ, ∃ hl : l < m, (F.coefficient g.ratioNode) ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    rw [Nat.find_eq_iff hex]
    refine ⟨⟨g.retirementNode.isLt, ne_of_gt g.retirement_pos⟩, ?_⟩
    intro l hl h
    obtain ⟨hlm, hne⟩ := h
    have hlt : (⟨l, hlm⟩ : Fin m) < g.retirementNode := by
      rw [Fin.lt_def]
      exact hl
    exact hne (g.retirement_before ⟨l, hlm⟩ hlt)
  have hfirst : flagFirstIndex (F.coefficient g.ratioNode) = Nat.find hex := by
    unfold flagFirstIndex
    rw [dif_pos hex]
  let inverse : FastSlotIndex g := ⟨FastSlot.inverse, by trivial⟩
  have hinverseSlot :
      (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inverse := rfl
  have hslot :
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val =
        FastSlot.inverse := by
    rw [hinverseSlot, Equiv.symm_apply_apply]
  have hinverse :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S : ℝ) ν
      ((fastSlotEquiv g).symm (fastPoleRatio g (fastExtension D)).inverseSlot).val = _
    rw [hslot]
    rfl
  rw [hinverse, hfirst, hfind]
  omega

private theorem ratioRel_background_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (l : Fin m) :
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
private theorem ratioRel_inverse_exp {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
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
    rw [hinv]
    rw [Equiv.symm_apply_apply]
  have hrow :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S : ℝ) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1) = _
    rw [hslot]
    rfl
  have hfactor :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) =
          Complex.exp (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    change fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1)
      (complexOrdinaryPart x) = _
    rw [hslot]
    rfl
  change flagShiftFrom (fastExtension D) 0
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        ((fastPoleRatio g (fastExtension D)).inverseSlot)) x *
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) = _
  rw [hrow, hfactor]
  simp only [flagShiftFrom, Nat.zero_le, ↓reduceIte]
  rw [show -(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l +
      (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) =
        (-(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l)) +
          (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) by ring,
    ← Complex.exp_add]

set_option maxHeartbeats 1000000



/-- The inverse-slot argument moves by at most `ε κ₃` times its size on small balls, with a constant that does
not depend on the scale bound: the exponential factor of the cited inverse lemma is `1` in this case. -/
private theorem ratioRel_inverse_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ)
    (hν : 0 ≤ ν) :
    ∃ C₀ κ₃ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₃ ∧
      ∀ (j : ℕ) (W s ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x -
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ ≤
          ε * κ₃ * ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
  choose Ls hLs using fun l : Fin m => ratioRel_background_lipschitz (A := A) (g := g) κ l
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
  refine ⟨C₀, 2, hC₀, by norm_num, ?_⟩
  intro j W s ε hj hW hs hε hεle x₀ x hx₀ hxscales hxreal hclose
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    have hp : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
    nlinarith [hp, hbase]
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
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
  have hargx : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x = Complex.exp (-H x) := by
    simpa [H, E, w] using ratioRel_inverse_exp g ν hν x
  have harg₀ : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x₀ = Complex.exp (-H x₀) := by
    simpa [H, E, w₀] using ratioRel_inverse_exp g ν hν x₀
  have hdelta : ‖-(H x - H x₀)‖ ≤ 1 := by
    rw [norm_neg]
    exact hH.trans hεle
  have hExp := Complex.norm_exp_sub_one_le hdelta
  calc
    ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x -
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ =
      ‖Complex.exp (-H x) - Complex.exp (-H x₀)‖ := by rw [hargx, harg₀]
    _ = ‖Complex.exp (-H x₀)‖ * ‖Complex.exp (-(H x - H x₀)) - 1‖ := by
      have heq : Complex.exp (-H x) - Complex.exp (-H x₀) =
          Complex.exp (-H x₀) * (Complex.exp (-(H x - H x₀)) - 1) := by
        have hsum : -H x = -H x₀ + (-(H x - H x₀)) := by ring
        rw [hsum, Complex.exp_add]
        ring
      rw [heq, norm_mul]
    _ = ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ *
        ‖Complex.exp (-(H x - H x₀)) - 1‖ := by rw [← harg₀]
    _ ≤ ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ * (2 * ε) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hdelta' : ‖-(H x - H x₀)‖ ≤ ε := by simpa only [norm_neg] using hH
        exact hExp.trans (mul_le_mul_of_nonneg_left hdelta' (by norm_num))
    _ = ε * 2 *
        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
        ring


private theorem ratioRel_unit_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ L U : ℝ, 0 ≤ L ∧ 1 ≤ U ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖g.ratioUnit (fastExtension D) w‖ ≤ U ∧
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖g.ratioUnit (fastExtension D) w - g.ratioUnit (fastExtension D) w'‖ ≤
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
  have hana : ∀ w ∈ E.domain, AnalyticAt ℂ (g.ratioUnit E) w := by
    intro w hw
    have hlead : AnalyticAt ℂ (fun z => E.background z (g.leadingNode 1)) w :=
      E.background_analytic _ w hw
    have hother : AnalyticAt ℂ (fun z => E.background z (g.leadingNode 0)) w :=
      E.background_analytic _ w hw
    have hratio : AnalyticAt ℂ (fun z => E.background z g.ratioNode) w :=
      E.background_analytic _ w hw
    have harg : AnalyticAt ℂ
        (fun z => E.background z (g.leadingNode 1) - E.background z (g.leadingNode 0) -
          E.background z g.ratioNode) w := hlead.sub hother |>.sub hratio
    change AnalyticAt ℂ
      (fun z => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) *
        Complex.exp (E.background z (g.leadingNode 1) - E.background z (g.leadingNode 0) -
          E.background z g.ratioNode)) w
    exact analyticAt_const.mul harg.cexp'
  have hloc : LocallyLipschitzOn s (g.ratioUnit E) := by
    intro w hw
    obtain ⟨K₀, t, ht, hK⟩ := (hana w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K₀, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K₀, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  have hcont : ContinuousOn (g.ratioUnit E) s := by
    intro w hw
    exact (hana w (hsub hw)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hcont
  refine ⟨(K₀ : ℝ) + 1, |M| + 1, by positivity, ?_, ?_⟩
  · nlinarith [abs_nonneg M]
  intro w hw
  have hnorm : ‖g.ratioUnit E w‖ ≤ M := hM w hw
  have hnorm' : ‖g.ratioUnit E w‖ ≤ |M| + 1 := by linarith [hnorm, le_abs_self M]
  refine ⟨hnorm', ?_⟩
  intro w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnormDiff : ‖g.ratioUnit E w - g.ratioUnit E w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖g.ratioUnit E w - g.ratioUnit E w'‖ ≤ (K₀ : ℝ) * ‖w - w'‖ := hnormDiff
    _ ≤ ((K₀ : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)


/-- The quotient `u N / (I D)` differs from `u₀ N₀ / (I₀ D₀)` by at most `8δ` times the size of the latter, when
each of the four factor ratios is within `δ ≤ 1/4` of one. -/
private theorem ratioRel_alg {u u₀ N N₀ D D₀ I I₀ : ℂ} {δ : ℝ}
    (hu₀ : u₀ ≠ 0) (hN₀ : N₀ ≠ 0) (hD₀ : D₀ ≠ 0) (hD : D ≠ 0) (hI₀ : I₀ ≠ 0) (hI : I ≠ 0)
    (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hu : ‖u / u₀ - 1‖ ≤ δ) (hN : ‖N / N₀ - 1‖ ≤ δ) (hD' : ‖D₀ / D - 1‖ ≤ δ) (hI' : ‖I₀ / I - 1‖ ≤ δ) :
    ‖u * N / (I * D) - u₀ * N₀ / (I₀ * D₀)‖ ≤ 8 * δ * ‖u₀ * N₀ / (I₀ * D₀)‖ := by
  have hprod : u * N / (I * D) =
      u₀ * N₀ / (I₀ * D₀) * (u / u₀ * (N / N₀) * (D₀ / D) * (I₀ / I)) := by
    field_simp
  have h4 := ratioRel_four_mul hδ0 hδ4 hu hN hD' hI'
  have hsub : u * N / (I * D) - u₀ * N₀ / (I₀ * D₀) =
      u₀ * N₀ / (I₀ * D₀) * (u / u₀ * (N / N₀) * (D₀ / D) * (I₀ / I) - 1) := by
    rw [mul_sub, mul_one, ← hprod]
  rw [hsub, norm_mul]
  calc _ ≤ ‖u₀ * N₀ / (I₀ * D₀)‖ * (8 * δ) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = 8 * δ * ‖u₀ * N₀ / (I₀ * D₀)‖ := by ring

/-- Up to the first index of the inverse ratio scale, on complex balls of radius `ε (C₀ W)^{-(m+1)}` about a box point
whose scales from node `j` on are at most `W` and whose slots at the extraction point lie in the slot polydisc, the
retained ratio at the extraction point of band `j` moves by at most `ε κ₅` times its size.
Source: `08-mixed.tex:105–137,646–651`. -/
theorem fastRatio_relative_motion {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ C₀ κ₅ ε₁ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₅ ∧ 0 < ε₁ ∧
      ∀ (j : ℕ) (W ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 < ε → ε ≤ ε₁ →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ κ.box →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀).1 t‖ ≤ κ.slot) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x) -
          (fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)‖ ≤
          ε * κ₅ * ‖(fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)‖ := by
  classical
  obtain ⟨C₁, κ₄, hC₁, hκ₄, hlate⟩ := fastLateArgument_relative_motion g Φ κ ν hν
  obtain ⟨C₂, κ₃, hC₂, hκ₃, hinv⟩ := ratioRel_inverse_motion g Φ κ ν hν
  obtain ⟨Lu, U, hLu, hU, hunit⟩ := ratioRel_unit_lipschitz κ
  have hother : otherMixedClock (1 : Fin 2) = 0 := by
    norm_num [otherMixedClock]
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ,
      c = g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by
    rw [hc₀]
    exact mul_pos (div_pos (g.leading_pos 1) (g.leading_pos 0)) (Real.exp_pos _)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (FastSlotIndex g) : ℝ) :=
    ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  obtain ⟨SS, hSS⟩ : ∃ SS : ℝ, SS = ∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := ⟨_, rfl⟩
  have hSS0 : 0 ≤ SS := by
    rw [hSS]
    exact Finset.sum_nonneg fun s _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSlot : SS * κ.slot ≤ 1 / 8 := by
    have h := κ.slot_small
    rw [← hSS] at h
    linarith [κ.slot_pos]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = κ₄ * N * κ.slot := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg hκ₄ hN0) κ.slot_pos.le
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = Lu / c₀ + 2 * SS * M + 2 * κ₃ := ⟨_, rfl⟩
  have hLuc : 0 ≤ Lu / c₀ := div_nonneg hLu hc₀pos.le
  have hSM : 0 ≤ 2 * SS * M := mul_nonneg (mul_nonneg (by norm_num) hSS0) hM0
  have hKc0 : 0 ≤ Kc := by rw [hKc]; linarith
  have hKcLu : Lu / c₀ ≤ Kc := by rw [hKc]; linarith
  have hKcM : 2 * SS * M ≤ Kc := by rw [hKc]; linarith
  have hKc2 : 2 * κ₃ ≤ Kc := by rw [hKc]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * Kc + κ₄ * N + 2 := ⟨_, rfl⟩
  have hκN : 0 ≤ κ₄ * N := mul_nonneg hκ₄ hN0
  have hZpos : 0 < Z := by rw [hZ]; linarith
  refine ⟨max C₁ C₂, 8 * Kc, min (min 1 κ.radius) (1 / Z), le_max_of_le_left hC₁, by linarith,
    lt_min (lt_min one_pos κ.radius_pos) (one_div_pos.mpr hZpos), ?_⟩
  intro j W ε hj hW hε hεle x₀ x hx₀ hscales hslot hclose
  have hW0 : 0 ≤ W := by linarith
  have hε0 : 0 ≤ ε := hε.le
  have hεA : ε ≤ 1 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεR : ε ≤ κ.radius := le_trans hεle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεZ : ε * Z ≤ 1 := (le_div_iff₀ hZpos).mp (le_trans hεle (min_le_right _ _))
  have hεZe : ε * Z = 4 * (Kc * ε) + κ₄ * N * ε + 2 * ε := by rw [hZ]; ring
  have hKε0 : 0 ≤ Kc * ε := mul_nonneg hKc0 hε0
  have hκNε0 : 0 ≤ κ₄ * N * ε := mul_nonneg hκN hε0
  have hKε : Kc * ε ≤ 1 / 4 := by linarith
  have hκNε : κ₄ * N * ε ≤ 1 := by linarith
  have hκ₃ε : κ₃ * ε ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right hKc2 hε0]
  have hεM : ε * M ≤ κ.slot := by
    have h1 : ε * M = (κ₄ * N * ε) * κ.slot := by rw [hM]; ring
    rw [h1]
    exact mul_le_of_le_one_left κ.slot_pos.le hκNε
  have hεM0 : 0 ≤ ε * M := mul_nonneg hε0 hM0
  have hC1W : 0 < C₁ * W := mul_pos (by linarith) (by linarith)
  have hC2W : 0 < C₂ * W := mul_pos (by linarith) (by linarith)
  have hball₁ : ‖x - x₀‖ < ε / (C₁ * W) ^ (m + 1) :=
    lt_of_lt_of_le hclose (div_le_div_of_nonneg_left hε0 (pow_pos hC1W _)
      (pow_le_pow_left₀ hC1W.le (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0) _))
  have hball₂ : ‖x - x₀‖ < ε / (C₂ * W) ^ (m + 1) :=
    lt_of_lt_of_le hclose (div_le_div_of_nonneg_left hε0 (pow_pos hC2W _)
      (pow_le_pow_left₀ hC2W.le (mul_le_mul_of_nonneg_right (le_max_right _ _) hW0) _))
  have hC0 : 1 ≤ max C₁ C₂ := le_max_of_le_left hC₁
  have hdist : ‖x - x₀‖ ≤ ε :=
    (lt_of_lt_of_le hclose (div_le_self hε0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC0 hW)))).le
  have hx₀I : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hx₀)
  have hx₀B : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos])
      (Metric.ball_subset_closedBall (κ.box_inner hx₀))
  have hx₀3 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) :=
    Metric.closedBall_subset_closedBall (by linarith [κ.radius_pos])
      (Metric.ball_subset_closedBall (κ.box_inner hx₀))
  have hwd : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [complexOrdinaryPart] using (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hwε : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ε := hwd.trans hdist
  have hwB : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    rw [Metric.mem_closedBall]
    have h1 := dist_triangle (complexOrdinaryPart x) (complexOrdinaryPart x₀) (fun i => (b i : ℂ))
    have h2 : dist (complexOrdinaryPart x) (complexOrdinaryPart x₀) ≤ ε := by
      rw [dist_eq_norm]
      exact hwε
    have h3 : dist (complexOrdinaryPart x₀) (fun i => (b i : ℂ)) < κ.radius / 2 :=
      Metric.mem_ball.mp (κ.box_inner hx₀)
    linarith
  have hu₀ : c₀ ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ := by
    rw [hc₀]
    exact fastRatioUnit_lower_ball g Φ κ _ hx₀3
  have hu₀ne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hc₀pos hu₀)
  have hdu : ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x) -
      g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀)‖ ≤ Lu * ε :=
    ((hunit _ hwB).2 _ hx₀B).trans (mul_le_mul_of_nonneg_left hwε hLu)
  have hru : ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x) /
      g.ratioUnit (fastExtension D) (complexOrdinaryPart x₀) - 1‖ ≤ Kc * ε := by
    refine (ratioRel_quot_sub_one (η := Lu * ε) hc₀pos hu₀ hdu).trans ?_
    rw [show Lu * ε / c₀ = Lu / c₀ * ε by ring]
    exact mul_le_mul_of_nonneg_right hKcLu hε0
  obtain ⟨vx, hvx⟩ : ∃ v : Fin (Fintype.card (FastSlotIndex g)) → ℂ, v = ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1 :=
    ⟨_, rfl⟩
  obtain ⟨vx₀, hvx₀⟩ : ∃ v : Fin (Fintype.card (FastSlotIndex g)) → ℂ, v = ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀).1 :=
    ⟨_, rfl⟩
  have hslot' : ∀ t, ‖vx₀ t‖ ≤ κ.slot := by
    intro t
    rw [hvx₀]
    exact hslot t
  have hdiff : ∀ t, ‖vx t - vx₀ t‖ ≤ ε * M := by
    intro t
    by_cases hE : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t
    · have h1 : vx t = 0 := by
        rw [hvx]
        simp [FlagPresentation.pointAt, hE]
      have h2 : vx₀ t = 0 := by
        rw [hvx₀]
        simp [FlagPresentation.pointAt, hE]
      rw [h1, h2, sub_zero, norm_zero]
      exact hεM0
    · have h1 : vx t = (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x := by
        rw [hvx]
        simp [FlagPresentation.pointAt, hE]
      have h2 : vx₀ t = (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀ := by
        rw [hvx₀]
        simp [FlagPresentation.pointAt, hE]
      rw [h1, h2]
      have hl := hlate j W ε hW hε hεA x₀ x hx₀I hscales hball₁ t hE
      have hterm : ∀ t' : Fin (Fintype.card (FastSlotIndex g)),
          (if (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t' then (0 : ℝ)
            else ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t' x₀‖) ≤ κ.slot := by
        intro t'
        split_ifs with h'
        · exact κ.slot_pos.le
        · have h3 : ‖vx₀ t'‖ ≤ κ.slot := hslot' t'
          have h4 : vx₀ t' = (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t' x₀ := by
            rw [hvx₀]
            simp [FlagPresentation.pointAt, h']
          rw [h4] at h3
          exact h3
      have hsumle : ∑ t' : Fin (Fintype.card (FastSlotIndex g)),
          (if (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t' then (0 : ℝ)
            else ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t' x₀‖)
          ≤ N * κ.slot := by
        calc _ ≤ ∑ t' : Fin (Fintype.card (FastSlotIndex g)), κ.slot :=
              Finset.sum_le_sum fun t' _ => hterm t'
          _ = N * κ.slot := by
              rw [hN]
              simp [Finset.sum_const, Finset.card_univ]
      calc _ ≤ ε * κ₄ * ∑ t' : Fin (Fintype.card (FastSlotIndex g)),
              (if (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t' then (0 : ℝ)
                else ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t' x₀‖) := hl
        _ ≤ ε * κ₄ * (N * κ.slot) := mul_le_mul_of_nonneg_left hsumle (mul_nonneg hε0 hκ₄)
        _ = ε * M := by rw [hM]; ring
  have hdiff' : ∀ t, ‖vx₀ t - vx t‖ ≤ ε * M := fun t => by
    rw [norm_sub_rev]
    exact hdiff t
  have hvxb : ∀ t, ‖vx t‖ ≤ 2 * κ.slot := by
    intro t
    have h1 := norm_sub_norm_le (vx t) (vx₀ t)
    have h2 := hdiff t
    linarith [hslot' t]
  have hSum : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      (‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ +
        ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖) = SS := by
    rw [hSS]
    exact Equiv.sum_comp (fastSlotEquiv g).symm
      (fun s : FastSlotIndex g => ‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)
  have hSN : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ ≤ SS := by
    rw [← hSum]
    apply Finset.sum_le_sum
    intro t _
    linarith [norm_nonneg (fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1)]
  have hSD : ∑ t : Fin (Fintype.card (FastSlotIndex g)),
      ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ ≤ SS := by
    rw [← hSum]
    apply Finset.sum_le_sum
    intro t _
    linarith [norm_nonneg (fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)]
  have hvalue : ∀ (v : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
      (w : ComplexSpace n),
      (fastPoleRatio g (fastExtension D)).value (v, w) =
        g.ratioUnit (fastExtension D) w *
            (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * v t) /
          (v (fastPoleRatio g (fastExtension D)).inverseSlot *
            (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * v t)) := by
    intro v w
    simp only [RationalPoleRatio.value, fastPoleRatio, hother]
  have hpx : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x =
      (vx, complexOrdinaryPart x) := by
    subst hvx
    rfl
  have hpx₀ : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀ =
      (vx₀, complexOrdinaryPart x₀) := by
    subst hvx₀
    rfl
  obtain ⟨Nx, hNx⟩ : ∃ z : ℂ,
      z = 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * vx t := ⟨_, rfl⟩
  obtain ⟨Nz, hNz⟩ : ∃ z : ℂ,
      z = 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * vx₀ t := ⟨_, rfl⟩
  obtain ⟨Dx, hDx⟩ : ∃ z : ℂ,
      z = 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * vx t := ⟨_, rfl⟩
  obtain ⟨Dz, hDz⟩ : ∃ z : ℂ,
      z = 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * vx₀ t := ⟨_, rfl⟩
  have hNzn : ‖Nz - 1‖ ≤ 1 / 8 := by
    have e : Nz - 1 = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * vx₀ t := by
      rw [hNz]; ring
    rw [e]
    exact (ratioRel_sum_le (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) vx₀ hSN
      κ.slot_pos.le hslot').trans hSlot
  have hNxn : ‖Nx - 1‖ ≤ 1 / 4 := by
    have e : Nx - 1 = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * vx t := by
      rw [hNx]; ring
    rw [e]
    have h := ratioRel_sum_le (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) vx hSN
      (by linarith [κ.slot_pos]) hvxb
    linarith [hSlot]
  have hDzn : ‖Dz - 1‖ ≤ 1 / 8 := by
    have e : Dz - 1 = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * vx₀ t := by
      rw [hDz]; ring
    rw [e]
    exact (ratioRel_sum_le (fun t => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) vx₀ hSD
      κ.slot_pos.le hslot').trans hSlot
  have hDxn : ‖Dx - 1‖ ≤ 1 / 4 := by
    have e : Dx - 1 = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * vx t := by
      rw [hDx]; ring
    rw [e]
    have h := ratioRel_sum_le (fun t => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) vx hSD
      (by linarith [κ.slot_pos]) hvxb
    linarith [hSlot]
  have hNd : ‖Nx - Nz‖ ≤ SS * (ε * M) := by
    have e : Nx - Nz = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * (vx t - vx₀ t) := by
      rw [hNx, hNz]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact ratioRel_sum_le (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
      (fun t => vx t - vx₀ t) hSN hεM0 hdiff
  have hDd : ‖Dz - Dx‖ ≤ SS * (ε * M) := by
    have e : Dz - Dx = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * (vx₀ t - vx t) := by
      rw [hDx, hDz]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    exact ratioRel_sum_le (fun t => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1)
      (fun t => vx₀ t - vx t) hSD hεM0 hdiff'
  have hNzbig : 7 / 8 ≤ ‖Nz‖ := by
    have h := norm_sub_norm_le (1 : ℂ) Nz
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hNxbig : 3 / 4 ≤ ‖Nx‖ := by
    have h := norm_sub_norm_le (1 : ℂ) Nx
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hDzbig : 7 / 8 ≤ ‖Dz‖ := by
    have h := norm_sub_norm_le (1 : ℂ) Dz
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hDxbig : 3 / 4 ≤ ‖Dx‖ := by
    have h := norm_sub_norm_le (1 : ℂ) Dx
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hNzne : Nz ≠ 0 := norm_pos_iff.mp (by linarith)
  have hDzne : Dz ≠ 0 := norm_pos_iff.mp (by linarith)
  have hDxne : Dx ≠ 0 := norm_pos_iff.mp (by linarith)
  have hrN : ‖Nx / Nz - 1‖ ≤ Kc * ε := by
    refine (ratioRel_quot_sub_one (η := SS * (ε * M)) (β := 7 / 8) (by norm_num) hNzbig hNd).trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)]
    linarith [mul_le_mul_of_nonneg_right hKcM hε0]
  have hrD : ‖Dz / Dx - 1‖ ≤ Kc * ε := by
    refine (ratioRel_quot_sub_one (η := SS * (ε * M)) (β := 3 / 4) (by norm_num) hDxbig hDd).trans ?_
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 4)]
    linarith [mul_le_mul_of_nonneg_right hKcM hε0]
  have hreal : ∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ W :=
    fun l hl => (Complex.abs_re_le_norm _).trans (hscales l hl)
  have hinvNE : ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j
      (fastPoleRatio g (fastExtension D)).inverseSlot := by
    unfold FlagPresentation.Early
    rw [ratioRel_pole_inverse_first g ν hν]
    omega
  have hIeq : vx (fastPoleRatio g (fastExtension D)).inverseSlot =
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x := by
    rw [hvx]
    simp [FlagPresentation.pointAt, hinvNE]
  have hI₀eq : vx₀ (fastPoleRatio g (fastExtension D)).inverseSlot =
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x₀ := by
    rw [hvx₀]
    simp [FlagPresentation.pointAt, hinvNE]
  have hIbd : ‖vx₀ (fastPoleRatio g (fastExtension D)).inverseSlot -
      vx (fastPoleRatio g (fastExtension D)).inverseSlot‖ ≤
        κ₃ * ε * ‖vx₀ (fastPoleRatio g (fastExtension D)).inverseSlot‖ := by
    have hi := hinv j W W ε hj hW hW0 hε hεA x₀ x hx₀I hscales hreal hball₂
    rw [hIeq, hI₀eq, norm_sub_rev]
    exact hi.trans (le_of_eq (by ring))
  rw [hpx, hpx₀, hvalue, hvalue]
  rw [← hNx, ← hNz, ← hDx, ← hDz]
  by_cases hI0 : vx₀ (fastPoleRatio g (fastExtension D)).inverseSlot = 0
  · have hIx0 : vx (fastPoleRatio g (fastExtension D)).inverseSlot = 0 := by
      have h0 := hIbd
      rw [hI0, norm_zero, mul_zero, zero_sub, norm_neg] at h0
      exact norm_le_zero_iff.mp h0
    rw [hI0, hIx0]
    simp
  · obtain ⟨hIxne, hrI⟩ := ratioRel_inv_ratio hI0 (mul_nonneg hκ₃ hε0) hκ₃ε hIbd
    have hrI' : ‖vx₀ (fastPoleRatio g (fastExtension D)).inverseSlot /
        vx (fastPoleRatio g (fastExtension D)).inverseSlot - 1‖ ≤ Kc * ε :=
      hrI.trans (by linarith [mul_le_mul_of_nonneg_right hKc2 hε0])
    have key := ratioRel_alg (δ := Kc * ε) hu₀ne hNzne hDzne hDxne hI0 hIxne hKε0 hKε hru hrN hrD hrI'
    exact key.trans (le_of_eq (by ring))

end Hilbert16.MixedLayers
