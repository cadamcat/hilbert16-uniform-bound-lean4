import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Presentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers.RatioCorrections

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

/-- The ordinary slot factors are real on real ordinary chart points. -/
theorem slot_factor_real (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ω ν : ℝ) (s : FastSlot m) (x : Space n)
    (hx : x ∈ Metric.ball b E.radius) : (fastSlotFactor g Y ω ν s (complexify x)).im = 0 := by
  have hclock (c : Fin 2) : (Y.clock c).value (complexify x) =
      (clockOrdinaryPart (A.clockExpression c) x : ℂ) := (Y.clock c).real_agreement x hx
  have hbg (l : Fin m) : E.background (complexify x) l = (D.background x l : ℂ) := E.real_agreement x hx l
  cases s <;> simp [fastSlotFactor, hclock, hbg, Complex.exp_im]

/-- At charge one the side weight bounds every exponent row, for either clock order. -/
theorem slot_weight_bound (g : MixedUnbalancedGeometry A d) (u : FastSlotIndex g)
    (f : Fin m) :
    4 * ∑ l, |if l = f then 0 else fastSlotExponent g (fastOmega S : ℝ) 1 u.1 l /
      fastSlotExponent g (fastOmega S : ℝ) 1 u.1 f| ≤ fastExtraWeight g := by
  let v := fastSlotExponent g (fastOmega S : ℝ) 1 u.1
  have hterm (l : Fin m) : |if l = f then 0 else v l / v f| ≤
      ∑ l' : Fin m, |v l| / |v l'| := by
    by_cases hlf : l = f
    · simp [hlf]
      positivity
    · rw [if_neg hlf, abs_div]
      exact Finset.single_le_sum (f := fun l' : Fin m => |v l| / |v l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ f)
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  have hslot := Finset.single_le_sum
    (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
    (fun s _ => by positivity) (Finset.mem_univ u)
  exact mul_le_mul_of_nonneg_left (hsum.trans hslot) (by norm_num)

/-- Correction coordinates do not depend on the charge or the damping parameter. -/
theorem correction_coord_eq (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (j : ℕ) (x : ComplexSpace (n + k)) (t : Fin (Fintype.card (FastSlotIndex g))) :
    fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y hω ν hν).pointAt j x).1 t =
      fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((fastBasePres g Y (fastOmega_pos S) 1 (by norm_num)).pointAt j x).1 t := by
  cases hs : ((fastSlotEquiv g).symm t).1 <;>
    simp [fastThetaCoeff, hs, fastBasePres, FlagPresentation.pointAt,
      FlagPresentation.Early, FlagPresentation.argument, fastSlotExponent, fastSlotFactor]

/-- Both clock correction sums are small in modulus and relative imaginary phase. -/
theorem corrections_small (g : MixedUnbalancedGeometry A d)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (4 * ρ) ⊆ (fastChartData A).ordinaryDomain)
    (W : PacketRequest m n k b) (hW : 2 + fastExtraWeight g ≤ W.minimumSideWeight)
    (M : ℝ) (p : ℕ) (εm : VanishingModulus) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict ρ hρ)
          ((fastExtension D).restrict ρ hρ).domain M p εm T →
        ∀ sign (j : Fin m) z, j ≤ g.ratioNode → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re → ChartTestRooms ((fastExtension D).restrict ρ hρ) T →
          ∀ c : Fin 2,
            let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
            let Θ := ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t
            ‖Θ‖ ≤ ε ∧ |Θ.im| ≤ ε * |z.im| * T.path.rate g.ratioNode z.re := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  let B : ℝ := 1 + ∑ t : Fin P.count,
    (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖)
  have hB : 0 < B := by dsimp [B]; positivity
  have hside (t : Fin P.count) (ht : flagFirstIndex (P.exponent t) < m) :
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ W.minimumSideWeight := by
    have hh := slot_weight_bound g ((fastSlotEquiv g).symm t) ⟨flagFirstIndex (P.exponent t), ht⟩
    have hh' : 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ fastExtraWeight g := hh
    linarith
  obtain ⟨H₀, hH₀, hsmall⟩ := presentation_small P ρ hρ hball
    (fun t x hx => slot_factor_real g (fastChartData A) (fastOmega S) 1 _ x hx)
    g.ratioNode W hside M p εm (ε / B) (div_pos hε hB)
  let H : RateThreshold m := ⟨H₀.comparisons ++ [(.logarithm g.ratioNode, M)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hH₀ e he
    · exact Or.inl ⟨g.ratioNode, rfl⟩
  intro T hT sign j z hjr hz hready hCR c
  change ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t‖ ≤ ε ∧ _
  have hr₀ : H₀.Ready T.path z.re := by
    intro e he
    exact hready e (List.mem_append_left _ he)
  have hslot (t : Fin P.count) : ‖(P.pointAt j.val (T.input z)).1 t‖ ≤ ε / B ∧
      |((P.pointAt j.val (T.input z)).1 t).im| ≤ ε / B * |z.im| := by
    by_cases he : P.Early j.val t
    · simp [FlagPresentation.pointAt, he]
      constructor <;> positivity
    · simpa [FlagPresentation.pointAt, he] using hsmall T hT hCR sign j z hjr hz hr₀ t he
  have hcoeff : (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤ B := by
    have hterm (t : Fin P.count) : ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
        ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
          ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := by
      fin_cases c
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    have hs := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
    dsimp [B]
    linarith
  have hcoefreal (t : Fin P.count) : (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).im = 0 := by
    cases hs : ((fastSlotEquiv g).symm t).1 <;> simp [fastThetaCoeff, hs, apply_ite, ← Complex.ofReal_div, ← Complex.ofReal_inv]
  have hnr (t : Fin P.count) : |(fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).re| =
      ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ := by
    have he : ((fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).re : ℂ) =
        fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 := by
      apply Complex.ext <;> simp [hcoefreal]
    calc
      |(fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).re| =
          ‖((fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).re : ℂ)‖ := by simp
      _ = _ := by rw [he]
  have hnorm : ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t‖ ≤ ε := by
    calc
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t‖ ≤
          ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ε / B) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hslot t).1 (norm_nonneg _))
      _ = (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ε / B) := by rw [Finset.sum_mul]; rfl
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_right hcoeff (div_pos hε hB).le
      _ = ε := by field_simp
  have him : |(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t).im| ≤ ε * |z.im| := by
    calc
      |(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (P.pointAt j.val (T.input z)).1 t).im| ≤
          ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * (ε / B * |z.im|) := by
        rw [Complex.im_sum]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro t _
        simp only [Complex.mul_im, hcoefreal t, zero_mul, add_zero, abs_mul, hnr t]
        exact mul_le_mul_of_nonneg_left (hslot t).2 (norm_nonneg _)
      _ = (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * (ε / B * |z.im|) := by rw [Finset.sum_mul]; rfl
      _ ≤ B * (ε / B * |z.im|) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ε * |z.im| := by field_simp
  refine ⟨hnorm, him.trans ?_⟩
  have hcM := hT.2.2.2.2.2.2.2.1
  have hlog : M ≤ T.path.referenceLog g.ratioNode z.re :=
    hready (.logarithm g.ratioNode, M) (by simp [H])
  have hrate : 1 ≤ T.path.rate g.ratioNode z.re := by
    apply le_trans ?_ (T.geometry.real_rate_bounds sign j g.ratioNode z.re hz.1).1
    rw [le_div_iff₀ T.geometry.constant_positive]
    simpa only [one_mul] using hcM.trans hlog
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hrate (mul_nonneg hε.le (abs_nonneg _))

end Hilbert16.MixedLayers.RatioCorrections
