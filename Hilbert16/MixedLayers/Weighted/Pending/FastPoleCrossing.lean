import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseScale
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFree
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFreeDisc
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioUnitShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLower
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# The crossing of the bin node (fast charts)
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


open scoped BigOperators
private lemma crossing_positive_cos_phase_bound {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hbound : |θ| < 3 * Real.pi / 2) : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · by_contra h
    have hθ : θ ≤ -(Real.pi / 2) := le_of_not_gt h
    have hneg : Real.pi / 2 ≤ -θ := by linarith
    have hup : -θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).1
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg hup
    have hp : 0 < Real.cos (-θ) := by simpa only [Real.cos_neg] using hcos
    linarith
  · by_contra h
    have hθ : Real.pi / 2 ≤ θ := le_of_not_gt h
    have hup : θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).2
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hθ hup
    linarith

private lemma crossing_positive_cos_phase_propagates {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)

private lemma crossing_atHeight_re (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma crossing_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private lemma crossing_atHeight_signedHeight (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private lemma crossing_atHeight_mem_band {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, crossing_atHeight_re, crossing_signedHeight_atHeight]

set_option maxHeartbeats 8000000 in
private theorem crossing_phase_principal
    {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j kb : Fin m}
    (hjk : j ≤ kb) {z : ℂ} (hz : z ∈ (G.room sign j).domain)
    (herr : G.error.value z.re ≤ 1 / 4) (hrateKb : 0 < P.rate kb z.re) :
    ((G.determination sign j).logarithm kb z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign j).start < u := by simpa [u] using hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomstart
  have herror : G.error.value u ≤ (1 / 4 : ℝ) := by simpa [u] using herr
  have hratePos : 0 < P.rate kb u := by simpa [u] using hrateKb
  have hscalePositive (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
      0 < ((G.determination sign j).scale kb w).re := by
    have hlog := G.reference_positive sign j kb w.re hw.1
    have hden : 0 < (1 + P.referenceLog kb w.re) ^ G.bufferPower := by
      apply pow_pos
      linarith
    have hnum : 0 < P.scale kb w.re := by
      change 0 < Real.exp (P.referenceLog kb w.re)
      exact Real.exp_pos _
    have hret := G.retained_buffer sign j kb w hjk hw
    have hscaleRe : 0 < ((G.determination sign j).scale kb w).re :=
      (div_pos hnum hden).trans_le hret
    exact hscaleRe
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
      0 < Real.cos ((G.determination sign j).logarithm kb w).im := by
    have hre := hscalePositive w hw
    change 0 < (Complex.exp ((G.determination sign j).logarithm kb w)).re at hre
    rw [Complex.exp_re] at hre
    by_contra hcos
    have hcos' : Real.cos ((G.determination sign j).logarithm kb w).im ≤ 0 :=
      le_of_not_gt hcos
    have hnonpos : Real.exp ((G.determination sign j).logarithm kb w).re *
        Real.cos ((G.determination sign j).logarithm kb w).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (le_of_lt (Real.exp_pos ((G.determination sign j).logarithm kb w).re)) hcos'
    linarith
  let f : ℝ → ℝ := fun t => ((G.determination sign j).logarithm kb
    (atHeight sign u t)).im
  have hanchor : ∃ t₀ : ℝ,
      atHeight sign u t₀ ∈ (G.room sign j).domain ∧
        f t₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    by_cases hj0 : j.val = 0
    · have hroot := G.root_ray j hj0 sign u hroomstart
      have hline0 : atHeight sign u 0 = (u : ℂ) := by
        apply Complex.ext <;> simp [atHeight]
      have hroom0 : atHeight sign u 0 ∈ (G.room sign j).domain := by
        rw [hline0]
        exact hroot
      have hangle0 := G.angular_imaginary sign j kb (u : ℂ) hjk hroot
      have hphase0 : |f 0| ≤ 0 := by
        simpa [f, hline0] using hangle0
      have hf0 : f 0 = 0 := abs_eq_zero.mp
        (le_antisymm hphase0 (abs_nonneg _))
      have hbound0 : |f 0| < 3 * Real.pi / 2 := by
        rw [hf0]
        nlinarith [Real.pi_pos]
      refine ⟨0, hroom0, ?_⟩
      exact crossing_positive_cos_phase_bound (hcosRoom _ hroom0) hbound0
    · have hjpos : 0 < j.val := by omega
      let p : Fin m := ⟨j.val - 1, by omega⟩
      let gp := (G.room sign p).good u
      have hstartp : (G.room sign p).start < u := by
        rw [G.common_start sign p]
        exact hcommon
      have hsmallp := (G.room sign p).collar_small u hstartp
      have hcollarp := (G.room sign p).collar_positive u hstartp
      have hwidthp := (G.room sign p).side_positive u hstartp
      have horderp := (G.room sign p).ordered u hstartp
      have hgoodLower : (G.room sign p).lower u < gp := by
        exact horderp.1.trans (sub_lt_self _ hcollarp)
      have hgoodUpper : gp < (G.room sign p).upper u := by
        have h₁ : gp < gp + (G.room sign p).collarWidth u := by linarith
        have h₂ : gp + (G.room sign p).collarWidth u <
            (G.room sign p).side u - (G.room sign p).sideWidth u := horderp.2.1
        have h₃ : (G.room sign p).side u - (G.room sign p).sideWidth u <
            (G.room sign p).side u + (G.room sign p).sideWidth u := by linarith
        exact h₁.trans (h₂.trans (h₃.trans horderp.2.2))
      have hwgood : atHeight sign u gp ∈ (G.room sign p).domain := by
        apply (crossing_atHeight_mem_band (G.room sign p) u gp).2
        exact ⟨hstartp, hgoodLower, hgoodUpper⟩
      let wgood := atHeight sign u gp
      let θp := ((G.determination sign p).logarithm p wgood).im
      have hgoodphase := G.good_phase sign p u hstartp
      have hθpabs : |θp| < Real.pi / 2 := by
        cases sign with
        | false =>
            have hneg : θp < 0 := by
              simpa [θp, wgood, gp, lateralSign] using hgoodphase.1
            rw [abs_of_neg hneg]
            simpa [θp, wgood, gp, lateralSign] using hgoodphase.2
        | true =>
            have hpos : 0 < θp := by
              simpa [θp, wgood, gp, lateralSign] using hgoodphase.1
            rw [abs_of_pos hpos]
            simpa [θp, wgood, gp, lateralSign] using hgoodphase.2
      have hratepPos : 0 < P.rate p u := G.rates_positive sign p u hstartp
      have hanglep := G.angular_imaginary sign p p wgood le_rfl hwgood
      have himp : wgood.im = lateralSign sign * gp := by
        simp [wgood, atHeight]
      have hlateralAbs : |lateralSign sign| = 1 := by
        cases sign <;> simp [lateralSign]
      have himpAbs : |wgood.im| = gp := by
        rw [himp, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmallp.1]
      have hanglep' : |θp - wgood.im * P.rate p u| ≤
          G.error.value u * |wgood.im| * P.rate p u := by
        simpa [θp, wgood, atHeight] using hanglep
      have hanglepBound : |θp - wgood.im * P.rate p u| ≤
          (1 / 4 : ℝ) * (gp * P.rate p u) := by
        calc
          |θp - wgood.im * P.rate p u| ≤
              G.error.value u * |wgood.im| * P.rate p u := hanglep'
          _ = G.error.value u * (gp * P.rate p u) := by rw [himpAbs]; ring
          _ ≤ (1 / 4 : ℝ) * (gp * P.rate p u) :=
            mul_le_mul_of_nonneg_right herror (mul_nonneg hsmallp.1.le hratepPos.le)
      have hprodAbs : |wgood.im * P.rate p u| = gp * P.rate p u := by
        rw [abs_mul, himpAbs, abs_of_pos hratepPos]
      have htrianglep : gp * P.rate p u ≤
          |θp| + |wgood.im * P.rate p u - θp| := by
        calc
          gp * P.rate p u = |wgood.im * P.rate p u| := hprodAbs.symm
          _ = |(wgood.im * P.rate p u - θp) + θp| := by congr 1 <;> ring
          _ ≤ |θp| + |wgood.im * P.rate p u - θp| := by
            simpa [add_comm] using abs_add_le (wgood.im * P.rate p u - θp) θp
      have hdiffp : |wgood.im * P.rate p u - θp| ≤
          (1 / 4 : ℝ) * (gp * P.rate p u) := by
        simpa [abs_sub_comm] using hanglepBound
      have htriP : gp * P.rate p u ≤
          |θp| + (1 / 4 : ℝ) * (gp * P.rate p u) := by
        calc
          gp * P.rate p u ≤ |θp| + |wgood.im * P.rate p u - θp| := by
            exact htrianglep
          _ ≤ |θp| + (1 / 4 : ℝ) * (gp * P.rate p u) :=
            by simpa [add_comm] using add_le_add_right hdiffp (|θp|)
      have hgoodRateLower : (3 / 4 : ℝ) * (gp * P.rate p u) ≤ |θp| := by
        linarith [htriP]
      have hgoodRate : gp * P.rate p u < 2 * Real.pi / 3 := by
        have hlt : (3 / 4 : ℝ) * (gp * P.rate p u) < Real.pi / 2 :=
          lt_of_le_of_lt hgoodRateLower hθpabs
        linarith [hlt]
      have henter : (G.room sign j).lower u =
          (G.room sign p).good u - (G.room sign p).collarWidth u := by
        simpa [p] using G.entering_boundary sign j hjpos u hcommon
      have hlowerGood : (G.room sign j).lower u < gp := by
        rw [henter]
        change (G.room sign p).good u - (G.room sign p).collarWidth u <
          (G.room sign p).good u
        exact sub_lt_self _ hcollarp
      have horderj := (G.room sign j).ordered u hroomstart
      have hcollarj := (G.room sign j).collar_positive u hroomstart
      have hwidthj := (G.room sign j).side_positive u hroomstart
      have hlowerUpper : (G.room sign j).lower u < (G.room sign j).upper u := by
        rcases horderj with ⟨ho₁, ho₂, ho₃⟩
        have hmid : (G.room sign j).good u - (G.room sign j).collarWidth u <
            (G.room sign j).upper u := by
          have h₁ : (G.room sign j).good u - (G.room sign j).collarWidth u <
              (G.room sign j).good u + (G.room sign j).collarWidth u := by linarith
          have h₂ : (G.room sign j).side u - (G.room sign j).sideWidth u <
              (G.room sign j).side u + (G.room sign j).sideWidth u := by linarith
          exact h₁.trans (ho₂.trans (h₂.trans ho₃))
        exact ho₁.trans hmid
      have hloMin : (G.room sign j).lower u <
          min ((G.room sign j).upper u) gp := lt_min hlowerUpper hlowerGood
      let t₀ := ((G.room sign j).lower u + min ((G.room sign j).upper u) gp) / 2
      have ht₀Lower : (G.room sign j).lower u < t₀ := by
        dsimp [t₀]
        linarith [hloMin]
      have hlowerPos : 0 < (G.room sign j).lower u := by
        rw [henter]
        change (G.room sign p).good u - (G.room sign p).collarWidth u > 0
        linarith [hsmallp.1, hsmallp.2]
      have ht₀Pos : 0 < t₀ := lt_trans hlowerPos ht₀Lower
      have ht₀Upper : t₀ < (G.room sign j).upper u := by
        dsimp [t₀]
        linarith [min_le_left ((G.room sign j).upper u) gp]
      have ht₀Good : t₀ < gp := by
        dsimp [t₀]
        linarith [min_le_right ((G.room sign j).upper u) gp]
      have hw₀ : atHeight sign u t₀ ∈ (G.room sign j).domain :=
        (crossing_atHeight_mem_band (G.room sign j) u t₀).2
          ⟨hroomstart, ht₀Lower, ht₀Upper⟩
      let w₀ := atHeight sign u t₀
      let θ₀ := ((G.determination sign j).logarithm kb w₀).im
      have him₀ : w₀.im = lateralSign sign * t₀ := by simp [w₀, atHeight]
      have him₀Abs : |w₀.im| = t₀ := by
        rw [him₀, abs_mul, hlateralAbs, one_mul, abs_of_pos ht₀Pos]
      have hpj : p < j := by
        dsimp [p]
        change j.val - 1 < j.val
        omega
      have hpkb : p < kb := lt_of_lt_of_le hpj hjk
      have hrateOrder : P.rate kb u < P.rate p u :=
        G.real_rate_order sign j p kb u hroomstart hpkb
      have ht₀Rate : t₀ * P.rate kb u ≤ gp * P.rate p u := by
        calc
          t₀ * P.rate kb u ≤ gp * P.rate kb u :=
            mul_le_mul_of_nonneg_right (ht₀Good.le) hratePos.le
          _ ≤ gp * P.rate p u :=
            mul_le_mul_of_nonneg_left hrateOrder.le hsmallp.1.le
      have hangle0 := G.angular_imaginary sign j kb w₀ hjk hw₀
      have hangle0' : |θ₀ - w₀.im * P.rate kb u| ≤
          G.error.value u * |w₀.im| * P.rate kb u := by
        simpa [θ₀, w₀, atHeight] using hangle0
      have hangle0Bound : |θ₀ - w₀.im * P.rate kb u| ≤
          (1 / 4 : ℝ) * (t₀ * P.rate kb u) := by
        calc
          |θ₀ - w₀.im * P.rate kb u| ≤
              G.error.value u * |w₀.im| * P.rate kb u := hangle0'
          _ = G.error.value u * (t₀ * P.rate kb u) := by rw [him₀Abs]; ring
          _ ≤ (1 / 4 : ℝ) * (t₀ * P.rate kb u) :=
            mul_le_mul_of_nonneg_right herror
              (mul_nonneg ht₀Pos.le hratePos.le)
      have hprod0Abs : |w₀.im * P.rate kb u| =
          t₀ * P.rate kb u := by
        rw [abs_mul, him₀Abs, abs_of_pos hratePos]
      have htriangle0 : |θ₀| ≤
          |θ₀ - w₀.im * P.rate kb u| + |w₀.im * P.rate kb u| := by
        calc
          |θ₀| = |(θ₀ - w₀.im * P.rate kb u) + w₀.im * P.rate kb u| := by
            rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
      have hθ₀Bound : |θ₀| ≤ (5 / 4 : ℝ) * (t₀ * P.rate kb u) := by
        calc
          |θ₀| ≤ |θ₀ - w₀.im * P.rate kb u| + |w₀.im * P.rate kb u| := htriangle0
          _ ≤ (1 / 4 : ℝ) * (t₀ * P.rate kb u) +
              (t₀ * P.rate kb u) := add_le_add hangle0Bound (by rw [hprod0Abs])
          _ = (5 / 4 : ℝ) * (t₀ * P.rate kb u) := by ring
      have hbound0 : |f t₀| < 3 * Real.pi / 2 := by
        have hθ₀ : f t₀ = θ₀ := rfl
        rw [hθ₀]
        linarith [hθ₀Bound, ht₀Rate, hgoodRate]
      refine ⟨t₀, hw₀, ?_⟩
      exact crossing_positive_cos_phase_bound (hcosRoom _ hw₀) hbound0
  obtain ⟨t₀, hroom₀, hphase₀⟩ := hanchor
  have hanchorBounds : (G.room sign j).start < u ∧
      (G.room sign j).lower u < t₀ ∧ t₀ < (G.room sign j).upper u := by
    have hb := hroom₀
    change (G.room sign j).start < (atHeight sign u t₀).re ∧
      (G.room sign j).lower (atHeight sign u t₀).re <
        signedHeight sign (atHeight sign u t₀) ∧
      signedHeight sign (atHeight sign u t₀) < (G.room sign j).upper (atHeight sign u t₀).re at hb
    rw [crossing_atHeight_re, crossing_signedHeight_atHeight] at hb
    exact hb
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := by
    dsimp [u, v]
    exact crossing_atHeight_signedHeight sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign j).domain := by
    rw [hzline]
    exact hz
  have hzBounds : (G.room sign j).start < u ∧
      (G.room sign j).lower u < v ∧ v < (G.room sign j).upper u :=
    (crossing_atHeight_mem_band (G.room sign j) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v),
      atHeight sign u s ∈ (G.room sign j).domain := by
    intro s hs
    apply (crossing_atHeight_mem_band (G.room sign j) u s).2
    exact ⟨hroomstart, (lt_min hanchorBounds.2.1 hzBounds.2.1).trans_le hs.1,
      hs.2.trans_lt (max_lt hanchorBounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign j).logarithm kb w).im)
      ((G.determination sign j).domain) := by
    have hlog : ContinuousOn ((G.determination sign j).logarithm kb)
        ((G.determination sign j).domain) :=
      ((G.determination sign j).logarithm_smooth kb).continuousOn
    exact Complex.continuous_im.continuousOn.comp hlog
      (by intro w hw; exact Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min t₀ v) (max t₀ v)) := by
    exact hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign j (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v), 0 < Real.cos (f s) := by
    intro s hs
    exact hcosRoom _ (hpoints s hs)
  have hphaseTarget := crossing_positive_cos_phase_propagates
    hphaseContinuous hcosSlice hphase₀
  have hthetaPrincipal : ((G.determination sign j).logarithm kb z).im ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    change ((G.determination sign j).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
    rw [hzline] at hphaseTarget
    exact hphaseTarget
  exact hthetaPrincipal

/-- A real function whose derivative lies in `[lo, hi]` on a closed interval changes between
the endpoints at a rate between `lo` and `hi`: the mean value bound. -/
private theorem crossing_cos_slope_bounds {f f' : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlo : ∀ x ∈ Set.Icc a b, lo ≤ f' x) (hhi : ∀ x ∈ Set.Icc a b, f' x ≤ hi) :
    lo * (b - a) ≤ f b - f a ∧ f b - f a ≤ hi * (b - a) := by
  have hh : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y => f y - (lo + hi) / 2 * y)
      (f' x - (lo + hi) / 2) (Set.Icc a b) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (lo + hi) / 2 * y) ((lo + hi) / 2) x := by
      simpa using (hasDerivAt_id x).const_mul ((lo + hi) / 2)
    exact ((hd x hx).sub h1).hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ico a b, ‖f' x - (lo + hi) / 2‖ ≤ (hi - lo) / 2 := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hlo x hx', hhi x hx']
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hh hbd b ⟨hab, le_refl b⟩
  rw [Real.norm_eq_abs, abs_le] at key
  constructor <;> linarith [key.1, key.2]

/-- The sine is at most twice its argument in absolute value. -/
private theorem crossing_cos_abs_sin_le (t : ℝ) : |Real.sin t| ≤ 2 * |t| := by
  rcases le_total |t| 1 with ht | ht
  · have hb := abs_le.mp (Real.sin_bound ht)
    have h0 : 0 ≤ |t| := abs_nonneg t
    have h3 : |t ^ 3| ≤ |t| := by
      rw [abs_pow]
      exact pow_le_of_le_one h0 ht (by norm_num)
    have h5 : |t| ^ 5 / 100 ≤ |t| / 100 := by
      have := pow_le_of_le_one h0 ht (by norm_num : (5 : ℕ) ≠ 0)
      linarith
    have h3' := abs_le.mp h3
    have ht1 := neg_abs_le t
    have ht2 := le_abs_self t
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · linarith [Real.abs_sin_le_one t, abs_nonneg t]

/- Proof sketch. Write `u := z.re`, `s := lateralSign sign` (`s * s = 1`), `Λ := P.rate j u` (`0 < Λ`:
`G.rates_positive`, start from `hz.1.1`), `φ w := ((G.determination sign j).logarithm j w).im` and
`h t := φ (atHeight sign u t)`.
1. `atHeight sign u (signedHeight sign z) = z` (`Complex.ext`, `s * s = 1`); for `lower u < t < upper u` the point
   `atHeight sign u t` lies in `(G.room sign j).domain` (its real part is `u`, its signed height `t`), hence in the open
   determination domain (`G.domain_inside`), where `φ` is `ContDiffOn ℝ ⊤` (`logarithm_smooth`, `Complex.imCLM`), so
   differentiable at that point; chain rule with `d/dt atHeight sign u t = I * s`:
   `HasDerivAt h (s * fderiv ℝ φ (atHeight sign u t) I) t` (linearity of the derivative in the direction).
   `G.angular_speed sign j j _ le_rfl` with `herr` gives `3 Λ / 4 ≤ s * h' t ≤ 5 Λ / 4`.
2. The good height `t_g := good u` and `t_z := signedHeight sign z` both lie in `(lower u, upper u)`
   (`hz.1.2`; `G.room … .ordered`, `collar_positive`, `side_positive`). Mean value theorem
   (`exists_hasDerivAt_eq_slope`) for `t ↦ s * h t` between `t_g` and `t_z` (when they differ).
3. `G.good_equation`: `cos (h t_g) = ε_j / Λ`; `G.good_phase`: `0 < s * h t_g < π / 2`.
   Case `t_g ≤ t_z`: `s * h t_g ≤ s * h t_z = s * φ z < π / 2` (`hprin`), and `cos` is antitone on `[0, π]`
   (`Real.cos_le_cos_of_nonneg_of_le_pi`), so `cos (φ z) = cos (s φ z) ≤ cos (s h t_g) = ε_j / Λ`.
   Case `t_z < t_g`: `t_g - t_z < collarWidth u` (`hz.2.1`) `≤ ε_j / (4 Λ²)` (`G.collar_width_quarter`), so
   `|s φ z - s h t_g| ≤ (5 Λ / 4) ε_j / (4 Λ²)`; `cos` is `1`-Lipschitz (`Real.abs_cos_sub_cos_le` or the mean value
   bound), so `cos (φ z) ≤ ε_j / Λ + 5 ε_j / (16 Λ) ≤ 2 ε_j / Λ` (`G.epsilon_positive`). `cos (s x) = cos x` for
   `s = ± 1` (`Real.cos_neg`). -/
/-- On the fringe of band `j` the cosine of the own phase is at most twice its value `ε_j / Λ_j` on the good contour:
the phase increases with the height at the speed `Λ_j (1 + O(error))`, below the good contour the fringe reaches only
the collar of width at most `ε_j / (4 Λ_j²)`, and above it the phase stays below `π / 2`. -/
private theorem crossing_fringe_cos_phase_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).fringe)
    (herr : G.error.value z.re ≤ 1 / 4)
    (hprin : ((G.determination sign j).logarithm j z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos ((G.determination sign j).logarithm j z).im ≤ 2 * G.epsilon j / P.rate j z.re := by
  have hs2 : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have hcos : ∀ x : ℝ, Real.cos (lateralSign sign * x) = Real.cos x := by
    intro x
    cases sign <;> simp [lateralSign]
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hsz_low : (G.room sign j).lower z.re < signedHeight sign z := hz.1.2.1
  have hsz_up : signedHeight sign z < (G.room sign j).upper z.re := hz.1.2.2
  have hsz_fr : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
      signedHeight sign z := hz.2.1
  have hord := (G.room sign j).ordered z.re hstart
  have hcol := (G.room sign j).collar_positive z.re hstart
  have hside := (G.room sign j).side_positive z.re hstart
  have hgood_low : (G.room sign j).lower z.re < (G.room sign j).good z.re := by
    linarith [hord.1]
  have hgood_up : (G.room sign j).good z.re < (G.room sign j).upper z.re := by
    linarith [hord.2.1, hord.2.2]
  have hΛ : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hΛne : P.rate j z.re ≠ 0 := ne_of_gt hΛ
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have hq : 0 < G.epsilon j / P.rate j z.re := div_pos hε hΛ
  have hgeq := G.good_equation sign j z.re hstart
  have hgph := G.good_phase sign j z.re hstart
  have hquarter := G.collar_width_quarter sign j z.re hstart
  -- the signed own phase `g σ` along the horizontal line through `z.re`, at signed height `σ`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ τ : ℝ,
      g τ = lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    ⟨fun τ => lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im,
      fun τ => rfl⟩
  have hgfun : g = fun τ : ℝ =>
      lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    funext hg
  have hre : ∀ τ : ℝ, (atHeight sign z.re τ).re = z.re := fun τ => by simp [atHeight]
  have him : ∀ τ : ℝ, (atHeight sign z.re τ).im = lateralSign sign * τ :=
    fun τ => by simp [atHeight]
  have hsig : ∀ τ : ℝ, signedHeight sign (atHeight sign z.re τ) = τ := by
    intro τ
    unfold signedHeight
    rw [him, ← mul_assoc, hs2, one_mul]
  have hatz : atHeight sign z.re (signedHeight sign z) = z := by
    apply Complex.ext
    · rw [hre]
    · rw [him]
      unfold signedHeight
      rw [← mul_assoc, hs2, one_mul]
  have hline : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      atHeight sign z.re τ ∈ (G.room sign j).domain := by
    intro τ hl1 hl2
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; exact hstart
    · rw [hre, hsig]; exact hl1
    · rw [hre, hsig]; exact hl2
  -- the angular speed of the own phase, in the signed height variable
  have hbd : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re ≤
        fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ∧
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ≤ 5 / 4 * P.rate j z.re := by
    intro τ hl1 hl2
    have h := G.angular_speed sign j j (atHeight sign z.re τ) (le_refl j) (hline τ hl1 hl2)
    rw [hre] at h
    have herr' : G.error.value z.re * P.rate j z.re ≤ 1 / 4 * P.rate j z.re :=
      mul_le_mul_of_nonneg_right herr hΛ.le
    have habs := abs_le.mp h
    constructor <;> linarith [habs.1, habs.2]
  -- `g` has that derivative
  have hderiv : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      HasDerivAt g (fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) Complex.I) τ := by
    intro τ hl1 hl2
    have hDmem : atHeight sign z.re τ ∈ (G.determination sign j).domain :=
      G.domain_inside sign j (hline τ hl1 hl2)
    have hdiffΦ : DifferentiableAt ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) := by
      have hL := ((G.determination sign j).logarithm_smooth j).contDiffAt
        ((G.determination sign j).domain_open.mem_nhds hDmem)
      have hLd := hL.differentiableAt (by simp)
      exact DifferentiableAt.comp (atHeight sign z.re τ) Complex.imCLM.differentiableAt hLd
    have hw : HasDerivAt (fun τ' : ℝ => atHeight sign z.re τ')
        (Complex.I * (lateralSign sign : ℂ)) τ := by
      have h0 : HasDerivAt (fun τ' : ℝ => lateralSign sign * τ') (lateralSign sign) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lateralSign sign)
      have h0c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h0
      have h1c := (h0c.const_mul Complex.I).const_add (z.re : ℂ)
      simpa [atHeight, Complex.ofRealCLM_apply] using h1c
    have hc1 := hdiffΦ.hasFDerivAt.comp_hasDerivAt τ hw
    have hc2 : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) (Complex.I * (lateralSign sign : ℂ)) =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I := by
      rw [show Complex.I * (lateralSign sign : ℂ) = lateralSign sign • Complex.I by
        rw [Complex.real_smul, mul_comm], map_smul, smul_eq_mul]
    have hc3 := hc1.const_mul (lateralSign sign)
    rw [hc2, ← mul_assoc, hs2, one_mul] at hc3
    rw [hgfun]
    exact hc3
  -- the slope bound between two heights of the room
  have hslope : ∀ a b : ℝ, (G.room sign j).lower z.re < a → a ≤ b →
      b < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re * (b - a) ≤ g b - g a ∧
        g b - g a ≤ 5 / 4 * P.rate j z.re * (b - a) := by
    intro a b ha hab hb
    have hin : ∀ x ∈ Set.Icc a b,
        (G.room sign j).lower z.re < x ∧ x < (G.room sign j).upper z.re :=
      fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    exact crossing_cos_slope_bounds (f := g)
      (f' := fun x => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re x) Complex.I)
      (lo := 3 / 4 * P.rate j z.re) (hi := 5 / 4 * P.rate j z.re) hab
      (fun x hx => hderiv x (hin x hx).1 (hin x hx).2)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).1)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).2)
  -- values at the good height and at the point itself
  have hcos_g : Real.cos (g ((G.room sign j).good z.re)) = G.epsilon j / P.rate j z.re := by
    rw [hg, hcos]
    exact hgeq
  have hg0 : 0 ≤ g ((G.room sign j).good z.re) := by
    rw [hg]
    exact hgph.1.le
  have hgz : g (signedHeight sign z) =
      lateralSign sign * ((G.determination sign j).logarithm j z).im := by
    rw [hg, hatz]
  have hcos_z : Real.cos ((G.determination sign j).logarithm j z).im =
      Real.cos (g (signedHeight sign z)) := by
    rw [hgz, hcos]
  have hgz_lt : g (signedHeight sign z) < Real.pi / 2 := by
    rw [hgz]
    obtain ⟨hp1, hp2⟩ := hprin
    cases sign <;> simp [lateralSign] <;> linarith
  have h2eq : 2 * G.epsilon j / P.rate j z.re = 2 * (G.epsilon j / P.rate j z.re) := by ring
  rw [hcos_z, h2eq]
  rcases le_total ((G.room sign j).good z.re) (signedHeight sign z) with hle | hle
  · -- the point lies on or above the good contour, where the phase is at least its good value
    have hsl := hslope _ _ hgood_low hle hsz_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hmono : g ((G.room sign j).good z.re) ≤ g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hg0 (by linarith [Real.pi_pos]) hmono
    linarith
  · -- the point lies in the collar below the good contour
    have hsl := hslope _ _ hsz_low hle hgood_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hd_le : (G.room sign j).good z.re - signedHeight sign z ≤
        G.epsilon j / (4 * P.rate j z.re ^ 2) := by
      linarith
    have h5 : 5 / 4 * P.rate j z.re * ((G.room sign j).good z.re - signedHeight sign z) ≤
        5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) :=
      mul_le_mul_of_nonneg_left hd_le (by linarith)
    have key : 5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) =
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      field_simp
      ring
    have hlow0 : 0 ≤ g ((G.room sign j).good z.re) - g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hup5 : g ((G.room sign j).good z.re) - g (signedHeight sign z) ≤
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      linarith [hsl.2]
    -- `cos` is 1-Lipschitz up to the factor 2 from `cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2)`
    have hcs := Real.cos_sub_cos (g ((G.room sign j).good z.re)) (g (signedHeight sign z))
    have hsA := Real.abs_sin_le_one ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2)
    have hsB := crossing_cos_abs_sin_le ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)
    have hdabs : |(g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2| =
        (g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2 :=
      abs_of_nonneg (by linarith)
    have hprod : |Real.sin ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2) *
        Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| ≤
        |Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hsA
    have hself := le_abs_self (Real.sin ((g ((G.room sign j).good z.re) +
        g (signedHeight sign z)) / 2) * Real.sin ((g ((G.room sign j).good z.re) -
        g (signedHeight sign z)) / 2))
    linarith

private theorem crossing_abs_arg_exp_le_abs_im (w : ℂ) : |Complex.arg (Complex.exp w)| ≤ |w.im| := by
  have h : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) *
      (Complex.cos (w.im : ℂ) + Complex.sin (w.im : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.ofReal_exp]
  rw [h, Complex.arg_real_mul _ (Real.exp_pos _)]
  by_cases hθ : w.im ∈ Set.Ioc (-Real.pi) Real.pi
  · exact le_of_eq (by rw [Complex.arg_cos_add_sin_mul_I hθ])
  · have hpi : Real.pi ≤ |w.im| := by
      by_cases hlo : -Real.pi < w.im
      · have hhi : Real.pi < w.im := by
          by_contra hc
          exact hθ ⟨hlo, not_lt.1 hc⟩
        exact hhi.le.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith [not_lt.1 hlo]))
    exact (Complex.abs_arg_le_pi _).trans hpi

private theorem crossing_arg_one_add {w : ℂ} (hw : ‖w‖ ≤ 1 / 400) :
    |Complex.arg (1 + w)| ≤ 1 / 100 := by
  have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hre_ge : 1 - ‖w‖ ≤ (1 + w).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_le_of_abs_le habs]
  have hre : 0 < (1 + w).re := by
    have hpos : 0 < 1 - ‖w‖ := by linarith [hw]
    linarith
  have hne : 1 + w ≠ 0 := by
    intro hzero
    have := congrArg Complex.re hzero
    rw [Complex.zero_re] at this
    linarith
  have harglt : |Complex.arg (1 + w)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hlow : -(Real.pi / 2) < Complex.arg (1 + w) := (abs_lt.mp harglt).1
  have hhigh : Complex.arg (1 + w) < Real.pi / 2 := (abs_lt.mp harglt).2
  have htan : Real.tan (Complex.arg (1 + w)) = (1 + w).im / (1 + w).re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hne]
    field_simp
  have hθ : Complex.arg (1 + w) = Real.arctan ((1 + w).im / (1 + w).re) := by
    rw [← Real.arctan_tan hlow hhigh, htan]
  have him : |(1 + w).im| ≤ ‖w‖ := by
    rw [Complex.add_im, Complex.one_im, zero_add]
    exact Complex.abs_im_le_norm w
  have hre399 : 399 / 400 ≤ (1 + w).re := by linarith [hw, hre_ge]
  have him400 : |(1 + w).im| ≤ 1 / 400 := by linarith [him, hw]
  have hdiv : |(1 + w).im / (1 + w).re| ≤ 1 / 399 := by
    rw [abs_div, abs_of_pos hre]
    have h1 : |(1 + w).im| / (1 + w).re ≤ (1 / 400) / (1 + w).re :=
      div_le_div_of_nonneg_right him400 hre.le
    have h2 : (1 / 400) / (1 + w).re ≤ (1 / 400) / (399 / 400) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hre399
    exact (h1.trans h2).trans (by norm_num)
  rw [hθ]
  exact Real.abs_arctan_le_abs.trans (hdiv.trans (by norm_num))

private theorem crossing_correction_le
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (E : FlagChartExtension D)
    (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hy : ∀ t, ‖y t‖ ≤ ρ) (w : ComplexSpace n) :
    ‖∑ t, (fastPoleRatio g E).numerator t w * y t‖ ≤ ρ / κ.slot * (1 / 8) ∧
      ‖∑ t, (fastPoleRatio g E).denominator t w * y t‖ ≤ ρ / κ.slot * (1 / 8) := by
  have hslot : κ.slot * (∑ s : FastSlotIndex g,
      (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8 := by
    calc
      κ.slot * (∑ s : FastSlotIndex g,
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤
          κ.slot * (1 + ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) := by
        apply mul_le_mul_of_nonneg_left _ κ.slot_pos.le
        exact le_add_of_nonneg_left (by norm_num)
      _ ≤ 1 / 8 := κ.slot_small
  have hbound (c : Fin 2) :
      ‖∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y t‖ ≤ ρ / κ.slot * (1 / 8) := by
    let e := fastSlotEquiv g
    have hreindex :
        (∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c (e.symm t).1 * y t) =
        ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s) := by
      simpa [e] using (e.symm.sum_comp fun s : FastSlotIndex g =>
        fastThetaCoeff g c s.1 * y (e s))
    have hterm (s : FastSlotIndex g) :
        ‖fastThetaCoeff g c s.1 * y (e s)‖ ≤
          (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) * ρ := by
      have hcoeff : ‖fastThetaCoeff g c s.1‖ ≤
          ‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _)
      rw [norm_mul]
      exact mul_le_mul hcoeff (hy (e s)) (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hreindex]
    have hsum : κ.slot * ∑ s : FastSlotIndex g,
        (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) ≤ 1 / 8 := hslot
    calc
      ‖∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y (e s)‖ ≤
          ∑ s : FastSlotIndex g, ‖fastThetaCoeff g c s.1 * y (e s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : FastSlotIndex g,
            ((‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) * ρ) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = ρ * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖) := by
          rw [← Finset.sum_mul]
          ring
      _ = (ρ / κ.slot) * (κ.slot * ∑ s : FastSlotIndex g,
            (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) := by
          field_simp [κ.slot_pos.ne']
      _ ≤ (ρ / κ.slot) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hρ κ.slot_pos.le)
  constructor
  · simpa [fastPoleRatio] using hbound 1
  · simpa [fastPoleRatio, otherMixedClock] using hbound 0

private theorem crossing_unit_arg
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
        ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign g.ratioNode).domain →
          H.Ready T.path z.re →
          |Complex.arg (g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)))| ≤
            ε * |z.im| * T.path.rate g.ratioNode z.re := by
  have hother : otherMixedClock (1 : Fin 2) = 0 := by simp [otherMixedClock]
  have hp0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hp1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = g.leadingCoeff 1 / g.leadingCoeff 0 := ⟨_, rfl⟩
  have hpq : 0 < p := by rw [hp]; exact div_pos hp1 hp0
  set R : ℝ := max (3 * M / ε) (Real.pi / ε) with hRdef
  refine ⟨⟨[(RateExpression.logarithm g.ratioNode, max 1 (M * R))]⟩, ?_, ?_⟩
  · intro e he
    simp at he
    subst he
    exact Or.inl ⟨g.ratioNode, rfl⟩
  · intro W T hT sign z hz hready
    obtain ⟨h1, -, -, -, -, h6, -, h8, -, -, -, -, -⟩ := hT
    have hstart : (T.geometry.room sign g.ratioNode).start < z.re := hz.1
    have hR0 : 0 ≤ R := le_trans (div_nonneg (by linarith [Real.pi_pos]) hε.le) (le_max_right _ _)
    have hR1 : 3 * M ≤ R * ε := (div_le_iff₀ hε).1 (le_max_left _ _)
    have hR2 : Real.pi ≤ R * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    have hlog : M * R ≤ T.path.referenceLog g.ratioNode z.re :=
      le_trans (le_max_right _ _) (hready (RateExpression.logarithm g.ratioNode, max 1 (M * R)) (by simp))
    have hrate : R ≤ T.path.rate g.ratioNode z.re := by
      refine le_trans ?_ (T.geometry.real_rate_bounds sign g.ratioNode g.ratioNode z.re hstart).1
      rw [le_div_iff₀ T.geometry.constant_positive]
      nlinarith [mul_le_mul_of_nonneg_left h8 hR0]
    have hx : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext i
      simp [complexOrdinaryPart, PacketTest.input]
    have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) =
        (p : ℂ) * Complex.exp ((fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
          (fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
          (fastExtension D).background (T.ordinary.value z) g.ratioNode) := by
      rw [hx, hp]
      simp only [MixedUnbalancedGeometry.ratioUnit, hother]
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (fastExtension D).background (T.ordinary.value z) (g.leadingNode 1) -
        (fastExtension D).background (T.ordinary.value z) (g.leadingNode 0) -
        (fastExtension D).background (T.ordinary.value z) g.ratioNode := ⟨_, rfl⟩
    rw [hunit, ← hw, Complex.arg_real_mul _ hpq]
    by_cases hzim : |z.im| ≤ 1
    · have hdr : ∀ l, ‖(fastExtension D).background (T.ordinary.value z) l -
          (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im| :=
        fun l => h6 sign g.ratioNode z hz hzim l
      have hImB : ∀ l, |((fastExtension D).background (T.ordinary.value z) l).im| ≤ M * |z.im| := by
        intro l
        have h := (Complex.abs_im_le_norm _).trans (hdr l)
        simpa using h
      have hwim : |w.im| ≤ 3 * M * |z.im| := by
        have a1 := abs_le.1 (hImB (g.leadingNode 1))
        have a0 := abs_le.1 (hImB (g.leadingNode 0))
        have ar := abs_le.1 (hImB g.ratioNode)
        rw [hw, Complex.sub_im, Complex.sub_im, abs_le]
        constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, ar.1, ar.2]
      calc |Complex.arg (Complex.exp w)| ≤ |w.im| := crossing_abs_arg_exp_le_abs_im w
        _ ≤ 3 * M * |z.im| := hwim
        _ ≤ R * ε * |z.im| := mul_le_mul_of_nonneg_right hR1 (abs_nonneg _)
        _ = ε * |z.im| * R := by ring
        _ ≤ ε * |z.im| * T.path.rate g.ratioNode z.re :=
            mul_le_mul_of_nonneg_left hrate (mul_nonneg hε.le (abs_nonneg _))
    · have h1z : 1 ≤ |z.im| := le_of_lt (not_le.1 hzim)
      have hεr : 0 ≤ ε * T.path.rate g.ratioNode z.re := mul_nonneg hε.le (hR0.trans hrate)
      calc |Complex.arg (Complex.exp w)| ≤ Real.pi := Complex.abs_arg_le_pi _
        _ ≤ R * ε := hR2
        _ = ε * R := mul_comm _ _
        _ ≤ ε * T.path.rate g.ratioNode z.re := mul_le_mul_of_nonneg_left hrate hε.le
        _ ≤ ε * T.path.rate g.ratioNode z.re * |z.im| := le_mul_of_one_le_right hεr h1z
        _ = ε * |z.im| * T.path.rate g.ratioNode z.re := by ring

private theorem crossing_fringe_threshold (j : Fin m) (W : PacketRequest m n k b) (M : ℝ)
    (pw : ℕ) (εm : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
        ∀ sign z, z ∈ (T.geometry.room sign j).fringe → H.Ready T.path z.re →
          T.geometry.error.value z.re ≤ 1 / 4 ∧
            16 * T.geometry.epsilon j ≤ T.path.rate j z.re := by
  have hm : 0 < m := j.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, εm.value u ≤ (1 / 4 : ℝ) :=
    Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds (by norm_num)))
  let thresholdLog : ℝ := max 1 (16 * M * W.maximumJoinEpsilon j)
  let H : RateThreshold m := ⟨[
    (RateExpression.logarithm j, thresholdLog),
    (RateExpression.logarithm last, Real.exp U)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp [H] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  intro T hT sign z hz hready
  let G := T.geometry
  let u := z.re
  have hroomStart : (G.room sign j).start < u := hz.1.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomStart
  have hpathStart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hreadyJ : thresholdLog ≤ T.path.referenceLog j u := by
    have h := hready (RateExpression.logarithm j, thresholdLog) (by simp [H])
    simpa [RateExpression.eval] using h
  have hreadyLast : Real.exp U ≤ T.path.referenceLog last u := by
    have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [H])
    simpa [RateExpression.eval] using h
  have hsmallest : T.path.smallestNode = last := by
    apply Fin.ext
    dsimp [last]
    have h := T.path.smallest_last
    omega
  have hUu : U ≤ u := by
    rw [← hsmallest, T.path.smallest_log u hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : G.error.value u ≤ (1 / 4 : ℝ) := (hT.2.2.2 u hcommon.le).trans (hU u hUu)
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hT.1
  have hepsBound : G.epsilon j ≤ W.maximumJoinEpsilon j := T.join_epsilon_guard j
  have hlogNonneg : 0 ≤ T.path.referenceLog j u := by
    exact le_trans (by linarith [le_max_left 1 (16 * M * W.maximumJoinEpsilon j)]) hreadyJ
  have hdiv : T.path.referenceLog j u / M ≤ T.path.referenceLog j u / G.constant :=
    div_le_div_of_nonneg_left hlogNonneg G.constant_positive hT.1
  have hlarge : 16 * M * W.maximumJoinEpsilon j ≤ T.path.referenceLog j u := by
    exact (le_max_right _ _).trans hreadyJ
  have hrateLower : 16 * W.maximumJoinEpsilon j ≤ T.path.rate j u := by
    have hratio : 16 * W.maximumJoinEpsilon j ≤ T.path.referenceLog j u / M := by
      rw [le_div_iff₀ hMpos]
      nlinarith [hlarge]
    exact hratio.trans (hdiv.trans (G.real_rate_bounds sign j j u hroomStart).1)
  refine ⟨by simpa [u] using herr, ?_⟩
  exact hrateLower.trans' (mul_le_mul_of_nonneg_left hepsBound (by norm_num))

set_option maxHeartbeats 2000000 in
/-- The crossing of the bin node (field `pole_crossing`): on the fringe of band `g.ratioNode` the test input lies in the
stage-false extraction domain at `g.ratioNode + 1`, and the retained ratio at `pointAt (g.ratioNode + 1)` is regular, in the
sector, transverse (`poleRatioTransverse`) and separated from the pole lattices with the fringe loss. Source: `08-mixed.tex:129–140,611–613,1057–1061,1144–1183`. -/
theorem fastPreChart_pole_crossing (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
      ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus), ∃ Ka e₀ : ℝ, 0 ≤ Ka ∧ 0 < e₀ ∧ ∀ eps : ℝ, 0 < eps →
        ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ T : PacketTest F n b W,
            ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign g.ratioNode).fringe → H.Ready T.path z.re →
            (ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T ∨ ∃ p : ℤ, T.input z ∈
              (((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).restrictBall κ.radius κ.radius_pos).extractDomain g.ratioNode.val) →
          ∀ p : ℤ, binModulus (fastExtension D) g.ratioNode (T.input z) ∈ binRange p →
            (∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early (g.ratioNode.val + 1) t →
              ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t (T.input z)‖ ≤ e₀) →
            T.input z ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
              (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
              (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extractDomain (g.ratioNode.val + 1) ∧
            (fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) (T.input z)) ∧
            poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) ∧
            poleRatioTransverse ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) ∧
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) (T.input z))) delta ∧
              Real.log delta⁻¹ ≤ Ka + eps * ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re := by
  classical
  intro ν hν W _hW M pw εm
  let Mf : ℝ := (fastFiberOrder ν : ℝ)
  have hMf1 : (1 : ℝ) ≤ Mf := by
    unfold Mf
    have hnat : (1 : ℕ) ≤ fastFiberOrder ν := le_max_right _ _
    exact_mod_cast hnat
  have hMfpos : 0 < Mf := lt_of_lt_of_le zero_lt_one hMf1
  let e₀ : ℝ := min (κ.slot / 50) (1 / (4 * Mf))
  have he₀pos : 0 < e₀ := by
    refine lt_min ?_ ?_
    · exact div_pos κ.slot_pos (by norm_num)
    · exact div_pos one_pos (by positivity)
  refine ⟨0, e₀, le_rfl, he₀pos, ?_⟩
  intro eps heps
  set u0 : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * κ.backgroundBound) with hu0def
  have hu0pos : 0 < u0 := by
    have h1 : 0 < g.leadingCoeff 1 := by
      simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 1
    have h0 : 0 < g.leadingCoeff 0 := by
      simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 0
    exact mul_pos (div_pos h1 h0) (Real.exp_pos _)
  set R₀ : ℝ := max 1 (256 * 401 / (399 * u0)) with hR₀def
  have hR₀1 : (1 : ℝ) ≤ R₀ := le_max_left _ _
  set εu : ℝ := (1 / 10) / max M 1 with hεudef
  have hεu : 0 < εu := by
    refine div_pos (by norm_num) ?_
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Hscale, hHscale, hscale⟩ :=
    bandScale_phase g.ratioNode g.ratioNode le_rfl W M pw εm R₀
  obtain ⟨Hunit, hHunit, hunit⟩ := crossing_unit_arg g Φ κ M pw εm εu hεu
  obtain ⟨Hfr, hHfr, hfr⟩ := crossing_fringe_threshold g.ratioNode W M pw εm
  refine ⟨thresholdJoin Hscale (thresholdJoin Hunit Hfr), ?_, ?_⟩
  · exact thresholdJoin_comparisons hHscale (thresholdJoin_comparisons hHunit hHfr)
  intro T hT sign z hz hready _hor p hbin harg
  have hTfull := hT
  have hctrl := ChartControlledTest.testControls hT
  obtain ⟨hbox, hbg, -, -, -, -, -, -, -, -, -, -, -⟩ := hT
  obtain ⟨hreadyS, hreadyUF⟩ := (ready_thresholdJoin).1 hready
  obtain ⟨hreadyU, hreadyF⟩ := (ready_thresholdJoin).1 hreadyUF
  have hzdom : z ∈ (T.geometry.room sign g.ratioNode).domain := hz.1
  obtain ⟨hReScale, hrateGe, -⟩ := hscale T hctrl sign z hzdom hreadyS
  obtain ⟨herr, h16⟩ := hfr T hctrl sign z hz hreadyF
  have hratePos : 0 < T.path.rate g.ratioNode z.re := lt_of_lt_of_le one_pos hrateGe
  have hprin :=
    crossing_phase_principal T.geometry (le_rfl : g.ratioNode ≤ g.ratioNode) hzdom herr hratePos
  have hcosRate : 2 * T.geometry.epsilon g.ratioNode / T.path.rate g.ratioNode z.re ≤ 1 / 8 := by
    rw [div_le_iff₀ hratePos]
    linarith [h16]
  let x : ComplexSpace (n + k) := T.input z
  let Y := fastChartData A
  let B := fastBasePres g Y (fastOmega_pos S) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let y := B.pointAt (g.ratioNode.val + 1) x
  have hy2 : y.2 = complexOrdinaryPart x := rfl
  have hxord : complexOrdinaryPart x = T.ordinary.value z := by
    funext i
    simp [x, complexOrdinaryPart, PacketTest.input]
  have hx : complexOrdinaryPart x ∈ κ.box := by
    rw [hxord]
    exact hbox sign g.ratioNode z hzdom
  obtain ⟨hxr, -⟩ := κ.box_sub hx
  have hxo : complexOrdinaryPart x ∈ Y.ordinaryDomain :=
    ((Y.mem_restrict_ordinaryDomain _ _).1 hxr).1
  have hZscale : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x g.ratioNode =
      (T.geometry.determination sign g.ratioNode).scale g.ratioNode z :=
    flagScales_input_eq_scale _ T hzdom (hbg sign g.ratioNode z hzdom) g.ratioNode
  let Z : ℂ := flagScales (fastExtension D) x g.ratioNode
  have hZeq : Z = (T.geometry.determination sign g.ratioNode).scale g.ratioNode z := by
    have hbgEq : ((fastExtension D).restrict κ.radius κ.radius_pos).background =
        (fastExtension D).background := rfl
    have hsame : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x g.ratioNode =
        flagScales (fastExtension D) x g.ratioNode := by
      unfold flagScales
      rw [hbgEq]
    unfold Z
    rw [← hsame]
    exact hZscale
  have hReZ : R₀ ≤ Z.re := by
    rw [hZeq]
    exact hReScale
  have hZnorm : R₀ ≤ ‖Z‖ := hReZ.trans ((le_abs_self _).trans (Complex.abs_re_le_norm Z))
  have hargZ : Complex.arg Z =
      ((T.geometry.determination sign g.ratioNode).logarithm g.ratioNode z).im := by
    rw [hZeq, BandDetermination.scale, Complex.arg_exp]
    refine (toIocMod_eq_self Real.two_pi_pos).mpr ?_
    obtain ⟨hlo, hhi⟩ := hprin
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosle : Real.cos (Complex.arg Z) ≤ 1 / 8 := by
    rw [hargZ]
    exact (crossing_fringe_cos_phase_le T.geometry hz herr hprin).trans hcosRate
  have hslot : ∀ t, ‖y.1 t‖ ≤ e₀ := by
    intro t
    by_cases he : B.Early (g.ratioNode.val + 1) t
    · have h0 : y.1 t = 0 := by
        unfold y FlagPresentation.pointAt
        simp [he]
      rw [h0, norm_zero]
      exact he₀pos.le
    · have h1 : y.1 t = B.argument t x := by
        unfold y FlagPresentation.pointAt
        simp [he]
      rw [h1]
      exact harg t he
  have he₀slot : e₀ ≤ κ.slot / 50 := min_le_left _ _
  have he₀lt : e₀ < κ.slot := by
    have hlt : κ.slot / 50 < κ.slot := by
      rw [div_lt_iff₀ (by norm_num)]
      nlinarith [κ.slot_pos]
    exact lt_of_le_of_lt he₀slot hlt
  have he₀disk : e₀ ≤ 1 / (4 * Mf) := min_le_right _ _
  obtain ⟨hNsum, hDsum⟩ :=
    crossing_correction_le g Φ κ (fastExtension D) y.1 e₀ he₀pos.le hslot y.2
  let nθ : ℂ := ∑ t, Q.numerator t y.2 * y.1 t
  let dθ : ℂ := ∑ t, Q.denominator t y.2 * y.1 t
  have hN400 : ‖nθ‖ ≤ 1 / 400 := by
    have hfrac : e₀ / κ.slot ≤ 1 / 50 := by
      rw [div_le_div_iff₀ κ.slot_pos (by norm_num)]
      nlinarith [he₀slot, κ.slot_pos]
    calc ‖nθ‖ ≤ e₀ / κ.slot * (1 / 8) := by simpa [nθ, Q] using hNsum
      _ ≤ (1 / 50) * (1 / 8) := by
          gcongr
      _ = 1 / 400 := by norm_num
  have hD400 : ‖dθ‖ ≤ 1 / 400 := by
    have hfrac : e₀ / κ.slot ≤ 1 / 50 := by
      rw [div_le_div_iff₀ κ.slot_pos (by norm_num)]
      nlinarith [he₀slot, κ.slot_pos]
    calc ‖dθ‖ ≤ e₀ / κ.slot * (1 / 8) := by simpa [dθ, Q] using hDsum
      _ ≤ (1 / 50) * (1 / 8) := by
          gcongr
      _ = 1 / 400 := by norm_num
  have h1n0 : 1 + nθ ≠ 0 := by
    intro h0
    have hn : nθ = -1 := by linear_combination h0
    rw [hn, norm_neg, norm_one] at hN400
    norm_num at hN400
  have h1d0 : 1 + dθ ≠ 0 := by
    intro h0
    have hd : dθ = -1 := by linear_combination h0
    rw [hd, norm_neg, norm_one] at hD400
    norm_num at hD400
  have hNge : 399 / 400 ≤ ‖1 + nθ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-nθ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith [hN400]
  have hDge : 399 / 400 ≤ ‖1 + dθ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-dθ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith [hD400]
  have hDle : ‖1 + dθ‖ ≤ 401 / 400 := by
    have h := norm_add_le (1 : ℂ) dθ
    rw [norm_one] at h
    linarith [hD400]
  let un : ℂ := Q.unit y.2
  have hu0norm : u0 ≤ ‖un‖ := by
    have hlow := fastRatioUnit_lower g Φ κ (complexOrdinaryPart x) hx
    have hunit : un = g.ratioUnit (fastExtension D) (complexOrdinaryPart x) := by
      unfold un Q fastPoleRatio
      rw [hy2]
    rw [hunit, hu0def]
    exact hlow
  have hun0 : un ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hu0pos hu0norm)
  have hlate : ¬ B.Early (g.ratioNode.val + 1) Q.inverseSlot := by
    have hfi : g.ratioNode.val < flagFirstIndex (B.exponent Q.inverseSlot) :=
      fastPreChart_pole_inverse_late g ν hν
    unfold FlagPresentation.Early
    omega
  have hZmul := fastPoleInverse_mul_scale g ν hν x
  have hyarg : y.1 Q.inverseSlot = B.argument Q.inverseSlot x := by
    unfold y FlagPresentation.pointAt
    simp [hlate]
  have hyZ : y.1 Q.inverseSlot * Z = 1 := by
    rw [hyarg]
    exact hZmul
  have hyinv0 : y.1 Q.inverseSlot ≠ 0 := left_ne_zero_of_mul_eq_one hyZ
  have hZ0 : Z ≠ 0 := right_ne_zero_of_mul_eq_one hyZ
  have hyinv : y.1 Q.inverseSlot = Z⁻¹ := eq_inv_of_mul_eq_one_left hyZ
  let U : ℂ := un * (1 + nθ) * (1 + dθ)⁻¹
  let c : ℂ := Q.value y
  have hcZ : c = Z * U := by
    have hn : (∑ t, Q.numerator t y.2 * y.1 t) = nθ := rfl
    have hd : (∑ t, Q.denominator t y.2 * y.1 t) = dθ := rfl
    unfold c RationalPoleRatio.value U
    rw [hn, hd, hyinv]
    calc
      un * (1 + nθ) / (Z⁻¹ * (1 + dθ))
          = un * (1 + nθ) * (Z⁻¹ * (1 + dθ))⁻¹ := by rw [div_eq_mul_inv]
      _ = un * (1 + nθ) * ((1 + dθ)⁻¹ * Z) := by rw [mul_inv_rev, inv_inv]
      _ = un * (1 + nθ) * (1 + dθ)⁻¹ * Z := by rw [← mul_assoc]
      _ = Z * (un * (1 + nθ) * (1 + dθ)⁻¹) := by rw [mul_comm]
  have hU0 : U ≠ 0 := by
    unfold U
    exact mul_ne_zero (mul_ne_zero hun0 h1n0) (inv_ne_zero h1d0)
  have hinvge : 400 / 401 ≤ ‖(1 + dθ)⁻¹‖ := by
    rw [norm_inv]
    have hDpos : 0 < ‖1 + dθ‖ := by linarith [hDge]
    have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 401 / 400) hDpos).mpr hDle
    have hnum : (401 / 400 : ℝ)⁻¹ = 400 / 401 := by norm_num
    linarith
  have hUge : u0 * (399 / 401) ≤ ‖U‖ := by
    have hnorm : ‖U‖ = ‖un‖ * ‖1 + nθ‖ * ‖(1 + dθ)⁻¹‖ := by
      simp only [U, norm_mul]
    have h1 : u0 * (399 / 400) ≤ ‖un‖ * ‖1 + nθ‖ :=
      mul_le_mul hu0norm hNge (by positivity) (norm_nonneg _)
    have h2 : (u0 * (399 / 400)) * (400 / 401) ≤
        (‖un‖ * ‖1 + nθ‖) * ‖(1 + dθ)⁻¹‖ :=
      mul_le_mul h1 hinvge (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h3 : u0 * (399 / 401) = (u0 * (399 / 400)) * (400 / 401) := by ring
    rw [hnorm, h3]
    exact h2
  have hnormC : ‖c‖ = ‖Z‖ * ‖U‖ := by
    rw [hcZ, norm_mul]
  have hc256 : 256 ≤ ‖c‖ := by
    have hZge : 256 * 401 / (399 * u0) ≤ ‖Z‖ := (le_max_right _ _).trans hZnorm
    have hUge' : u0 * 399 / 401 ≤ ‖U‖ := by
      have hform : u0 * (399 / 401) = u0 * 399 / 401 := by ring
      rwa [← hform]
    have hprod : (256 * 401 / (399 * u0)) * (u0 * 399 / 401) ≤ ‖Z‖ * ‖U‖ :=
      mul_le_mul hZge hUge' (by positivity) (norm_nonneg _)
    have hnum : (256 * 401 / (399 * u0)) * (u0 * 399 / 401) = 256 := by
      field_simp [hu0pos.ne']
    linarith
  have hclow : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hbin1 : (2 : ℝ) ^ (p - 2) ≤ ‖Z‖ := by
      simpa [binModulus, Z, x] using hbin.1
    have hcu : 4096 * κ.cutoff ≤ u0 := by
      simpa [u0, hu0def] using κ.cutoff_small
    have hfrac : (3 : ℝ) / 5 ≤ 399 / 401 := by norm_num
    have hstep : 3 / 5 * (4096 * κ.cutoff) ≤ u0 * (399 / 401) := by
      have hcut0 : 0 ≤ 4096 * κ.cutoff := mul_nonneg (by norm_num) κ.cutoff_pos.le
      calc 3 / 5 * (4096 * κ.cutoff) ≤ (399 / 401) * (4096 * κ.cutoff) :=
            mul_le_mul_of_nonneg_right hfrac hcut0
        _ ≤ (399 / 401) * u0 := mul_le_mul_of_nonneg_left hcu (by positivity)
        _ = u0 * (399 / 401) := by ring
    have hpow : 0 ≤ (2 : ℝ) ^ (p - 2) := le_of_lt (zpow_pos (by norm_num) _)
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤
          (u0 * (399 / 401)) * (2 : ℝ) ^ (p - 2) := by
          gcongr
      _ ≤ (u0 * (399 / 401)) * ‖Z‖ := by
          gcongr
      _ ≤ ‖U‖ * ‖Z‖ := mul_le_mul_of_nonneg_right hUge (norm_nonneg _)
      _ = ‖c‖ := by rw [mul_comm, hnormC]
  have hargN : |Complex.arg (1 + nθ)| ≤ 1 / 100 := crossing_arg_one_add hN400
  have hargD : |Complex.arg (1 + dθ)| ≤ 1 / 100 := crossing_arg_one_add hD400
  have hargDinv : Complex.arg (1 + dθ)⁻¹ = -Complex.arg (1 + dθ) := by
    rw [Complex.arg_inv]
    have hne : Complex.arg (1 + dθ) ≠ Real.pi := by
      intro h
      have hle : |Complex.arg (1 + dθ)| ≤ 1 / 100 := hargD
      rw [h, abs_of_pos Real.pi_pos] at hle
      nlinarith [Real.two_le_pi]
    simp [hne]
  have hargDabs : |Complex.arg (1 + dθ)⁻¹| ≤ 1 / 100 := by
    rw [hargDinv, abs_neg]
    exact hargD
  have hMpos : 0 < M := lt_of_lt_of_le T.geometry.constant_positive hctrl.1
  have hargUn : |Complex.arg un| ≤ 1 / 10 := by
    have hraw := hunit T hTfull sign z hzdom hreadyU
    have hwidth := T.geometry.angular_width sign g.ratioNode z hzdom
    have him : |z.im| * T.path.rate g.ratioNode z.re ≤ T.geometry.constant :=
      (le_div_iff₀ hratePos).mp hwidth
    have hconst : T.geometry.constant ≤ M := hctrl.1
    have hraw' : |Complex.arg un| ≤ εu * |z.im| * T.path.rate g.ratioNode z.re := by
      have hxarg : complexOrdinaryPart x = complexOrdinaryPart (T.input z) := by simp [x]
      unfold un Q fastPoleRatio
      rw [hy2, hxarg]
      exact hraw
    have hstep : εu * |z.im| * T.path.rate g.ratioNode z.re ≤ εu * M := by
      calc εu * |z.im| * T.path.rate g.ratioNode z.re =
            εu * (|z.im| * T.path.rate g.ratioNode z.re) := by ring
        _ ≤ εu * T.geometry.constant :=
            mul_le_mul_of_nonneg_left him hεu.le
        _ ≤ εu * M := mul_le_mul_of_nonneg_left hconst hεu.le
    have hlast : εu * M ≤ 1 / 10 := by
      have hmaxpos : 0 < max M (1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      calc εu * M = M / (10 * max M 1) := by
            simp only [hεudef, εu]
            field_simp
        _ ≤ max M 1 / (10 * max M 1) := by
            gcongr
            exact le_max_left _ _
        _ = 1 / 10 := by field_simp
    exact hraw'.trans (hstep.trans hlast)
  have hABIoc : Complex.arg un + Complex.arg (1 + nθ) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor
    · have h1 := (abs_le.mp hargUn).1
      have h2 := (abs_le.mp hargN).1
      nlinarith [Real.two_le_pi]
    · have h1 := (abs_le.mp hargUn).2
      have h2 := (abs_le.mp hargN).2
      nlinarith [Real.two_le_pi]
  have hABarg : Complex.arg (un * (1 + nθ)) = Complex.arg un + Complex.arg (1 + nθ) :=
    Complex.arg_mul hun0 h1n0 hABIoc
  have hUIoc : Complex.arg (un * (1 + nθ)) + Complex.arg (1 + dθ)⁻¹ ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [hABarg]
    constructor
    · have h1 := (abs_le.mp hargUn).1
      have h2 := (abs_le.mp hargN).1
      have h3 := (abs_le.mp hargDabs).1
      nlinarith [Real.two_le_pi]
    · have h1 := (abs_le.mp hargUn).2
      have h2 := (abs_le.mp hargN).2
      have h3 := (abs_le.mp hargDabs).2
      nlinarith [Real.two_le_pi]
  have hUarg : Complex.arg U =
      Complex.arg un + Complex.arg (1 + nθ) + Complex.arg (1 + dθ)⁻¹ := by
    have hmul : Complex.arg ((un * (1 + nθ)) * (1 + dθ)⁻¹) =
        Complex.arg (un * (1 + nθ)) + Complex.arg (1 + dθ)⁻¹ :=
      Complex.arg_mul (mul_ne_zero hun0 h1n0) (inv_ne_zero h1d0) hUIoc
    simpa [U, hABarg, add_assoc] using hmul
  have hargUabs : |Complex.arg U| ≤ 3 / 25 := by
    rw [hUarg]
    calc |Complex.arg un + Complex.arg (1 + nθ) + Complex.arg (1 + dθ)⁻¹| ≤
          |Complex.arg un + Complex.arg (1 + nθ)| + |Complex.arg (1 + dθ)⁻¹| := abs_add_le _ _
      _ ≤ |Complex.arg un| + |Complex.arg (1 + nθ)| + |Complex.arg (1 + dθ)⁻¹| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ 1 / 10 + 1 / 100 + 1 / 100 := by linarith [hargUn, hargN, hargDabs]
      _ = 3 / 25 := by norm_num
  have hsinGt : 3 / 4 < |Real.sin (Complex.arg Z + Complex.arg U)| := by
    set α := Complex.arg Z
    set θ := Complex.arg U
    have hαmem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [α, hargZ] using hprin
    have hθabs : |θ| ≤ 3 / 25 := by simpa [θ] using hargUabs
    have hcosαle : Real.cos α ≤ 1 / 8 := by simpa [α] using hcosle
    have hcosαpos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hαmem
    have hsinα : Real.sqrt (63 / 64) ≤ |Real.sin α| := by
      have habs : |Real.cos α| ≤ 1 / 8 := by
        rw [abs_of_pos hcosαpos]
        exact hcosαle
      have hsq : Real.cos α ^ 2 ≤ (1 / 8) ^ 2 :=
        (sq_le_sq).mpr <| by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          exact habs
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      have hsin2 : 63 / 64 ≤ Real.sin α ^ 2 := by nlinarith [hsq]
      have hsqrt := Real.sqrt_le_sqrt hsin2
      rwa [Real.sqrt_sq_eq_abs] at hsqrt
    have hsqrtgt : 87 / 100 < Real.sqrt (63 / 64) := by
      have hsq : (87 / 100 : ℝ) ^ 2 < 63 / 64 := by norm_num
      have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87 / 100)] at hlt
    have hdrop : |Real.sin α| - |θ| ≤ |Real.sin (α + θ)| := by
      have hlip : |Real.sin (α + θ) - Real.sin α| ≤ |θ| := by
        simpa [add_sub_cancel_left] using Real.abs_sin_sub_sin_le (α + θ) α
      have habs := abs_sub_abs_le_abs_sub (Real.sin α) (Real.sin (α + θ))
      have hcomm : |Real.sin α - Real.sin (α + θ)| = |Real.sin (α + θ) - Real.sin α| :=
        abs_sub_comm _ _
      rw [hcomm] at habs
      linarith
    have hlow : Real.sqrt (63 / 64) - 3 / 25 ≤ |Real.sin (α + θ)| := by
      linarith [hdrop, hsinα, hθabs]
    have hnum : (3 / 4 : ℝ) = 87 / 100 - 3 / 25 := by norm_num
    linarith
  have hcosSum : -(3 / 25) ≤ Real.cos (Complex.arg Z + Complex.arg U) := by
    set α := Complex.arg Z
    set θ := Complex.arg U
    have hαmem : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [α, hargZ] using hprin
    have hθabs : |θ| ≤ 3 / 25 := by simpa [θ] using hargUabs
    have hcosα : 0 ≤ Real.cos α := le_of_lt (Real.cos_pos_of_mem_Ioo hαmem)
    have hθpi : |θ| < Real.pi / 2 := by
      have : (3 / 25 : ℝ) < Real.pi / 2 := by nlinarith [Real.two_le_pi]
      linarith
    have hcosθ : 0 ≤ Real.cos θ :=
      le_of_lt (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθpi))
    have hsinθ : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    have hprod : Real.sin α * Real.sin θ ≤ |θ| := by
      calc Real.sin α * Real.sin θ ≤ |Real.sin α * Real.sin θ| := le_abs_self _
        _ = |Real.sin α| * |Real.sin θ| := abs_mul _ _
        _ ≤ 1 * |Real.sin θ| := by
            gcongr
            exact Real.abs_sin_le_one α
        _ ≤ |θ| := by simpa using hsinθ
    have hnn : 0 ≤ Real.cos α * Real.cos θ := mul_nonneg hcosα hcosθ
    have hge : -|θ| ≤ Real.cos (α + θ) := by
      rw [Real.cos_add]
      linarith
    have hneg : -(3 / 25) ≤ -|θ| := by linarith
    exact hneg.trans hge
  have hcpos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) hc256
  have himAbs : |c.im| = ‖c‖ * |Real.sin (Complex.arg Z + Complex.arg U)| := by
    have hmul := im_mul_eq_norm_mul_sin Z U
    have him : c.im = ‖Z‖ * ‖U‖ * Real.sin (Complex.arg Z + Complex.arg U) := by
      simpa [hcZ] using hmul
    rw [him, hnormC, abs_mul]
    have hzu : 0 < ‖Z‖ * ‖U‖ := by
      rw [← hnormC]
      exact hcpos
    rw [abs_of_pos hzu]
  have hreCos : c.re = ‖c‖ * Real.cos (Complex.arg Z + Complex.arg U) := by
    have hmul := re_mul_eq_norm_mul_cos Z U
    have hre : c.re = ‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U) := by
      simpa [hcZ] using hmul
    rw [hre, hnormC]
  have hreQuarter : -(‖c‖ / 4) ≤ c.re := by
    have hcosge : -(1 / 4) ≤ Real.cos (Complex.arg Z + Complex.arg U) := by
      linarith [hcosSum]
    rw [hreCos]
    nlinarith
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcpos
  have hinvn : ‖c⁻¹‖ ≤ 1 / 256 := by
    rw [norm_inv]
    have h := (inv_le_inv₀ hcpos (by norm_num : (0 : ℝ) < 256)).mpr hc256
    have h256 : (256 : ℝ)⁻¹ = 1 / 256 := by norm_num
    linarith
  have hinvRe : -‖c⁻¹‖ / 4 ≤ (c⁻¹).re := by
    rw [Complex.inv_re, norm_inv, Complex.normSq_eq_norm_sq]
    have h2 : 0 < ‖c‖ ^ 2 := by positivity
    rw [le_div_iff₀ h2]
    have heq : -‖c‖⁻¹ / 4 * ‖c‖ ^ 2 = -(‖c‖ / 4) := by field_simp
    linarith [hreQuarter]
  have hsec : poleRatioSector (1 / 256) c := ⟨hc0, hinvn, hinvRe⟩
  have htrans : poleRatioTransverse c := by
    rw [poleRatioTransverse, Complex.inv_im, norm_inv, Complex.normSq_eq_norm_sq, abs_div, abs_neg,
      abs_of_pos (pow_pos hcpos 2)]
    have himratio : 3 / 4 < |c.im| / ‖c‖ := by
      rw [himAbs, mul_div_cancel_left₀ _ hcpos.ne']
      exact hsinGt
    have hposInv : 0 < ‖c‖⁻¹ := inv_pos.mpr hcpos
    calc 3 * ‖c‖⁻¹ / 4 = (3 / 4) * ‖c‖⁻¹ := by ring
      _ < (|c.im| / ‖c‖) * ‖c‖⁻¹ := mul_lt_mul_of_pos_right himratio hposInv
      _ = |c.im| / ‖c‖ ^ 2 := by field_simp
  have hreg : Q.Regular y := ⟨hyinv0, h1d0⟩
  have hsep : (fastPoleLattices S ν).Separated c 1 := by
    intro i q
    have hmul1 : (1 : ℝ) ≤ (fastPoleLattices S ν).multiple i := by
      simp only [fastPoleLattices]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have himc : 1 < |c.im| := by
      have h192 : (3 / 4 : ℝ) * 256 < |c.im| := by
        have hbound : (3 / 4) * ‖c‖ < |c.im| := by
          rw [himAbs]
          nlinarith [hsinGt, hcpos]
        have hscale : (3 / 4) * 256 ≤ (3 / 4) * ‖c‖ :=
          mul_le_mul_of_nonneg_left hc256 (by norm_num)
        linarith
      have : (3 / 4 : ℝ) * 256 = 192 := by norm_num
      linarith
    let L := fastPoleLattices S ν
    have himw : (((L.multiple i : ℂ) * c) -
        (((L.offset i + L.period i * (q : ℝ) : ℝ) : ℂ))).im =
        L.multiple i * c.im := by
      simp [L, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, fastPoleLattices]
    have hdist : |L.multiple i * c.im| ≤
        ‖(L.multiple i : ℂ) * c - (((L.offset i + L.period i * (q : ℝ) : ℝ) : ℂ))‖ := by
      rw [← himw]
      exact Complex.abs_im_le_norm _
    have habs : |L.multiple i * c.im| = L.multiple i * |c.im| := by
      rw [abs_mul, abs_of_pos (L.multiple_positive i)]
    have hbig : 1 < |L.multiple i * c.im| := by
      rw [habs]
      have hge : |c.im| ≤ L.multiple i * |c.im| := by
        have hnn : 0 ≤ |c.im| := abs_nonneg _
        nlinarith [hmul1]
      linarith
    exact le_of_lt (hbig.trans_le hdist)
  have hloss : Real.log (1 : ℝ)⁻¹ ≤
      0 + eps * ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re := by
    simp only [inv_one, Real.log_one]
    have hRe0 : 0 ≤ ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re := by
      linarith [hReScale, hR₀1]
    have hmul : 0 ≤ eps * ((T.geometry.determination sign g.ratioNode).scale g.ratioNode z).re :=
      mul_nonneg heps.le hRe0
    simpa [zero_add] using hmul
  have hcutMargin := fastCutoff_margin κ.cutoff_pos hclow hc256
  have hcut : 64 * ((fastCutoff κ.cutoff p : ℝ) + 1) < ‖c‖ := by
    have hN : (0 : ℝ) ≤ (fastCutoff κ.cutoff p : ℝ) := Nat.cast_nonneg _
    linarith
  have hhalf := half_sector_of_poleRatioSector hsec
  have hadm : (fastPoleLattices S ν).Admissible c := ⟨1, by norm_num, hsep⟩
  have hpf := fastPoleFree_of_admissible S ν c hadm
  have hdisk : ∀ w : ℂ, ‖w‖ ≤ 2 * ‖fastSlotAt g y.1 .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν) c w := by
    intro w hw
    refine fastPoleFree_of_separated_small S ν c 1 hsep w ?_
    have hshift : ‖fastSlotAt g y.1 .shift trivial‖ ≤ e₀ := hslot _
    have hw' : ‖w‖ ≤ 2 * e₀ := le_trans hw (mul_le_mul_of_nonneg_left hshift (by norm_num))
    have htwo : Mf * (2 * e₀) ≤ 1 / 2 := by
      have h4 : 0 < 4 * Mf := by positivity
      have he : e₀ * (4 * Mf) ≤ 1 := (le_div_iff₀ h4).mp he₀disk
      nlinarith
    have hle : Mf * ‖w‖ ≤ Mf * (2 * e₀) := mul_le_mul_of_nonneg_left hw' hMfpos.le
    linarith
  have hnumNe : un * (1 + nθ) ≠ 0 := mul_ne_zero hun0 h1n0
  have hfloor := fastRatioUnit_room_floor κ hu0norm
  have hroom : y ∈ fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
    refine ⟨hy2 ▸ hxo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact κ.amplitude_cover _ (hy2 ▸ hx)
    · exact κ.state_cover _ (hy2 ▸ hx)
    · exact κ.parameter_cover _ (hy2 ▸ hx)
    · intro t
      exact lt_of_le_of_lt (hslot t) he₀lt
    · have hunit : Q.unit y.2 = g.ratioUnit (fastExtension D) y.2 := by
        unfold Q fastPoleRatio
        rfl
      have hnum : nθ = ∑ t, (fastPoleRatio g (fastExtension D)).numerator t y.2 * y.1 t := by
        unfold nθ Q fastPoleRatio
        rfl
      rw [← hunit, ← hnum]
      exact hnumNe
    · intro _
      refine ⟨hreg, ?_, ?_⟩
      · exact ⟨hcut, hhalf, by simp, κ.parameter_cover _ (hy2 ▸ hx), hpf, hpf⟩
      · have hcval : (fastPoleRatio g (fastExtension D)).value y = c := by
          unfold c Q
          rfl
        rw [hcval]
        exact hdisk
    · have hunit : un = g.ratioUnit (fastExtension D) y.2 := by
        unfold un Q fastPoleRatio
        rfl
      rw [← hunit]
      exact hfloor
  have hmem : x ∈ (B.withRoomValue
      (fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastPresRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastValue g Y Φ aword κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
        (fastPresRoom_sub_wide g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extractDomain
      (g.ratioNode.val + 1) := by
    let P := B.withRoomValue
      (fastPresRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastPresRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
      (fastValue g Y Φ aword κ.cutoff κ.gevrey ν false p)
      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
        (fastPresRoom_sub_wide g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))
    change x ∈ P.extractDomain (g.ratioNode.val + 1)
    rw [FlagPresentation.extractDomain, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · have hordP : P.ordinaryDomain = B.ordinaryDomain := by
        dsimp [P, Hilbert16.OneRateLayers.FlagPresentation.withRoomValue]
      have hordB : B.ordinaryDomain = Y.ordinaryDomain := by
        unfold B fastBasePres
        rfl
      rw [hordP, hordB]
      exact hxo
    · have hpt : P.pointAt (g.ratioNode.val + 1) x = y := by
        dsimp [P, y, Hilbert16.OneRateLayers.FlagPresentation.withRoomValue]
        rfl
      rw [hpt]
      exact hroom
  refine ⟨hmem, hreg, hsec, htrans, ⟨1, by norm_num, le_rfl, hsep, hloss⟩⟩

end Hilbert16.MixedLayers
