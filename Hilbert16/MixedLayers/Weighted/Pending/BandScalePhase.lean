import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma exp_div_one_add_pow_eventually_ge (p : ℕ) (A : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, A ≤ Real.exp x / (1 + x) ^ p := by
  have hpow := Real.tendsto_exp_div_pow_atTop p
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    (hpow.eventually_ge_atTop (A * (2 : ℝ) ^ p))
  refine ⟨max x₁ 1, ?_⟩
  intro x hx
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx0 : 1 ≤ x := (le_max_right _ _).trans hx
  have hlarge : A * (2 : ℝ) ^ p ≤ Real.exp x / x ^ p := hx₁ x hx₁x
  have hden : (1 + x) ^ p ≤ (2 : ℝ) ^ p * x ^ p := by
    calc
      (1 + x) ^ p ≤ (2 * x) ^ p := by
        exact pow_le_pow_left₀ (by positivity) (by nlinarith) p
      _ = (2 : ℝ) ^ p * x ^ p := by rw [mul_pow]
  have hdenpos : 0 < (1 + x) ^ p := pow_pos (by linarith) _
  have hratio : Real.exp x / ((2 : ℝ) ^ p * x ^ p) ≤ Real.exp x / (1 + x) ^ p := by
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le hdenpos
    exact hden
  have hscaled : A * ((2 : ℝ) ^ p * x ^ p) ≤ Real.exp x := by
    have hmul := mul_le_mul_of_nonneg_right hlarge
      (pow_nonneg (show 0 ≤ x by linarith) p)
    have hxpow : x ^ p ≠ 0 := pow_ne_zero _ (by linarith)
    calc
      A * ((2 : ℝ) ^ p * x ^ p) = (A * (2 : ℝ) ^ p) * x ^ p := by ring
      _ ≤ (Real.exp x / x ^ p) * x ^ p := hmul
      _ = Real.exp x := by field_simp
  have hA : A ≤ Real.exp x / ((2 : ℝ) ^ p * x ^ p) := by
    apply (le_div_iff₀ (by positivity)).2
    exact hscaled
  exact hA.trans hratio

private lemma positive_cos_phase_bound {θ : ℝ} (hcos : 0 < Real.cos θ)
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

private lemma positive_cos_phase_propagates {f : ℝ → ℝ} {a b : ℝ}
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

private lemma atHeight_re_local (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma signedHeight_atHeight_local (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_signedHeight_local (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_mem_band_iff_local {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_local, signedHeight_atHeight_local]

/-- On a band room, beyond common thresholds, the scale of a node at or after the band has large real
part, its angular speed is at least one, and its argument is at least half of the angular phase
`|Im z| Λ`. Source: `02-flags.tex:355–404,581–634`; `08-mixed.tex:129–140`. -/
theorem bandScale_phase (j kb : Fin m) (hjk : j ≤ kb) (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) (R₀ : ℝ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        R₀ ≤ ((T.geometry.determination sign j).scale kb z).re ∧ 1 ≤ T.path.rate kb z.re ∧
          |z.im| * T.path.rate kb z.re / 2 ≤
            |Complex.arg ((T.geometry.determination sign j).scale kb z)| := by
  have hm : 0 < m := j.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  have hvanishing : ∀ᶠ u : ℝ in atTop, εm.value u < (1 / 4 : ℝ) :=
    εm.tends_zero.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  obtain ⟨x₁, hx₁⟩ := exp_div_one_add_pow_eventually_ge pw (max R₀ 1)
  let x₀ := max x₁ M
  let H : RateThreshold m :=
    ⟨[(RateExpression.logarithm kb, x₀),
      (RateExpression.logarithm last, Real.exp u₀)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have hmem : e = (RateExpression.logarithm kb, x₀) ∨
        e = (RateExpression.logarithm last, Real.exp u₀) := by
      simpa [H] using he
    rcases hmem with he | he
    · left
      exact ⟨kb, congrArg Prod.fst he⟩
    · left
      exact ⟨last, congrArg Prod.fst he⟩
  · intro T hT sign z hz hready
    obtain ⟨hconstant, hbuffer, hpoly, herr⟩ := hT
    let G := T.geometry
    let u := z.re
    let D := G.determination sign j
    have hroomstart : (G.room sign j).start < u := by simpa [u] using hz.1
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    have hpathstart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
    have hlastNode : T.path.smallestNode = last := by
      have hsmallestLast := T.path.smallest_last
      apply Fin.ext
      dsimp [last]
      omega
    have hlastLog : T.path.referenceLog last u = Real.exp u := by
      rw [← hlastNode]
      exact T.path.smallest_log u hpathstart
    have hreadyLast : Real.exp u₀ ≤ T.path.referenceLog last u := by
      have h := hready (RateExpression.logarithm last, Real.exp u₀) (by simp [H])
      change Real.exp u₀ ≤ T.path.referenceLog last u at h
      exact h
    rw [hlastLog] at hreadyLast
    have hreadyU : u₀ ≤ u := Real.exp_le_exp.mp hreadyLast
    have herror : G.error.value u ≤ (1 / 4 : ℝ) := by
      exact (herr u hcommon.le).trans (le_of_lt (hu₀ u hreadyU))
    have hreadyNode : x₀ ≤ T.path.referenceLog kb u := by
      have h := hready (RateExpression.logarithm kb, x₀) (by simp [H])
      change x₀ ≤ T.path.referenceLog kb u at h
      exact h
    have hreference : 1 < T.path.referenceLog kb u :=
      G.reference_positive sign j kb u hroomstart
    have hreferenceLe : x₁ ≤ T.path.referenceLog kb u :=
      (le_max_left x₁ M).trans hreadyNode
    have hbufferLarge : max R₀ 1 ≤
        Real.exp (T.path.referenceLog kb u) / (1 + T.path.referenceLog kb u) ^ pw :=
      hx₁ _ hreferenceLe
    have hconstantPos : 0 < G.constant := G.constant_positive
    have hMPos : 0 < M := lt_of_lt_of_le hconstantPos hconstant
    have hMLe : M ≤ T.path.referenceLog kb u := (le_max_right x₁ M).trans hreadyNode
    have hlogDiv : 1 ≤ T.path.referenceLog kb u / M := by
      calc
        1 = M / M := (div_self hMPos.ne').symm
        _ ≤ T.path.referenceLog kb u / M := div_le_div_of_nonneg_right hMLe hMPos.le
    have hlogDiv' : T.path.referenceLog kb u / M ≤
        T.path.referenceLog kb u / G.constant :=
      div_le_div_of_nonneg_left (by linarith [hreference]) hconstantPos hconstant
    have hrate : 1 ≤ T.path.rate kb u :=
      hlogDiv.trans (hlogDiv'.trans (G.real_rate_bounds sign j kb u hroomstart).1)
    have hratePos : 0 < T.path.rate kb u := lt_of_lt_of_le (by norm_num) hrate
    have hretained := G.retained_buffer sign j kb z hjk hz
    have hdenpos : 0 < (1 + T.path.referenceLog kb u) ^ G.bufferPower := by
      apply pow_pos
      linarith [hreference]
    have hbufferPow : (1 + T.path.referenceLog kb u) ^ G.bufferPower ≤
        (1 + T.path.referenceLog kb u) ^ pw :=
      pow_le_pow_right₀ (by linarith [hreference]) hbuffer
    have hquotient : Real.exp (T.path.referenceLog kb u) /
        (1 + T.path.referenceLog kb u) ^ pw ≤
        Real.exp (T.path.referenceLog kb u) /
          (1 + T.path.referenceLog kb u) ^ G.bufferPower := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le hdenpos
      exact hbufferPow
    have hrealLarge : R₀ ≤ (D.scale kb z).re := by
      calc
        R₀ ≤ max R₀ 1 := le_max_left _ _
        _ ≤ Real.exp (T.path.referenceLog kb u) /
            (1 + T.path.referenceLog kb u) ^ pw := hbufferLarge
        _ ≤ Real.exp (T.path.referenceLog kb u) /
            (1 + T.path.referenceLog kb u) ^ G.bufferPower := hquotient
        _ = T.path.scale kb u / (1 + T.path.referenceLog kb u) ^ G.bufferPower := rfl
        _ ≤ (D.scale kb z).re := hretained
    have hscalePositive (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
        0 < ((G.determination sign j).scale kb w).re := by
      have hlog := G.reference_positive sign j kb w.re hw.1
      have hden : 0 < (1 + T.path.referenceLog kb w.re) ^ G.bufferPower := by
        apply pow_pos
        linarith
      have hnum : 0 < T.path.scale kb w.re := by
        change 0 < Real.exp (T.path.referenceLog kb w.re)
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
        exact positive_cos_phase_bound (hcosRoom _ hroom0) hbound0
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
          apply (atHeight_mem_band_iff_local (G.room sign p) u gp).2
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
        have hratepPos : 0 < T.path.rate p u := G.rates_positive sign p u hstartp
        have hanglep := G.angular_imaginary sign p p wgood le_rfl hwgood
        have himp : wgood.im = lateralSign sign * gp := by
          simp [wgood, atHeight]
        have hlateralAbs : |lateralSign sign| = 1 := by
          cases sign <;> simp [lateralSign]
        have himpAbs : |wgood.im| = gp := by
          rw [himp, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmallp.1]
        have hanglep' : |θp - wgood.im * T.path.rate p u| ≤
            G.error.value u * |wgood.im| * T.path.rate p u := by
          simpa [θp, wgood, atHeight] using hanglep
        have hanglepBound : |θp - wgood.im * T.path.rate p u| ≤
            (1 / 4 : ℝ) * (gp * T.path.rate p u) := by
          calc
            |θp - wgood.im * T.path.rate p u| ≤
                G.error.value u * |wgood.im| * T.path.rate p u := hanglep'
            _ = G.error.value u * (gp * T.path.rate p u) := by rw [himpAbs]; ring
            _ ≤ (1 / 4 : ℝ) * (gp * T.path.rate p u) :=
              mul_le_mul_of_nonneg_right herror (mul_nonneg hsmallp.1.le hratepPos.le)
        have hprodAbs : |wgood.im * T.path.rate p u| = gp * T.path.rate p u := by
          rw [abs_mul, himpAbs, abs_of_pos hratepPos]
        have htrianglep : gp * T.path.rate p u ≤
            |θp| + |wgood.im * T.path.rate p u - θp| := by
          calc
            gp * T.path.rate p u = |wgood.im * T.path.rate p u| := hprodAbs.symm
            _ = |(wgood.im * T.path.rate p u - θp) + θp| := by congr 1 <;> ring
            _ ≤ |θp| + |wgood.im * T.path.rate p u - θp| := by
              simpa [add_comm] using abs_add_le (wgood.im * T.path.rate p u - θp) θp
        have hdiffp : |wgood.im * T.path.rate p u - θp| ≤
            (1 / 4 : ℝ) * (gp * T.path.rate p u) := by
          simpa [abs_sub_comm] using hanglepBound
        have htriP : gp * T.path.rate p u ≤
            |θp| + (1 / 4 : ℝ) * (gp * T.path.rate p u) := by
          calc
            gp * T.path.rate p u ≤ |θp| + |wgood.im * T.path.rate p u - θp| := by
              exact htrianglep
            _ ≤ |θp| + (1 / 4 : ℝ) * (gp * T.path.rate p u) :=
              by simpa [add_comm] using add_le_add_right hdiffp (|θp|)
        have hgoodRateLower : (3 / 4 : ℝ) * (gp * T.path.rate p u) ≤ |θp| := by
          linarith [htriP]
        have hgoodRate : gp * T.path.rate p u < 2 * Real.pi / 3 := by
          have hlt : (3 / 4 : ℝ) * (gp * T.path.rate p u) < Real.pi / 2 :=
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
          (atHeight_mem_band_iff_local (G.room sign j) u t₀).2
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
        have hrateOrder : T.path.rate kb u < T.path.rate p u :=
          G.real_rate_order sign j p kb u hroomstart hpkb
        have ht₀Rate : t₀ * T.path.rate kb u ≤ gp * T.path.rate p u := by
          calc
            t₀ * T.path.rate kb u ≤ gp * T.path.rate kb u :=
              mul_le_mul_of_nonneg_right (ht₀Good.le) hratePos.le
            _ ≤ gp * T.path.rate p u :=
              mul_le_mul_of_nonneg_left hrateOrder.le hsmallp.1.le
        have hangle0 := G.angular_imaginary sign j kb w₀ hjk hw₀
        have hangle0' : |θ₀ - w₀.im * T.path.rate kb u| ≤
            G.error.value u * |w₀.im| * T.path.rate kb u := by
          simpa [θ₀, w₀, atHeight] using hangle0
        have hangle0Bound : |θ₀ - w₀.im * T.path.rate kb u| ≤
            (1 / 4 : ℝ) * (t₀ * T.path.rate kb u) := by
          calc
            |θ₀ - w₀.im * T.path.rate kb u| ≤
                G.error.value u * |w₀.im| * T.path.rate kb u := hangle0'
            _ = G.error.value u * (t₀ * T.path.rate kb u) := by rw [him₀Abs]; ring
            _ ≤ (1 / 4 : ℝ) * (t₀ * T.path.rate kb u) :=
              mul_le_mul_of_nonneg_right herror
                (mul_nonneg ht₀Pos.le hratePos.le)
        have hprod0Abs : |w₀.im * T.path.rate kb u| =
            t₀ * T.path.rate kb u := by
          rw [abs_mul, him₀Abs, abs_of_pos hratePos]
        have htriangle0 : |θ₀| ≤
            |θ₀ - w₀.im * T.path.rate kb u| + |w₀.im * T.path.rate kb u| := by
          calc
            |θ₀| = |(θ₀ - w₀.im * T.path.rate kb u) + w₀.im * T.path.rate kb u| := by
              rw [sub_add_cancel]
            _ ≤ _ := abs_add_le _ _
        have hθ₀Bound : |θ₀| ≤ (5 / 4 : ℝ) * (t₀ * T.path.rate kb u) := by
          calc
            |θ₀| ≤ |θ₀ - w₀.im * T.path.rate kb u| + |w₀.im * T.path.rate kb u| := htriangle0
            _ ≤ (1 / 4 : ℝ) * (t₀ * T.path.rate kb u) +
                (t₀ * T.path.rate kb u) := add_le_add hangle0Bound (by rw [hprod0Abs])
            _ = (5 / 4 : ℝ) * (t₀ * T.path.rate kb u) := by ring
        have hbound0 : |f t₀| < 3 * Real.pi / 2 := by
          have hθ₀ : f t₀ = θ₀ := rfl
          rw [hθ₀]
          linarith [hθ₀Bound, ht₀Rate, hgoodRate]
        refine ⟨t₀, hw₀, ?_⟩
        exact positive_cos_phase_bound (hcosRoom _ hw₀) hbound0
    obtain ⟨t₀, hroom₀, hphase₀⟩ := hanchor
    have hanchorBounds : (G.room sign j).start < u ∧
        (G.room sign j).lower u < t₀ ∧ t₀ < (G.room sign j).upper u := by
      have hb := hroom₀
      change (G.room sign j).start < (atHeight sign u t₀).re ∧
        (G.room sign j).lower (atHeight sign u t₀).re <
          signedHeight sign (atHeight sign u t₀) ∧
        signedHeight sign (atHeight sign u t₀) < (G.room sign j).upper (atHeight sign u t₀).re at hb
      rw [atHeight_re_local, signedHeight_atHeight_local] at hb
      exact hb
    let v := signedHeight sign z
    have hzline : atHeight sign u v = z := by
      dsimp [u, v]
      exact atHeight_signedHeight_local sign z
    have hzroomline : atHeight sign u v ∈ (G.room sign j).domain := by
      rw [hzline]
      exact hz
    have hzBounds : (G.room sign j).start < u ∧
        (G.room sign j).lower u < v ∧ v < (G.room sign j).upper u :=
      (atHeight_mem_band_iff_local (G.room sign j) u v).1 hzroomline
    have hpoints : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v),
        atHeight sign u s ∈ (G.room sign j).domain := by
      intro s hs
      apply (atHeight_mem_band_iff_local (G.room sign j) u s).2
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
    have hphaseTarget := positive_cos_phase_propagates
      hphaseContinuous hcosSlice hphase₀
    have hthetaPrincipal : ((G.determination sign j).logarithm kb z).im ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      change ((G.determination sign j).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
      rw [hzline] at hphaseTarget
      exact hphaseTarget
    have hargEq : Complex.arg ((D.scale kb z)) =
        ((G.determination sign j).logarithm kb z).im := by
      rw [BandDetermination.scale, Complex.arg_exp]
      exact (toIocMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [hthetaPrincipal.1, Real.pi_pos],
          by linarith [hthetaPrincipal.2, Real.pi_pos]⟩
    have hangular := G.angular_imaginary sign j kb z hjk hz
    have hangular' : |((G.determination sign j).logarithm kb z).im -
        z.im * T.path.rate kb u| ≤
        G.error.value u * |z.im| * T.path.rate kb u := by
      simpa [u] using hangular
    have hphaseNonneg : 0 ≤ |z.im| * T.path.rate kb u :=
      mul_nonneg (abs_nonneg _) hratePos.le
    have hangularQuarter : |((G.determination sign j).logarithm kb z).im -
        z.im * T.path.rate kb u| ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate kb u) := by
      calc
        |((G.determination sign j).logarithm kb z).im - z.im * T.path.rate kb u| ≤
            G.error.value u * |z.im| * T.path.rate kb u := hangular'
        _ = G.error.value u * (|z.im| * T.path.rate kb u) := by ring
        _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate kb u) :=
          mul_le_mul_of_nonneg_right herror hphaseNonneg
    have htriangle : |z.im| * T.path.rate kb u ≤
        |((G.determination sign j).logarithm kb z).im| +
          |z.im * T.path.rate kb u - ((G.determination sign j).logarithm kb z).im| := by
      calc
        |z.im| * T.path.rate kb u = |z.im * T.path.rate kb u| := by
          rw [abs_mul, abs_of_pos hratePos]
        _ = |(z.im * T.path.rate kb u -
            ((G.determination sign j).logarithm kb z).im) +
              ((G.determination sign j).logarithm kb z).im| := by congr 1 <;> ring
        _ ≤ _ := by
          simpa [add_comm] using abs_add_le
            (z.im * T.path.rate kb u - ((G.determination sign j).logarithm kb z).im)
            ((G.determination sign j).logarithm kb z).im
    have hdiff : |z.im * T.path.rate kb u -
        ((G.determination sign j).logarithm kb z).im| ≤
          (1 / 4 : ℝ) * (|z.im| * T.path.rate kb u) := by
      simpa [abs_sub_comm] using hangularQuarter
    have hphaseLower : (3 / 4 : ℝ) * (|z.im| * T.path.rate kb u) ≤
        |((G.determination sign j).logarithm kb z).im| := by
      linarith [htriangle, hdiff]
    refine ⟨hrealLarge, hrate, ?_⟩
    rw [hargEq]
    nlinarith [hphaseLower]

end Hilbert16.MixedLayers
