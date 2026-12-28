import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters
/-! # A more vertical collar lies above a given one

Two angular geometries with the same band phase on the vertical line through a point, the same rates there and the
same side differ only in their angles. If the angle of the first is at most half the angle of the second, the collar
of the first lies strictly above the collar of the second, and a fringe point of the first is a fringe point of the
second strictly above its collar. The phase has cosine `ε / Λ` on each good contour and moves at speed `Λ (1 ± e)`; the
cosines differ by at least `ε / (2 Λ)`, so the goods differ by at least `ε / (2 (1 + e) Λ ^ 2)`, more than the two
collar widths `ε / (8 Λ ^ 2) + ε / (4 Λ ^ 2)`.
Source: `03-separation.tex:106–112,1065–1102`; `02-flags.tex:581–597`; `04-calculus.tex:528–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- Two good heights of one phase with cosines `εG / Λ ≤ εS / (2 Λ)` in `(0, π / 2)` are ordered, with a gap larger than
the two collar widths. -/
theorem goods_ordered {φ f' : ℝ → ℝ} {a b Λ e εG εS gG gS wG wS : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hεG : 0 < εG) (heps : 2 * εG ≤ εS)
    (hgG : gG ∈ Ioo a b) (hgS : gS ∈ Ioo a b)
    (hcG : Real.cos (φ gG) = εG / Λ) (hcS : Real.cos (φ gS) = εS / Λ)
    (hpG : 0 < φ gG ∧ φ gG < Real.pi / 2) (hpS : 0 < φ gS ∧ φ gS < Real.pi / 2)
    (hwG : wG ≤ εG / (4 * Λ ^ 2)) (hwS : wS ≤ εS / (4 * Λ ^ 2)) :
    gS + wS < gG - wG := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have hεS : 0 < εS := by linarith
  have hcos_lt : Real.cos (φ gG) < Real.cos (φ gS) := by
    rw [hcG, hcS]
    exact div_lt_div_of_pos_right (by linarith) hΛ
  have hphase : φ gS < φ gG := by
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hpG.1.le (by linarith [Real.pi_pos, hpS.2]) hle
    linarith
  have hlt : gS < gG := by
    by_contra hle
    push Not at hle
    have := mono hgG hgS hle
    linarith
  have hheight : φ gG - φ gS ≤ (1 + e) * Λ * (gG - gS) := by
    have h3 : (1 + e) * Λ * gS - φ gS ≤ (1 + e) * Λ * gG - φ gG := lip hgS hgG hlt.le
    have : (1 + e) * Λ * (gG - gS) = (1 + e) * Λ * gG - (1 + e) * Λ * gS := by ring
    linarith
  have hdiff : εS / Λ - εG / Λ ≤ φ gG - φ gS := by
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ gS) (φ gG))).2
    rw [hcG, hcS, abs_sub_comm, abs_of_pos (by linarith : 0 < φ gG - φ gS)] at h'
    linarith
  have htpos : 0 < εS / Λ := div_pos hεS hΛ
  have hhalf : εS / Λ / 2 ≤ φ gG - φ gS := by
    have h1 : εG / Λ ≤ (εS / 2) / Λ := div_le_div_of_nonneg_right (by linarith) hΛ.le
    have h2 : (εS / 2) / Λ = εS / Λ / 2 := by ring
    linarith
  have a1 : Λ * wG ≤ εS / Λ / 8 := by
    have h1 : wG * (4 * Λ ^ 2) ≤ εG := (le_div_iff₀ (by positivity)).1 hwG
    have h2 : Λ * wG * (8 * Λ) ≤ εS := by nlinarith
    have h3 : Λ * wG ≤ εS / (8 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : εS / (8 * Λ) = εS / Λ / 8 := by ring
    linarith
  have a2 : Λ * wS ≤ εS / Λ / 4 := by
    have h1 : wS * (4 * Λ ^ 2) ≤ εS := (le_div_iff₀ (by positivity)).1 hwS
    have h2 : Λ * wS * (4 * Λ) ≤ εS := by nlinarith
    have h3 : Λ * wS ≤ εS / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : εS / (4 * Λ) = εS / Λ / 4 := by ring
    linarith
  have h1 : Λ * (wG + wS) ≤ 3 * (εS / Λ) / 8 := by nlinarith
  have hsum : (1 + e) * Λ * (wG + wS) < εS / Λ / 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 he) htpos.le]
  have hX : (1 + e) * Λ * (wG + wS) < (1 + e) * Λ * (gG - gS) := by linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

#print axioms goods_ordered

/-- The same with a second phase at the first good: if the first geometry's own phase `θG` at its good has cosine
`εG / Λ` and the second phase differs from it there by at most `δ` with `δ Λ ≤ εS / 16`, the goods are still ordered
with a gap above both collar widths. This is the collar order of two determinations which are only close.
Source: `03-separation.tex:1065–1102`; `02-flags.tex:581–597`. -/
theorem goods_ordered_close {φ f' : ℝ → ℝ} {a b Λ e εG εS gG gS wG wS θG δ : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hεG : 0 < εG) (heps : 2 * εG ≤ εS)
    (hgG : gG ∈ Ioo a b) (hgS : gS ∈ Ioo a b)
    (hcG : Real.cos θG = εG / Λ) (hcS : Real.cos (φ gS) = εS / Λ)
    (hpG : 0 < θG ∧ θG < Real.pi / 2) (hpS : 0 < φ gS ∧ φ gS < Real.pi / 2)
    (hclose : |φ gG - θG| ≤ δ) (hδ : δ * Λ ≤ εS / 16)
    (hwG : wG ≤ εG / (4 * Λ ^ 2)) (hwS : wS ≤ εS / (4 * Λ ^ 2)) :
    gS + wS < gG - wG := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have hεS : 0 < εS := by linarith
  have htpos : 0 < εS / Λ := div_pos hεS hΛ
  -- the own phases are ordered with a gap `εS / (2 Λ)`
  have hθ : θG - φ gS ≥ εS / Λ - εG / Λ := by
    have hcos_lt : Real.cos θG < Real.cos (φ gS) := by
      rw [hcG, hcS]
      exact div_lt_div_of_pos_right (by linarith) hΛ
    have hord : φ gS < θG := by
      by_contra hle
      push Not at hle
      have := Real.cos_le_cos_of_nonneg_of_le_pi hpG.1.le (by linarith [Real.pi_pos, hpS.2]) hle
      linarith
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ gS) θG)).2
    rw [hcG, hcS, abs_sub_comm, abs_of_pos (by linarith : 0 < θG - φ gS)] at h'
    linarith
  have hhalf : εS / Λ / 2 ≤ εS / Λ - εG / Λ := by
    have h1 : εG / Λ ≤ (εS / 2) / Λ := div_le_div_of_nonneg_right (by linarith) hΛ.le
    have h2 : (εS / 2) / Λ = εS / Λ / 2 := by ring
    linarith
  have hδ' : δ ≤ εS / Λ / 16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16), le_div_iff₀ hΛ]
    linarith
  have hgap : 7 * (εS / Λ) / 16 ≤ φ gG - φ gS := by
    have := (abs_le.1 hclose).1
    linarith
  have hlt : gS < gG := by
    by_contra hle
    push Not at hle
    have := mono hgG hgS hle
    linarith
  have hheight : φ gG - φ gS ≤ (1 + e) * Λ * (gG - gS) := by
    have h3 : (1 + e) * Λ * gS - φ gS ≤ (1 + e) * Λ * gG - φ gG := lip hgS hgG hlt.le
    have : (1 + e) * Λ * (gG - gS) = (1 + e) * Λ * gG - (1 + e) * Λ * gS := by ring
    linarith
  have a1 : Λ * wG ≤ εS / Λ / 8 := by
    have h1 : wG * (4 * Λ ^ 2) ≤ εG := (le_div_iff₀ (by positivity)).1 hwG
    have h2 : Λ * wG * (8 * Λ) ≤ εS := by nlinarith
    have h3 : Λ * wG ≤ εS / (8 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : εS / (8 * Λ) = εS / Λ / 8 := by ring
    linarith
  have a2 : Λ * wS ≤ εS / Λ / 4 := by
    have h1 : wS * (4 * Λ ^ 2) ≤ εS := (le_div_iff₀ (by positivity)).1 hwS
    have h2 : Λ * wS * (4 * Λ) ≤ εS := by nlinarith
    have h3 : Λ * wS ≤ εS / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : εS / (4 * Λ) = εS / Λ / 4 := by ring
    linarith
  have h1 : Λ * (wG + wS) ≤ 3 * (εS / Λ) / 8 := by nlinarith
  have hsum : (1 + e) * Λ * (wG + wS) < 7 * (εS / Λ) / 16 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 he) htpos.le]
  have hX : (1 + e) * Λ * (wG + wS) < (1 + e) * Λ * (gG - gS) := by linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

#print axioms goods_ordered_close

private theorem cos_th_eq' {P : FreePath F} (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

/-- Two geometries with the same band phase on the vertical line through their rooms, the same rates and the same side:
if the angle of the first is at most half the angle of the second, its collar lies strictly above the collar of the
second. Source: `03-separation.tex:106–112,1065–1102`; `02-flags.tex:581–597`. -/
theorem collar_above_of_same_phase {P P' : FreePath F} (G : AngularGeometry P) (S : AngularGeometry P')
    (sign : Bool) (j : Fin m) {u : ℝ} (hstG : (G.room sign j).start < u) (hstS : (S.room sign j).start < u)
    (hrate : P'.rate j u = P.rate j u)
    (same : ∀ v, ((G.room sign j).lower u < v ∧ v < (G.room sign j).upper u) ∨
        ((S.room sign j).lower u < v ∧ v < (S.room sign j).upper u) →
      (G.determination sign j).logarithm j (atHeight sign u v) =
        (S.determination sign j).logarithm j (atHeight sign u v))
    (side : (G.room sign j).side u = (S.room sign j).side u)
    (heps : 2 * G.epsilon j ≤ S.epsilon j)
    (herrG : G.error.value u ≤ 1 / 10) (herrS : S.error.value u ≤ 1 / 10) :
    (S.room sign j).good u + (S.room sign j).collarWidth u <
      (G.room sign j).good u - (G.room sign j).collarWidth u := by
  set IG := Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) with hIG
  set IS := Ioo ((S.room sign j).lower u) ((S.room sign j).upper u) with hIS
  have ordG := (G.room sign j).ordered u hstG
  have ordS := (S.room sign j).ordered u hstS
  have cwG := (G.room sign j).collar_positive u hstG
  have cwS := (S.room sign j).collar_positive u hstS
  have swG := (G.room sign j).side_positive u hstG
  have swS := (S.room sign j).side_positive u hstS
  set a := min ((G.room sign j).lower u) ((S.room sign j).lower u)
  set b := max ((G.room sign j).upper u) ((S.room sign j).upper u)
  have cover : ∀ v ∈ Ioo a b, v ∈ IG ∨ v ∈ IS := by
    intro v hv
    have hsG1 : (G.room sign j).lower u < (G.room sign j).side u := by linarith [ordG.1, ordG.2.1]
    have hsG2 : (G.room sign j).side u < (G.room sign j).upper u := by linarith [ordG.2.2]
    have hsS1 : (S.room sign j).lower u < (S.room sign j).side u := by linarith [ordS.1, ordS.2.1]
    have hsS2 : (S.room sign j).side u < (S.room sign j).upper u := by linarith [ordS.2.2]
    rcases le_or_gt v ((G.room sign j).side u) with hle | hgt
    · rcases min_lt_iff.mp hv.1 with h | h
      · exact Or.inl ⟨h, by linarith⟩
      · exact Or.inr ⟨h, by linarith [side]⟩
    · rcases lt_max_iff.mp hv.2 with h | h
      · exact Or.inl ⟨by linarith, h⟩
      · exact Or.inr ⟨by linarith [side], h⟩
  have memG : ∀ v ∈ IG, atHeight sign u v ∈ (G.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hstG,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have memS : ∀ v ∈ IS, atHeight sign u v ∈ (S.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hstS,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have thS_eq : ∀ v ∈ IS, FlagContours.th (G.determination sign j) sign j u v =
      FlagContours.th (S.determination sign j) sign j u v := by
    intro v hv
    unfold FlagContours.th FlagContours.lg
    rw [same v (Or.inr hv)]
  set fG : ℝ → ℝ := fun v =>
    fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v) Complex.I
  set fS : ℝ → ℝ := fun v =>
    fderiv ℝ (fun w => ((S.determination sign j).logarithm j w).im) (atHeight sign u v) Complex.I
  classical
  let f' : ℝ → ℝ := fun v => if v ∈ IG then fG v else fS v
  set e := max (G.error.value u) (S.error.value u)
  have he0 : 0 ≤ e := le_max_of_le_left (G.error.nonnegative u)
  have he : e ≤ 1 / 10 := max_le herrG herrS
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hstG
  have hder : ∀ v ∈ Ioo a b, HasDerivAt (FlagContours.th (G.determination sign j) sign j u) (f' v) v := by
    intro v hv
    by_cases hvG : v ∈ IG
    · simp only [f', if_pos hvG]
      exact FlagContours.th_hasDerivAt _ sign j (G.domain_inside sign j (memG v hvG))
    · simp only [f', if_neg hvG]
      have hvS : v ∈ IS := (cover v hv).resolve_left hvG
      refine (FlagContours.th_hasDerivAt _ sign j (S.domain_inside sign j (memS v hvS))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hvS.1 hvS.2] with w hw
      exact thS_eq w hw
  have hspeed : ∀ v ∈ Ioo a b, |f' v - P.rate j u| ≤ e * P.rate j u := by
    intro v hv
    by_cases hvG : v ∈ IG
    · simp only [f', if_pos hvG]
      have h := G.angular_speed sign j j (atHeight sign u v) le_rfl (memG v hvG)
      rw [FlagContours.atHeight_re] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ.le)
    · simp only [f', if_neg hvG]
      have hvS : v ∈ IS := (cover v hv).resolve_left hvG
      have h := S.angular_speed sign j j (atHeight sign u v) le_rfl (memS v hvS)
      rw [FlagContours.atHeight_re, hrate] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ.le)
  have hgG : (G.room sign j).good u ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [ordG.1]),
      lt_of_lt_of_le (by linarith [ordG.2.1, ordG.2.2]) (le_max_left _ _)⟩
  have hgSI : (S.room sign j).good u ∈ IS :=
    ⟨by linarith [ordS.1], by linarith [ordS.2.1, ordS.2.2]⟩
  have hgS : (S.room sign j).good u ∈ Ioo a b :=
    ⟨lt_of_le_of_lt (min_le_right _ _) hgSI.1, lt_of_lt_of_le hgSI.2 (le_max_right _ _)⟩
  have hcG : Real.cos (FlagContours.th (G.determination sign j) sign j u ((G.room sign j).good u)) =
      G.epsilon j / P.rate j u := by
    rw [cos_th_eq']
    exact G.good_equation sign j u hstG
  have hcS : Real.cos (FlagContours.th (G.determination sign j) sign j u ((S.room sign j).good u)) =
      S.epsilon j / P.rate j u := by
    rw [thS_eq _ hgSI, cos_th_eq', ← hrate]
    exact S.good_equation sign j u hstS
  have hpG := G.good_phase sign j u hstG
  have hpS : 0 < FlagContours.th (G.determination sign j) sign j u ((S.room sign j).good u) ∧
      FlagContours.th (G.determination sign j) sign j u ((S.room sign j).good u) < Real.pi / 2 := by
    rw [thS_eq _ hgSI]
    exact S.good_phase sign j u hstS
  have hwS : (S.room sign j).collarWidth u ≤ S.epsilon j / (4 * P.rate j u ^ 2) := by
    rw [← hrate]
    exact S.collar_width_quarter sign j u hstS
  exact goods_ordered hder hspeed hΛ he0 he (G.epsilon_positive j) heps hgG hgS hcG hcS hpG hpS
    (G.collar_width_quarter sign j u hstG) hwS

/-- A fringe point of a geometry whose angle is at most half the angle of another with the same band phase, rates and
side is a fringe point of the other, strictly above its collar.
Source: `03-separation.tex:106–112,244–251,1065–1102`; `04-calculus.tex:528–534`. -/
theorem mem_fringe_above_of_same_phase {P P' : FreePath F} (G : AngularGeometry P) (S : AngularGeometry P')
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (G.room sign j).fringe)
    (hstS : (S.room sign j).start < z.re) (hrate : P'.rate j z.re = P.rate j z.re)
    (same : ∀ v, ((G.room sign j).lower z.re < v ∧ v < (G.room sign j).upper z.re) ∨
        ((S.room sign j).lower z.re < v ∧ v < (S.room sign j).upper z.re) →
      (G.determination sign j).logarithm j (atHeight sign z.re v) =
        (S.determination sign j).logarithm j (atHeight sign z.re v))
    (side : (G.room sign j).side z.re = (S.room sign j).side z.re)
    (heps : 2 * G.epsilon j ≤ S.epsilon j)
    (herrG : G.error.value z.re ≤ 1 / 10) (herrS : S.error.value z.re ≤ 1 / 10) :
    z ∈ (S.room sign j).fringe ∧
      (S.room sign j).good z.re + (S.room sign j).collarWidth z.re < signedHeight sign z := by
  have hstG : (G.room sign j).start < z.re := hz.1.1
  have order := collar_above_of_same_phase G S sign j hstG hstS hrate same side heps herrG herrS
  have ordS := (S.room sign j).ordered z.re hstS
  have cwS := (S.room sign j).collar_positive z.re hstS
  have swS := (S.room sign j).side_positive z.re hstS
  have above : (S.room sign j).good z.re + (S.room sign j).collarWidth z.re < signedHeight sign z := by
    linarith [hz.2.1]
  have below : signedHeight sign z ≤ (S.room sign j).side z.re := side ▸ hz.2.2
  refine ⟨⟨⟨hstS, by linarith [ordS.1], by linarith [ordS.2.2]⟩, by linarith, below⟩, above⟩

#print axioms collar_above_of_same_phase
#print axioms mem_fringe_above_of_same_phase

/-- A point of the preceding fringe of a coupled family, strictly above its collar and past the start of the proxy
narrowing, is a preceding-fringe target: the narrowing keeps the preceding room, so the point lies in the next room of
the narrowing below its side. Source: `03-separation.tex:529–534,901–907`; `02-flags.tex:735–760`. -/
theorem mem_precedingFringeTargets {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G) (i : ι) (sign : Bool)
    (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign (previousLevel p hp)).fringe)
    (above : ((A.test i).geometry.room sign (previousLevel p hp)).good z.re +
      ((A.test i).geometry.room sign (previousLevel p hp)).collarWidth z.re < signedHeight sign z)
    (start : (B.narrowing i).geometry.commonStart < z.re) :
    z ∈ precedingFringeTargets B i sign hp := by
  set N := (B.narrowing i).geometry with hN
  set T := (A.test i).geometry with hT
  set q := previousLevel p hp with hq
  have hqp : q < p := by
    change p.val - 1 < p.val
    omega
  have hstNp : (N.room sign p).start < z.re := by rw [N.common_start]; exact start
  have hstNq : (N.room sign q).start < z.re := by rw [N.common_start]; exact start
  have hstT : (T.room sign q).start < z.re := hz.1.1
  have good_eq := (B.narrowing i).inner_joins sign q z.re hqp hstNq hstT
  have rooms_eq := (B.narrowing i).inner_rooms sign q z.re hqp hstNq hstT
  have lower_eq : (N.room sign p).lower z.re = (N.room sign q).good z.re - (N.room sign q).collarWidth z.re :=
    N.entering_boundary sign p hp z.re start
  have hsucc : q.val + 1 < m := by
    change p.val - 1 + 1 < m
    omega
  have hqsucc : (⟨q.val + 1, hsucc⟩ : Fin m) = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
  have nested := N.contours_nested sign q hsucc z.re start
  rw [hqsucc] at nested
  have cwT := T.room sign q |>.collar_positive z.re hstT
  have swN := (N.room sign q).side_positive z.re hstNq
  have ordN := (N.room sign p).ordered z.re hstNp
  have cwN := (N.room sign p).collar_positive z.re hstNp
  have swNp := (N.room sign p).side_positive z.re hstNp
  have below : signedHeight sign z ≤ (N.room sign q).side z.re := by rw [rooms_eq.2]; exact hz.2.2
  refine ⟨⟨p, le_rfl, ⟨hstNp, ?_, ?_⟩, ?_⟩, hz, above⟩
  · rw [lower_eq, good_eq, rooms_eq.1]
    linarith
  · linarith [ordN.2.1, ordN.2.2]
  · rw [if_neg (lt_irrefl p)]
    linarith [ordN.2.1]

#print axioms mem_precedingFringeTargets

/-- The placement of a fringe point of a given geometry among the preceding-fringe targets of a coupled family whose
member has the same band phase, rate and side there and at least twice the angle, past the start of the proxy narrowing.
Source: `03-separation.tex:244–251,529–534,901–907,1065–1102`; `04-calculus.tex:528–534`. -/
theorem mem_precedingFringeTargets_of_same_phase {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell} (B : CoupledProxyFamily G) (i : ι) (sign : Bool)
    (hp : 0 < p.val) {P : FreePath F} (O : AngularGeometry P) {z : ℂ}
    (hz : z ∈ (O.room sign (previousLevel p hp)).fringe)
    (hstS : ((A.test i).geometry.room sign (previousLevel p hp)).start < z.re)
    (hrate : (A.test i).path.rate (previousLevel p hp) z.re = P.rate (previousLevel p hp) z.re)
    (same : ∀ v, ((O.room sign (previousLevel p hp)).lower z.re < v ∧
          v < (O.room sign (previousLevel p hp)).upper z.re) ∨
        (((A.test i).geometry.room sign (previousLevel p hp)).lower z.re < v ∧
          v < ((A.test i).geometry.room sign (previousLevel p hp)).upper z.re) →
      (O.determination sign (previousLevel p hp)).logarithm (previousLevel p hp) (atHeight sign z.re v) =
        ((A.test i).geometry.determination sign (previousLevel p hp)).logarithm (previousLevel p hp)
          (atHeight sign z.re v))
    (side : (O.room sign (previousLevel p hp)).side z.re =
      ((A.test i).geometry.room sign (previousLevel p hp)).side z.re)
    (heps : 2 * O.epsilon (previousLevel p hp) ≤ (A.test i).geometry.epsilon (previousLevel p hp))
    (herrO : O.error.value z.re ≤ 1 / 10) (herrS : (A.test i).geometry.error.value z.re ≤ 1 / 10)
    (start : (B.narrowing i).geometry.commonStart < z.re) :
    z ∈ precedingFringeTargets B i sign hp := by
  obtain ⟨fringe, above⟩ := mem_fringe_above_of_same_phase O (A.test i).geometry sign (previousLevel p hp) hz hstS
    hrate same side heps herrO herrS
  exact mem_precedingFringeTargets B i sign hp fringe above start

#print axioms mem_precedingFringeTargets_of_same_phase

end Hilbert16.CleanRoom
