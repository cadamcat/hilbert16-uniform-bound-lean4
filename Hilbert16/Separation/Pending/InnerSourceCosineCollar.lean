import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.JoinEnvelope
/-!
Inner sources keep a reciprocal-rate cosine margin up to the top of their
selected good collar: the good-contour equation gives `ε_j / Λ_j` at the good
contour, the quarter collar costs at most half of it, and later phases are
smaller by the angular gap. Source: 03-separation.tex:284–290, 647–661;
02-flags.tex:581–597.
-/

open Set Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

-- Proof sketch. If p = 0 there is no inner source band (sourceBand q < p). Else let j = sourceBand q;
-- `Q.source_owned` puts z (signed height h, read on the side where h ≥ 0 via `atHeight_signedHeight`)
-- in room j below good_j + collarWidth_j, and `Q.collar_upper hp` is the quarter collar. Then
-- cos φ_{j,j} ≥ ε_j / (2Λ_j) (good equation, phase monotone below good, increment ≤ (1+err)Λ·cw above;
-- as `inner_owning_cosine_ge_half_on_collar` in Pending/InnerSafeAbsorbed.lean, private).
-- For l ≥ j: if 2Λ_l ≤ Λ_j the phase φ_{j,l} ≤ (1+err) h Λ_l < 1.1, cos ≥ 1/3; else φ_{j,l} ≤ φ_{j,j}
-- (`signedPhase_gap_ge`) and Λ_j < 2Λ_l, so cos ≥ ε_j / (4 Λ_l). Take c = min (1/3) (ε_min / 4) with
-- Λ_l ≥ 1 past the clock, ε_min = min of Q.epsilon; far = base with the error ≤ 1/8 and speed
-- comparisons added (`exists_coupled_threshold_real_floor`, `combineCoupledFarThreshold`).
set_option maxHeartbeats 400000 in
private theorem inner_source_owning_cosine_ge_half_on_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j : Fin m}
    {u v : ℝ} (hu : (geometry.room sign j).start < u)
    (hroom : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hheight : 0 ≤ v)
    (htop : v < (geometry.room sign j).good u + (geometry.room sign j).collarWidth u)
    (herr : geometry.error.value u ≤ 1 / 2)
    (hcollar : (geometry.room sign j).collarWidth u ≤
      geometry.epsilon j / (4 * P.rate j u ^ 2)) :
    geometry.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((geometry.determination sign j).logarithm j
        (atHeight sign u v)).im) := by
  have hrate := geometry.rates_positive sign j u hu
  by_cases hbelow : v ≤ (geometry.room sign j).good u
  · have hcos := cosine_ge_good_of_below geometry hroom (le_rfl)
      (by simpa only [signedHeight_atHeight] using hheight)
      (by simpa only [signedHeight_atHeight, atHeight_re] using hbelow)
      (by simpa only [atHeight_re] using lt_of_le_of_lt herr (by norm_num))
    have hhalf : geometry.epsilon j / (2 * P.rate j u) ≤
        geometry.epsilon j / P.rate j u := by
      apply div_le_div_of_nonneg_left (geometry.epsilon_positive j).le hrate
      nlinarith
    have hcosU : geometry.epsilon j / P.rate j u ≤
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      simpa only [atHeight_re] using hcos
    exact hhalf.trans hcosU
  · have hgood : (geometry.room sign j).good u ≤ v := le_of_not_ge hbelow
    let good := (geometry.room sign j).good u
    let phase := signedPhase geometry sign j j u
    have hgoodMem := good_height_mem_band (geometry.room sign j) hu
    have hroomData := (atHeight_mem_band_iff _ _ _).mp hroom
    have hgoodData := (atHeight_mem_band_iff _ _ _).mp hgoodMem
    have hstrict : v < (geometry.room sign j).upper u := hroomData.2.2
    have hmono := (signedPhase_strictMonoOn geometry hu (le_rfl)
      (lt_of_le_of_lt herr (by norm_num))).monotoneOn
    have hphaseMono : phase good ≤ phase v := hmono hgoodData.2 hroomData.2 hgood
    have hinc := signedPhase_increment_le geometry hu (le_rfl)
      (t₁ := good) (t₂ := v) hgoodData.2.1 hgood hstrict
    have hdelta : 0 ≤ v - good := by dsimp only [good]; linarith
    have hdeltaBound : v - good ≤ (geometry.room sign j).collarWidth u := by
      dsimp only [good]
      linarith
    have hincBound : phase v - phase good ≤
        (3 / 2) * P.rate j u * (v - good) := by
      have hcoef : 1 + geometry.error.value u ≤ (3 : ℝ) / 2 := by linarith
      have hcoefRate : (1 + geometry.error.value u) * P.rate j u ≤
          (3 / 2) * P.rate j u :=
        mul_le_mul_of_nonneg_right hcoef hrate.le
      exact hinc.trans (mul_le_mul_of_nonneg_right hcoefRate hdelta)
    have hincSmall : phase v - phase good ≤
        (3 / 8) * (geometry.epsilon j / P.rate j u) := by
      have h1 := mul_le_mul_of_nonneg_left hdeltaBound
        (show 0 ≤ (3 / 2) * P.rate j u by positivity)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hcollar
        (show 0 ≤ (3 / 2) * P.rate j u by positivity))
      have h3 : (3 / 2) * P.rate j u *
          (geometry.epsilon j / (4 * P.rate j u ^ 2)) =
            (3 / 8) * (geometry.epsilon j / P.rate j u) := by
        field_simp
        ring
      rw [h3] at h2
      exact hincBound.trans h2
    have hgoodCos : Real.cos (phase good) =
        geometry.epsilon j / P.rate j u := by
      have h := geometry.good_equation sign j u hu
      cases sign <;> simpa [phase, signedPhase, lateralSign, good] using h
    have hcosDiff := Real.abs_cos_sub_cos_le (phase v) (phase good)
    have hcosLower : geometry.epsilon j / P.rate j u -
        Real.cos (phase v) ≤ phase v - phase good := by
      have habs : |phase v - phase good| = phase v - phase good :=
        abs_of_nonneg (by linarith [hphaseMono])
      have hcosDiff' : |Real.cos (phase good) - Real.cos (phase v)| ≤
          phase v - phase good := by
        calc
          _ = |Real.cos (phase v) - Real.cos (phase good)| := by rw [abs_sub_comm]
          _ ≤ |phase v - phase good| := hcosDiff
          _ = phase v - phase good := habs
      rw [← hgoodCos]
      exact (le_abs_self (Real.cos (phase good) - Real.cos (phase v))).trans hcosDiff'
    have hcosPhase : geometry.epsilon j / (2 * P.rate j u) ≤ Real.cos (phase v) := by
      have htarget : geometry.epsilon j / (2 * P.rate j u) =
          (geometry.epsilon j / P.rate j u) / 2 := by ring
      rw [htarget]
      linarith [hcosLower, hincSmall]
    have hcosEq : Real.cos (phase v) =
        Real.cos (((geometry.determination sign j).logarithm j
          (atHeight sign u v)).im) := by
      cases sign <;> simp [phase, signedPhase, lateralSign, Real.cos_neg]
    simpa only [hcosEq] using hcosPhase

set_option maxHeartbeats 1000000 in
theorem exists_inner_source_cosine_threshold_of_collar (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (l : Fin m) (z : ℂ),
        (G.packet i sign).sourceBand q < p → (G.packet i sign).sourceBand q ≤ l →
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        c / (A.test i).path.rate l z.re ≤
          Real.cos ((((A.test i).geometry.determination sign ((G.packet i sign).sourceBand q)).logarithm l z).im) := by
  by_cases hp : 0 < p.val
  · obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
    obtain ⟨control, hcombined, hcontrol⟩ := exists_coupled_threshold_error_and_height
      (combineCoupledFarThreshold base Q.far) (show (0 : ℝ) < 1 / 2 by norm_num)
    let c₀ := e / 2
    have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
    let far := enlargeCoupledFarThreshold control 1
    refine ⟨min (c₀ / 8) (1 / 2), lt_min (by positivity) (by norm_num), far,
      ?_, ?_⟩
    · intro i u h
      exact (combineCoupledFarThreshold_ready
        (hcombined i u (raiseComparisonThreshold_ready_base h))).1
    · intro i sign q l z hjp hjl hz hready hactive
      let j := (G.packet i sign).sourceBand q
      let P := (A.test i).path
      let geometry := (A.test i).geometry
      have hband := (G.packet i sign).source_in_band q hactive
      have hstart := geometry.commonStart_lt_of_mem_room hband
      have hreadyControl := raiseComparisonThreshold_ready_base hready
      have hreadyCombined := hcombined i z.re hreadyControl
      have hreadyQ := (combineCoupledFarThreshold_ready hreadyCombined).2
      have herror := (hcontrol i z.re hreadyControl hstart).1
      have hjpos : 0 < j.val := by
        cases hmech : ((G.packet i sign).source q).mechanism with
        | cutoff rule r hrj hr hbefore cosineNode hlater => exact Nat.zero_le r.val |>.trans_lt hrj
        | join r hrj => exact Nat.zero_le r.val |>.trans_lt hrj
      have hheight := (signedHeight_positive_of_nonroot geometry hjpos hband).le
      have htop := Q.source_owned i sign q z hjp hz hactive
      have hcollar := Q.collar_upper hp i sign j z.re hband.1
      rw [← Q.epsilon_fixed i j] at hcollar
      have hroomAt : atHeight sign z.re (signedHeight sign z) ∈ (geometry.room sign j).domain := by
        simpa only [atHeight_signedHeight] using hband
      have hownAt := inner_source_owning_cosine_ge_half_on_collar geometry hband.1 hroomAt
        hheight htop herror hcollar
      have hown : geometry.epsilon j / (2 * P.rate j z.re) ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        simpa only [atHeight_signedHeight] using hownAt
      have hratej := geometry.rates_positive sign j z.re hband.1
      have hownCommon : c₀ / P.rate j z.re ≤
          Real.cos (((geometry.determination sign j).logarithm j z).im) := by
        calc
          _ = e / (2 * P.rate j z.re) := by dsimp [c₀]; ring
          _ ≤ geometry.epsilon j / (2 * P.rate j z.re) :=
            div_le_div_of_nonneg_right (hepsilon i j) (by positivity)
          _ ≤ _ := hown
      have hrateOne : 1 ≤ P.rate l z.re := by
        obtain ⟨t, ht, hexpr⟩ := A.speed_comparisons l
        have h := raiseComparisonThreshold_level hready ht
        rw [hexpr] at h
        exact h
      exact retained_cosine_ge_reciprocal_rate_of_owning_bound geometry hband hjl
        hheight herror hc₀ hrateOne hownCommon
  · have hpzero : p.val = 0 := by omega
    refine ⟨1, by norm_num, base, fun _ _ h => h, ?_⟩
    intro i sign q l z hjp hjl hz hready hactive
    change ((G.packet i sign).sourceBand q).val < p.val at hjp
    omega

end Hilbert16.Separation
