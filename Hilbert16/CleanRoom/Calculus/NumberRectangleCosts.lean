import Hilbert16.Separation.RectangleSourceCosts
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
/-! # Rectangle source costs with the constants and slope cutoffs displayed

The source cost bound of the preceding tube rectangles and the amplitude of the paid sources, with the cost constant
(`rectangleSourceCost`), the amplitude (`rectangleAmplitude`) and the slope cutoffs displayed. They read the source
precision, a common lower bound `elow` of the angles (through the owning cosine of the inner sources,
`innerCosineConstant`), the tolerance and the width; no constant of the members' geometries.
Source: `03-separation.tex:959–1058`. -/

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

namespace Hilbert16.CleanRoom

/-- The slope cutoff of the band phases on the tube. -/
noncomputable def bandRetainedSlope (W θ : ℝ) : ℝ := max 1 (max (64 * W) (4 * W / θ))

/-- The owning cosine constant of the inner sources for angles at least `e`. -/
noncomputable def innerCosineConstant (e : ℝ) : ℝ := min (e / 2 / 8) (1 / 2)

/-- The cost constant of the small-reference cutoff sources. -/
noncomputable def smallReferenceCost (σ e : ℝ) : ℝ :=
  σ * (min (innerCosineConstant e) 1 / 2) * Real.exp (-(1 / 4 : ℝ))

/-- The cost constant of every active source on the preceding tube. -/
noncomputable def rectangleSourceCost (σ e ε : ℝ) : ℝ :=
  min (σ * Real.exp (-ε)) (min 1 (smallReferenceCost σ e * Real.exp (-ε)))

/-- The amplitude of the paid rectangle sources. -/
noncomputable def rectangleAmplitude (σ e ε : ℝ) : ℝ :=
  σ * rectangleSourceCost σ e ε / Real.exp (1 + (1 : ℝ) / 4 * (2 + 0 + ε))

/-- The slope cutoff of the source cost bound. -/
noncomputable def sourceCostSlope (m : ℕ) (W ε : ℝ) : ℝ :=
  max (admissibleTubeSlope m W ε) (max (admissibleTubeSlope m W ε)
    (max (max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε))
      (max (bandRetainedSlope W 1) (admissibleTubeSlope m W ε))))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 400000 in
theorem inner_source_owning_cosine_ge_half_on_collar' {m k : ℕ} {F : FlagSignature m k}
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

/-- One positive amplitude suffices before every target, rate and local
cost is chosen. Only the fixed precision, cost comparison and transport
slack enter its choice. -/
theorem exists_stripWeight_amplitude_for_half_cost_displayed {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (slack : ℝ) :
    ∃ a : ℝ, a = c * d / Real.exp (1 + slack) ∧ 0 < a ∧ ∀ (κ η X₀ rate₀ rate cost : ℝ) (z : ℂ),
      0 ≤ κ → 0 ≤ η → κ + η ≤ 1 → 0 < rate₀ → 0 < rate → X₀ - 1 ≤ z.re →
      rate ≤ rate₀ * Real.exp (η * (z.re - X₀) + slack) →
      d * (Real.exp z.re / rate) ≤ cost →
      (stripWeight κ (X₀ - 1) (a * Real.exp X₀ / rate₀) z).re ≤ c / 2 * cost := by
  let a := c * d / Real.exp (1 + slack)
  have ha : 0 < a := div_pos (mul_pos hc hd) (Real.exp_pos _)
  refine ⟨a, rfl, ha, ?_⟩
  intro κ η X₀ rate₀ rate cost z hκ hη hdecay hrate₀ hrate hx htransport hcost
  apply stripWeight_re_le_half_cost hκ hη hdecay ha.le hrate₀ hrate hx htransport hc.le ?_ hcost
  exact le_of_eq (div_mul_cancel₀ _ (Real.exp_ne_zero _))

end Hilbert16.CleanRoom
