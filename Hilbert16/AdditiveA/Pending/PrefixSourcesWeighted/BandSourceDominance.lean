import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.AnchorLoss
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.BackgroundBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.FinalBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.LeadDominates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.PiBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.BandSourceDominance.PowExpHalf
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.GoodPhase
/-!
# Source dominance on the room of the band

At a ready point of the room of band `j` and a cutoff node `r` of the band (`r < j ≤ σ(r)`), every
current scale `Z_l` with `l ≥ j` has real part and logarithmic size at most a vanishing modulus times
`U = |Z_r|`: the equation `U / |Z_j| → ∞` of the source with its four cases, together with the phase
control of the band's own room when the comparison is through a bounded gap.
Source: `06-additive.tex:1458–1495` (Equation additive-source-dominance); `02-flags.tex:352–407,581–727`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-! ### Logarithms agree on overlapping rooms -/

/-- On a point of two rooms of one side, the two band determinations have the same logarithms:
free logarithms are the free path's, dependent ones the triangular formula in the common scales and
the chart background. -/
private theorem band_logarithm_agree {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (T : PacketTest F n b R) (hT : ChartTestRooms E T) {sign : Bool} {a a' : Fin m} {w : ℂ}
    (hw : w ∈ (T.geometry.room sign a).domain) (hw' : w ∈ (T.geometry.room sign a').domain)
    (l : Fin m) :
    (T.geometry.determination sign a).logarithm l w =
      (T.geometry.determination sign a').logarithm l w := by
  by_cases hl : l ∈ Set.range F.freeNode
  · obtain ⟨l', rfl⟩ := hl
    rw [(T.geometry.determination sign a).free_identity w (T.geometry.domain_inside sign a hw) l',
      (T.geometry.determination sign a').free_identity w (T.geometry.domain_inside sign a' hw') l']
  · rw [(T.geometry.determination sign a).dependency_identity w
        (T.geometry.domain_inside sign a hw) l hl,
      (T.geometry.determination sign a').dependency_identity w
        (T.geometry.domain_inside sign a' hw') l hl,
      hT.1 sign a w hw l, hT.1 sign a' w hw' l]
    congr 1
    refine Finset.sum_congr rfl fun l'' _ => ?_
    have h1 := flagScales_input_eq_scale E T hw (hT.1 sign a w hw) l''
    have h2 := flagScales_input_eq_scale E T hw' (hT.1 sign a' w hw') l''
    simp only [BandDetermination.scale] at h1 h2
    rw [← h1, ← h2]

/-- The cosine of a signed phase is the cosine of the imaginary part of the logarithm. -/
private theorem band_cos_signedPhase {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) =
      Real.cos (((G.determination sign j).logarithm l (atHeight sign u v)).im) := by
  unfold Hilbert16.Separation.signedPhase
  cases sign <;> simp [lateralSign]

/-- The real part of a band scale is the exponential of the real part of its logarithm times the
cosine of the signed phase. -/
private theorem band_scale_re {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    (j l : Fin m) (u v : ℝ) :
    ((G.determination sign j).scale l (atHeight sign u v)).re =
      Real.exp ((G.determination sign j).logarithm l (atHeight sign u v)).re *
        Real.cos (Hilbert16.Separation.signedPhase G sign j l u v) := by
  rw [band_cos_signedPhase]
  simp only [BandDetermination.scale, Complex.exp_re]

/-- The signed phase at signed height `v ≥ 0` is `v Λ_i` up to the relative angular error. -/
private theorem band_phase_height {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i : Fin m} {u v : ℝ} (hji : j ≤ i) (hv : atHeight sign u v ∈ (G.room sign j).domain)
    (hvpos : 0 ≤ v) :
    v * P.rate i u * (1 - G.error.value u) ≤ Hilbert16.Separation.signedPhase G sign j i u v ∧
      Hilbert16.Separation.signedPhase G sign j i u v ≤ v * P.rate i u * (1 + G.error.value u) := by
  have him := G.angular_imaginary sign j i (atHeight sign u v) hji hv
  rw [Hilbert16.Separation.atHeight_re, Hilbert16.Separation.atHeight_im] at him
  have hs : lateralSign sign * lateralSign sign = 1 := by cases sign <;> simp [lateralSign]
  have habs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have hsv : |lateralSign sign * v| = v := by rw [abs_mul, habs, one_mul, abs_of_nonneg hvpos]
  rw [hsv] at him
  have hfac : Hilbert16.Separation.signedPhase G sign j i u v - v * P.rate i u =
      lateralSign sign * (((G.determination sign j).logarithm i (atHeight sign u v)).im -
        lateralSign sign * v * P.rate i u) := by
    unfold Hilbert16.Separation.signedPhase
    linear_combination (v * P.rate i u) * hs
  have hX : |Hilbert16.Separation.signedPhase G sign j i u v - v * P.rate i u| ≤
      G.error.value u * v * P.rate i u := by
    rw [hfac, abs_mul, habs, one_mul]; exact him
  have hab := abs_le.mp hX
  constructor
  · linarith [hab.1]
  · linarith [hab.2]

/-- For a later index `l` beyond `i`, the signed phase difference at height `v ≥ 0` is
`v (Λ_i - Λ_l)` up to the relative angular error. -/
private theorem band_phase_gap {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i l : Fin m} {u v : ℝ} (hji : j ≤ i) (hil : i < l)
    (hv : atHeight sign u v ∈ (G.room sign j).domain) (hvpos : 0 ≤ v) :
    v * (P.rate i u - P.rate l u) * (1 - G.error.value u) ≤
        Hilbert16.Separation.signedPhase G sign j i u v -
          Hilbert16.Separation.signedPhase G sign j l u v ∧
      Hilbert16.Separation.signedPhase G sign j i u v -
          Hilbert16.Separation.signedPhase G sign j l u v ≤
        v * (P.rate i u - P.rate l u) * (1 + G.error.value u) := by
  have hgap := G.angular_gap sign j i l (atHeight sign u v) hji hil hv
  rw [Hilbert16.Separation.atHeight_re, Hilbert16.Separation.atHeight_im, Complex.sub_im] at hgap
  have hs : lateralSign sign * lateralSign sign = 1 := by cases sign <;> simp [lateralSign]
  have habs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have hsv : |lateralSign sign * v| = v := by rw [abs_mul, habs, one_mul, abs_of_nonneg hvpos]
  rw [hsv] at hgap
  have hfac : Hilbert16.Separation.signedPhase G sign j i u v -
      Hilbert16.Separation.signedPhase G sign j l u v - v * (P.rate i u - P.rate l u) =
      lateralSign sign *
        ((((G.determination sign j).logarithm i (atHeight sign u v)).im -
          ((G.determination sign j).logarithm l (atHeight sign u v)).im) -
          lateralSign sign * v * (P.rate i u - P.rate l u)) := by
    unfold Hilbert16.Separation.signedPhase
    linear_combination (v * (P.rate i u - P.rate l u)) * hs
  have hX : |Hilbert16.Separation.signedPhase G sign j i u v -
      Hilbert16.Separation.signedPhase G sign j l u v - v * (P.rate i u - P.rate l u)| ≤
      G.error.value u * v * (P.rate i u - P.rate l u) := by
    rw [hfac, abs_mul, habs, one_mul]
    exact hgap
  have hab := abs_le.mp hX
  constructor
  · linarith [hab.1]
  · linarith [hab.2]

/-- Mean value bounds for a signed phase along the vertical slice of a room. -/
private theorem band_phase_mvt {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j l : Fin m} (hjl : j ≤ l) {u t₁ t₂ : ℝ}
    (h₁ : atHeight sign u t₁ ∈ (G.room sign j).domain)
    (h₂ : atHeight sign u t₂ ∈ (G.room sign j).domain) (h12 : t₁ ≤ t₂) :
    (P.rate l u - G.error.value u * P.rate l u) * (t₂ - t₁) ≤
        Hilbert16.Separation.signedPhase G sign j l u t₂ -
          Hilbert16.Separation.signedPhase G sign j l u t₁ ∧
      Hilbert16.Separation.signedPhase G sign j l u t₂ -
          Hilbert16.Separation.signedPhase G sign j l u t₁ ≤
        (P.rate l u + G.error.value u * P.rate l u) * (t₂ - t₁) := by
  obtain ⟨hu, hl₁, hu₁⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t₁).mp h₁
  obtain ⟨-, hl₂, hu₂⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t₂).mp h₂
  have hmem : ∀ t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      atHeight sign u t ∈ (G.room sign j).domain := fun t ht =>
    (Hilbert16.Separation.atHeight_mem_band_iff _ u t).mpr ⟨hu, ht.1, ht.2⟩
  have hder : ∀ t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      HasDerivAt (Hilbert16.Separation.signedPhase G sign j l u)
        (fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im) (atHeight sign u t)
          Complex.I) t :=
    fun t ht => Hilbert16.Separation.hasDerivAt_signedPhase G (hmem t ht)
  have hspeed : ∀ t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      |fderiv ℝ (fun w => ((G.determination sign j).logarithm l w).im)
        (atHeight sign u t) Complex.I - P.rate l u| ≤ G.error.value u * P.rate l u := by
    intro t ht
    have h := G.angular_speed sign j l (atHeight sign u t) hjl (hmem t ht)
    rwa [Hilbert16.Separation.atHeight_re] at h
  have hcont : ContinuousOn (Hilbert16.Separation.signedPhase G sign j l u)
      (Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (Hilbert16.Separation.signedPhase G sign j l u)
      (interior (Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))) := by
    rw [interior_Ioo]
    exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  constructor
  · refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ioo _ _) hcont hdiff ?_ t₁
      ⟨hl₁, hu₁⟩ t₂ ⟨hl₂, hu₂⟩ h12
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hder t ht).deriv]
    have h := (abs_le.mp (hspeed t ht)).1
    linarith
  · refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ioo _ _) hcont hdiff ?_ t₁
      ⟨hl₁, hu₁⟩ t₂ ⟨hl₂, hu₂⟩ h12
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hder t ht).deriv]
    have h := (abs_le.mp (hspeed t ht)).2
    linarith


/-! ### The phase window of a positive band room -/

set_option maxHeartbeats 800000 in
/-- On the vertical slice of a positive band room `a` (previous band `p = a - 1`), the own phase
of `a` lies in `[π/2 - 2 (ε_p + Λ_p - Λ_a)/Λ_p, π/2)`: at the good point of `p`, which lies in
room `a`, the phase of `p` is `arccos (ε_p/Λ_p)` and the gap phase is at most a multiple of
`(Λ_p - Λ_a)/Λ_p`; below that point only the collar of `p` remains, and the real part of the own
scale of `a` stays positive on its room, so the phase never reaches `π/2`. -/
private theorem band_phase_window {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {a : Fin m} (ha : 0 < a.val) {u : ℝ} (hu : G.commonStart < u)
    (he : G.error.value u ≤ 1 / 10)
    (hagree : (G.determination sign ⟨a.val - 1, by omega⟩).logarithm a
        (atHeight sign u ((G.room sign ⟨a.val - 1, by omega⟩).good u)) =
      (G.determination sign a).logarithm a
        (atHeight sign u ((G.room sign ⟨a.val - 1, by omega⟩).good u)))
    {t : ℝ} (ht : atHeight sign u t ∈ (G.room sign a).domain) :
    P.rate ⟨a.val - 1, by omega⟩ u *
        (Real.pi / 2 - Hilbert16.Separation.signedPhase G sign a a u t) ≤
        2 * (G.epsilon ⟨a.val - 1, by omega⟩ +
          (P.rate ⟨a.val - 1, by omega⟩ u - P.rate a u)) ∧
      Hilbert16.Separation.signedPhase G sign a a u t < Real.pi / 2 := by
  have hpk : (⟨a.val - 1, by omega⟩ : Fin m) < a := Fin.lt_def.mpr (by simp; omega)
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hstart : ∀ x : Fin m, (G.room sign x).start < u := fun x => by
    rw [G.common_start]; exact hu
  have hΛp : 0 < P.rate ⟨a.val - 1, by omega⟩ u := G.rates_positive sign _ u (hstart _)
  have hΛa : 0 < P.rate a u := G.rates_positive sign a u (hstart a)
  have hΛpa : P.rate a u < P.rate ⟨a.val - 1, by omega⟩ u :=
    G.real_rate_order sign a ⟨a.val - 1, by omega⟩ a u (hstart a) hpk
  have hgpos : 0 < (G.room sign ⟨a.val - 1, by omega⟩).good u :=
    ((G.room sign ⟨a.val - 1, by omega⟩).collar_small u (hstart _)).1
  have hqp : atHeight sign u ((G.room sign ⟨a.val - 1, by omega⟩).good u) ∈
      (G.room sign ⟨a.val - 1, by omega⟩).domain :=
    Hilbert16.Separation.good_height_mem_band _ (hstart _)
  have hqa : atHeight sign u ((G.room sign ⟨a.val - 1, by omega⟩).good u) ∈
      (G.room sign a).domain := by
    apply G.entering_overlap sign a ha
    refine ⟨hqp, ?_⟩
    rw [Hilbert16.Separation.signedHeight_atHeight, Hilbert16.Separation.atHeight_re, sub_self,
      abs_zero]
    exact (G.room sign _).collar_positive u (hstart _)
  -- the phase of the previous band at its good point
  have hθ := G.good_phase sign ⟨a.val - 1, by omega⟩ u (hstart _)
  have hcosθ : Real.cos (Hilbert16.Separation.signedPhase G sign ⟨a.val - 1, by omega⟩
      ⟨a.val - 1, by omega⟩ u ((G.room sign ⟨a.val - 1, by omega⟩).good u)) =
      G.epsilon ⟨a.val - 1, by omega⟩ / P.rate ⟨a.val - 1, by omega⟩ u := by
    rw [band_cos_signedPhase]
    exact G.good_equation sign _ u (hstart _)
  set θ := Hilbert16.Separation.signedPhase G sign ⟨a.val - 1, by omega⟩ ⟨a.val - 1, by omega⟩ u
    ((G.room sign ⟨a.val - 1, by omega⟩).good u) with hθdef
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < Real.pi / 2 := hθ.2
  have hpi := Real.pi_pos
  have hpi2 : Real.pi < 3.15 := band_pi_lt
  -- Jordan: π/2 - θ ≤ (π/2) cos θ
  have hjordan : P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 - θ) ≤
      Real.pi / 2 * G.epsilon ⟨a.val - 1, by omega⟩ := by
    have h0 : 0 ≤ Real.pi / 2 - θ := by linarith
    have h1 : Real.pi / 2 - θ ≤ Real.pi / 2 := by linarith
    have hs := Real.mul_le_sin h0 h1
    rw [Real.sin_pi_div_two_sub, hcosθ] at hs
    have h2 : Real.pi / 2 - θ ≤ Real.pi / 2 *
        (G.epsilon ⟨a.val - 1, by omega⟩ / P.rate ⟨a.val - 1, by omega⟩ u) := by
      have hpi0 : Real.pi ≠ 0 := hpi.ne'
      have : Real.pi / 2 - θ = Real.pi / 2 * (2 / Real.pi * (Real.pi / 2 - θ)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 hΛp.le
    calc P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 - θ)
        ≤ P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 *
          (G.epsilon ⟨a.val - 1, by omega⟩ / P.rate ⟨a.val - 1, by omega⟩ u)) := h3
      _ = Real.pi / 2 * G.epsilon ⟨a.val - 1, by omega⟩ := by
        have hΛp0 : P.rate ⟨a.val - 1, by omega⟩ u ≠ 0 := hΛp.ne'
        field_simp
  -- the good height against the previous rate
  obtain ⟨hh1, -⟩ := band_phase_height G le_rfl hqp hgpos.le
  rw [← hθdef] at hh1
  -- the gap at the good point
  obtain ⟨-, hg2⟩ := band_phase_gap G le_rfl hpk hqp hgpos.le
  rw [← hθdef] at hg2
  set φq := Hilbert16.Separation.signedPhase G sign ⟨a.val - 1, by omega⟩ a u
    ((G.room sign ⟨a.val - 1, by omega⟩).good u) with hφqdef
  have hφq_eq : Hilbert16.Separation.signedPhase G sign a a u
      ((G.room sign ⟨a.val - 1, by omega⟩).good u) = φq := by
    rw [hφqdef]
    unfold Hilbert16.Separation.signedPhase
    rw [hagree]
  have hφq_le : φq ≤ θ := by
    rw [hφqdef, hθdef]
    exact Hilbert16.Separation.signedPhase_le_owning G hqp hpk.le hgpos.le (by linarith)
  -- `Λ_p (π/2 - φq) ≤ (π/2) ε_p + 2 (Λ_p - Λ_a)`
  have hφq_low : P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 - φq) ≤
      Real.pi / 2 * G.epsilon ⟨a.val - 1, by omega⟩ +
        2 * (P.rate ⟨a.val - 1, by omega⟩ u - P.rate a u) := by
    set g := (G.room sign ⟨a.val - 1, by omega⟩).good u
    set Λp := P.rate ⟨a.val - 1, by omega⟩ u
    set x := Λp - P.rate a u with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith
    set e := G.error.value u
    -- `Λp g (1 - e) ≤ θ < π/2`, so `Λp g ≤ (10/9) (π/2)`
    have hΛg : Λp * g ≤ 10 / 9 * (Real.pi / 2) := by
      have hh := mul_nonneg (mul_nonneg hgpos.le hΛp.le) (sub_nonneg.mpr he)
      linarith only [hh1, hθ1, hh]
    -- `θ - φq ≤ g x (1 + e)`
    have hgap' : Λp * (θ - φq) ≤ 11 / 10 * (10 / 9 * (Real.pi / 2)) * x := by
      have h1 : Λp * (θ - φq) ≤ Λp * (g * x * (1 + e)) := mul_le_mul_of_nonneg_left hg2 hΛp.le
      have h2 : Λp * (g * x * (1 + e)) = (Λp * g) * x * (1 + e) := by ring
      have hg0 : 0 ≤ Λp * g * x := mul_nonneg (mul_nonneg hΛp.le hgpos.le) hx0
      have h3 : (Λp * g) * x * (1 + e) ≤ (Λp * g) * x * (11 / 10) :=
        mul_le_mul_of_nonneg_left (by linarith) hg0
      have h4 : (Λp * g) * x * (11 / 10) ≤ (10 / 9 * (Real.pi / 2)) * x * (11 / 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛg hx0) (by norm_num)
      linarith
    have hπx : 11 / 10 * (10 / 9 * (Real.pi / 2)) * x ≤ 2 * x := by
      have := mul_nonneg (sub_nonneg.mpr hpi2.le) hx0
      linarith only [this, hx0]
    linarith
  constructor
  · -- lower end of the window
    obtain ⟨-, hlo, hup⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t).mp ht
    obtain ⟨-, hglo, hgup⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u _).mp hqa
    rcases le_total ((G.room sign ⟨a.val - 1, by omega⟩).good u) t with hgt | htg
    · obtain ⟨hm1, -⟩ := band_phase_mvt G le_rfl hqa ht hgt
      have hpos : 0 ≤ (P.rate a u - G.error.value u * P.rate a u) *
          (t - (G.room sign ⟨a.val - 1, by omega⟩).good u) := by
        apply mul_nonneg _ (by linarith)
        have := mul_le_mul_of_nonneg_right he hΛa.le
        linarith only [this, hΛa]
      rw [hφq_eq] at hm1
      have : φq ≤ Hilbert16.Separation.signedPhase G sign a a u t := by linarith
      have h4 : P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 -
          Hilbert16.Separation.signedPhase G sign a a u t) ≤
          P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 - φq) :=
        mul_le_mul_of_nonneg_left (by linarith) hΛp.le
      have he1 : 0 ≤ G.epsilon ⟨a.val - 1, by omega⟩ := (G.epsilon_positive _).le
      have hπε : Real.pi / 2 * G.epsilon ⟨a.val - 1, by omega⟩ ≤
          2 * G.epsilon ⟨a.val - 1, by omega⟩ :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi2]) he1
      linarith
    · obtain ⟨-, hm2⟩ := band_phase_mvt G le_rfl ht hqa htg
      rw [hφq_eq] at hm2
      -- the point lies above the entering boundary, within the previous collar
      have hent := G.entering_boundary sign a ha u hu
      rw [hent] at hlo
      have hcol := G.collar_width_quarter sign ⟨a.val - 1, by omega⟩ u (hstart _)
      have hd0 : 0 ≤ (G.room sign ⟨a.val - 1, by omega⟩).good u - t := by linarith
      have hd1 : (G.room sign ⟨a.val - 1, by omega⟩).good u - t ≤
          G.epsilon ⟨a.val - 1, by omega⟩ / (4 * (P.rate ⟨a.val - 1, by omega⟩ u) ^ 2) := by
        linarith
      have hd2 : (P.rate ⟨a.val - 1, by omega⟩ u) ^ 2 *
          ((G.room sign ⟨a.val - 1, by omega⟩).good u - t) ≤
          G.epsilon ⟨a.val - 1, by omega⟩ / 4 := by
        have := mul_le_mul_of_nonneg_left hd1 (sq_nonneg (P.rate ⟨a.val - 1, by omega⟩ u))
        calc _ ≤ (P.rate ⟨a.val - 1, by omega⟩ u) ^ 2 * (G.epsilon ⟨a.val - 1, by omega⟩ /
              (4 * (P.rate ⟨a.val - 1, by omega⟩ u) ^ 2)) := this
          _ = G.epsilon ⟨a.val - 1, by omega⟩ / 4 := by field_simp
      -- `Λ_p (φq - φ t) ≤ Λ_p (Λ_a + e Λ_a) (g - t) ≤ (11/10) Λ_p² (g - t)`
      have hdrop : P.rate ⟨a.val - 1, by omega⟩ u *
          (φq - Hilbert16.Separation.signedPhase G sign a a u t) ≤
          11 / 10 * (G.epsilon ⟨a.val - 1, by omega⟩ / 4) := by
        have h1 : φq - Hilbert16.Separation.signedPhase G sign a a u t ≤
            (P.rate a u + G.error.value u * P.rate a u) *
              ((G.room sign ⟨a.val - 1, by omega⟩).good u - t) := hm2
        have h2 : (P.rate a u + G.error.value u * P.rate a u) ≤
            11 / 10 * P.rate ⟨a.val - 1, by omega⟩ u := by
          have := mul_le_mul_of_nonneg_right he hΛa.le
          linarith only [this, hΛpa]
        have h3 := mul_le_mul_of_nonneg_left h1 hΛp.le
        have h4 : P.rate ⟨a.val - 1, by omega⟩ u * ((P.rate a u + G.error.value u * P.rate a u) *
            ((G.room sign ⟨a.val - 1, by omega⟩).good u - t)) ≤
            P.rate ⟨a.val - 1, by omega⟩ u * ((11 / 10 * P.rate ⟨a.val - 1, by omega⟩ u) *
            ((G.room sign ⟨a.val - 1, by omega⟩).good u - t)) := by
          apply mul_le_mul_of_nonneg_left _ hΛp.le
          exact mul_le_mul_of_nonneg_right h2 hd0
        have h5 : P.rate ⟨a.val - 1, by omega⟩ u * ((11 / 10 * P.rate ⟨a.val - 1, by omega⟩ u) *
            ((G.room sign ⟨a.val - 1, by omega⟩).good u - t)) =
            11 / 10 * ((P.rate ⟨a.val - 1, by omega⟩ u) ^ 2 *
              ((G.room sign ⟨a.val - 1, by omega⟩).good u - t)) := by ring
        have h6 := mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 11 / 10)
        linarith
      have he1 : 0 ≤ G.epsilon ⟨a.val - 1, by omega⟩ := (G.epsilon_positive _).le
      have hπε : Real.pi / 2 * G.epsilon ⟨a.val - 1, by omega⟩ ≤
          (2 - 11 / 40) * G.epsilon ⟨a.val - 1, by omega⟩ :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi2]) he1
      have hsplit : P.rate ⟨a.val - 1, by omega⟩ u *
          (Real.pi / 2 - Hilbert16.Separation.signedPhase G sign a a u t) =
          P.rate ⟨a.val - 1, by omega⟩ u * (Real.pi / 2 - φq) + P.rate ⟨a.val - 1, by omega⟩ u *
            (φq - Hilbert16.Separation.signedPhase G sign a a u t) := by ring
      linarith
  · -- upper end: the own scale keeps a positive real part on its room
    have hcos_pos : ∀ s, atHeight sign u s ∈ (G.room sign a).domain →
        0 < Real.cos (Hilbert16.Separation.signedPhase G sign a a u s) := by
      intro s hs
      have hbuf := G.retained_buffer sign a a (atHeight sign u s) le_rfl hs
      rw [Hilbert16.Separation.atHeight_re, band_scale_re] at hbuf
      have hL := G.reference_positive sign a a u (hstart a)
      have hlhs : 0 < P.scale a u / (1 + P.referenceLog a u) ^ G.bufferPower :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      have hprod := lt_of_lt_of_le hlhs hbuf
      exact pos_of_mul_pos_right hprod (Real.exp_pos _).le
    have hgq : Hilbert16.Separation.signedPhase G sign a a u
        ((G.room sign ⟨a.val - 1, by omega⟩).good u) < Real.pi / 2 := by
      rw [hφq_eq]; linarith
    rcases le_total t ((G.room sign ⟨a.val - 1, by omega⟩).good u) with htg | hgt
    · obtain ⟨hm1, -⟩ := band_phase_mvt G le_rfl ht hqa htg
      have hpos : 0 ≤ (P.rate a u - G.error.value u * P.rate a u) *
          ((G.room sign ⟨a.val - 1, by omega⟩).good u - t) := by
        apply mul_nonneg _ (by linarith)
        have := mul_le_mul_of_nonneg_right he hΛa.le
        linarith only [this, hΛa]
      linarith
    · by_contra hcon
      push Not at hcon
      obtain ⟨hu', hglo, hgup⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u _).mp hqa
      obtain ⟨-, htlo, htup⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t).mp ht
      have hsub : ∀ s ∈ Icc ((G.room sign ⟨a.val - 1, by omega⟩).good u) t,
          atHeight sign u s ∈ (G.room sign a).domain := fun s hs =>
        (Hilbert16.Separation.atHeight_mem_band_iff _ u s).mpr
          ⟨hu', by linarith [hs.1], by linarith [hs.2]⟩
      have hcont : ContinuousOn (Hilbert16.Separation.signedPhase G sign a a u)
          (Icc ((G.room sign ⟨a.val - 1, by omega⟩).good u) t) := fun s hs =>
        (Hilbert16.Separation.hasDerivAt_signedPhase G (hsub s hs)).continuousAt.continuousWithinAt
      have hivt := intermediate_value_Icc hgt hcont
      obtain ⟨s, hs, hseq⟩ := hivt ⟨hgq.le, hcon⟩
      have := hcos_pos s (hsub s hs)
      rw [hseq, Real.cos_pi_div_two] at this
      exact lt_irrefl _ this

/-! ### Vertical variation of the real parts of the retained scales -/

private theorem band_abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

private theorem band_re_scale_hasDerivAt {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j x : Fin m} {u t : ℝ} (ht : atHeight sign u t ∈ (G.room sign j).domain) :
    HasDerivAt (fun s : ℝ => ((G.determination sign j).scale x (atHeight sign u s)).re)
      ((Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
        fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
          ((lateralSign sign : ℂ) * Complex.I)).re) t := by
  have hlog := ((G.determination sign j).logarithm_smooth x).contDiffAt
    ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j ht))
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm x) (atHeight sign u t) :=
    hlog.differentiableAt (by simp)
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have hatt : HasDerivAt (fun s : ℝ => atHeight sign u s)
      ((lateralSign sign : ℂ) * Complex.I) t := by
    simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
      (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (u : ℂ)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hatt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp.cexp
  simpa [BandDetermination.scale, Function.comp_def] using hre

private theorem band_fderiv_re_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re := by
  have h : HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
    Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

private theorem band_fderiv_im_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  have h : HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
    Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  simp

private theorem band_re_exp_deriv_le {ℓ : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ ℓ z)
    {σ : ℝ} (hσ : |σ| = 1) :
    |(Complex.exp (ℓ z) * fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| ≤
      Real.exp (ℓ z).re *
        (|fderiv ℝ (fun w => (ℓ w).re) z Complex.I| +
          |fderiv ℝ (fun w => (ℓ w).im) z Complex.I|) := by
  have hw : fderiv ℝ ℓ z ((σ : ℂ) * Complex.I) = σ • fderiv ℝ ℓ z Complex.I := by
    rw [← Complex.real_smul, ContinuousLinearMap.map_smul]
  have hwre : |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| =
      |fderiv ℝ (fun w => (ℓ w).re) z Complex.I| := by
    rw [hw, Complex.smul_re, smul_eq_mul, abs_mul, hσ, one_mul, band_fderiv_re_apply hd]
  have hwim : |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).im| =
      |fderiv ℝ (fun w => (ℓ w).im) z Complex.I| := by
    rw [hw, Complex.smul_im, smul_eq_mul, abs_mul, hσ, one_mul, band_fderiv_im_apply hd]
  have h1 := Complex.abs_re_le_norm (Complex.exp (ℓ z) * fderiv ℝ ℓ z ((σ : ℂ) * Complex.I))
  rw [norm_mul, Complex.norm_exp] at h1
  calc _ ≤ Real.exp (ℓ z).re * ‖fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)‖ := h1
    _ ≤ Real.exp (ℓ z).re * (|(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).re| +
          |(fderiv ℝ ℓ z ((σ : ℂ) * Complex.I)).im|) :=
        mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) (Real.exp_pos _).le
    _ = _ := by rw [hwre, hwim]

private theorem band_derivative_bound {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j x : Fin m} (hjx : j ≤ x) {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    |(Complex.exp ((G.determination sign j).logarithm x z) *
        fderiv ℝ ((G.determination sign j).logarithm x) z
          ((lateralSign sign : ℂ) * Complex.I)).re| ≤
      Real.exp (P.referenceLog x z.re + G.error.value z.re) *
        ((1 + 2 * G.error.value z.re) * P.rate x z.re) := by
  have hd : DifferentiableAt ℝ ((G.determination sign j).logarithm x) z :=
    (((G.determination sign j).logarithm_smooth x).contDiffAt
      ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hz))).differentiableAt
      (by simp)
  have hstart : (G.room sign j).start < z.re := hz.1
  have hcs : (G.room sign x).start = (G.room sign j).start :=
    (G.common_start sign x).trans (G.common_start sign j).symm
  have hstart' : (G.room sign x).start < z.re := by rw [hcs]; exact hstart
  have hΛ : 0 < P.rate x z.re := G.rates_positive sign x z.re hstart'
  have hsp := G.vertical_real_speed sign j x z hjx hz
  have hang := G.angular_speed sign j x z hjx hz
  have hre := (abs_le.mp (G.angular_real sign j x z hjx hz)).2
  have hfim : |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I| ≤
      P.rate x z.re + G.error.value z.re * P.rate x z.re := by
    have h := abs_le.mp hang
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hsum : |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).re) z Complex.I| +
      |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I| ≤
      (1 + 2 * G.error.value z.re) * P.rate x z.re := by
    linarith [hsp, hfim]
  have hexp : Real.exp ((G.determination sign j).logarithm x z).re ≤
      Real.exp (P.referenceLog x z.re + G.error.value z.re) :=
    Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ Real.exp ((G.determination sign j).logarithm x z).re *
        (|fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).re) z Complex.I| +
          |fderiv ℝ (fun w => ((G.determination sign j).logarithm x w).im) z Complex.I|) :=
        band_re_exp_deriv_le hd (band_abs_lateralSign sign)
    _ ≤ Real.exp (P.referenceLog x z.re + G.error.value z.re) *
        ((1 + 2 * G.error.value z.re) * P.rate x z.re) :=
        mul_le_mul hexp hsum (by positivity) (Real.exp_pos _).le

/-- The real part of a retained scale varies along a vertical segment of a room by at most the
height times `e^{L + e} (1 + 2e) Λ`. -/
private theorem band_vertical_re_variation {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j x : Fin m} (hjx : j ≤ x) {u h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂)
    (hseg : ∀ h ∈ Icc h₁ h₂, atHeight sign u h ∈ (G.room sign j).domain) :
    |((G.determination sign j).scale x (atHeight sign u h₂)).re -
        ((G.determination sign j).scale x (atHeight sign u h₁)).re| ≤
      (h₂ - h₁) * (Real.exp (P.referenceLog x u + G.error.value u) *
        ((1 + 2 * G.error.value u) * P.rate x u)) := by
  have hbound : ∀ t ∈ Icc h₁ h₂,
      ‖(Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
        fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
          ((lateralSign sign : ℂ) * Complex.I)).re‖ ≤
      Real.exp (P.referenceLog x u + G.error.value u) *
        ((1 + 2 * G.error.value u) * P.rate x u) := by
    intro t ht
    have h := band_derivative_bound G hjx (hseg t ht)
    rw [Hilbert16.Separation.atHeight_re] at h
    rw [Real.norm_eq_abs]
    exact h
  have hderiv : ∀ t ∈ Icc h₁ h₂,
      HasDerivWithinAt (fun s : ℝ => ((G.determination sign j).scale x (atHeight sign u s)).re)
        ((Complex.exp ((G.determination sign j).logarithm x (atHeight sign u t)) *
          fderiv ℝ ((G.determination sign j).logarithm x) (atHeight sign u t)
            ((lateralSign sign : ℂ) * Complex.I)).re) (Icc h₁ h₂) t :=
    fun t ht => (band_re_scale_hasDerivAt G (hseg t ht)).hasDerivWithinAt
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc h₁ h₂)
    (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at key
  exact key.trans_eq (mul_comm _ _)

/-- The leading part `Φ = ∑ c_l Re Z_l` of a row whose coefficients vanish before `σ` varies along
a vertical segment of a room `a ≤ σ` by at most the height times `(∑ |c_l|) e^{L_σ + e} (1+2e) Λ_σ`. -/
private theorem band_sum_vertical_variation {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (T : PacketTest F n b R) (hT : ChartTestRooms E T) {sign : Bool} {a σ : Fin m}
    (c : Fin m → ℝ) (hc : ∀ l, l < σ → c l = 0) (haσ : a ≤ σ) {u t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (h₁ : atHeight sign u t₁ ∈ (T.geometry.room sign a).domain)
    (h₂ : atHeight sign u t₂ ∈ (T.geometry.room sign a).domain)
    (hL : ∀ l, σ ≤ l → T.path.referenceLog l u ≤ T.path.referenceLog σ u)
    (hΛ : ∀ l, σ ≤ l → T.path.rate l u ≤ T.path.rate σ u) :
    |(∑ l, c l * (flagScales E (T.input (atHeight sign u t₂)) l).re) -
        ∑ l, c l * (flagScales E (T.input (atHeight sign u t₁)) l).re| ≤
      (t₂ - t₁) * ((∑ l, |c l|) * (Real.exp (T.path.referenceLog σ u + T.geometry.error.value u) *
        ((1 + 2 * T.geometry.error.value u) * T.path.rate σ u))) := by
  obtain ⟨hu, hl₁, hu₁⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t₁).mp h₁
  obtain ⟨-, hl₂, hu₂⟩ := (Hilbert16.Separation.atHeight_mem_band_iff _ u t₂).mp h₂
  have hseg : ∀ h ∈ Icc t₁ t₂, atHeight sign u h ∈ (T.geometry.room sign a).domain :=
    fun h hh => (Hilbert16.Separation.atHeight_mem_band_iff _ u h).mpr
      ⟨hu, by linarith [hh.1], by linarith [hh.2]⟩
  set W := Real.exp (T.path.referenceLog σ u + T.geometry.error.value u) *
    ((1 + 2 * T.geometry.error.value u) * T.path.rate σ u) with hW
  have he0 := T.geometry.error.nonnegative u
  have hterm : ∀ l, |c l * (flagScales E (T.input (atHeight sign u t₂)) l).re -
      c l * (flagScales E (T.input (atHeight sign u t₁)) l).re| ≤ |c l| * ((t₂ - t₁) * W) := by
    intro l
    by_cases hcl : c l = 0
    · rw [hcl]; simp
    have hσl : σ ≤ l := by
      by_contra h
      exact hcl (hc l (lt_of_not_ge h))
    have hal : a ≤ l := haσ.trans hσl
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [flagScales_input_eq_scale E T h₂ (hT.1 sign a _ h₂) l,
      flagScales_input_eq_scale E T h₁ (hT.1 sign a _ h₁) l]
    refine (band_vertical_re_variation T.geometry hal h12 hseg).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h12)
    have hstart : (T.geometry.room sign σ).start < u := by
      rw [T.geometry.common_start]; rw [T.geometry.common_start] at hu; exact hu
    have hΛl : 0 < T.path.rate l u := T.geometry.rates_positive sign l u
      (by rw [T.geometry.common_start]; rw [T.geometry.common_start] at hu; exact hu)
    rw [hW]
    apply mul_le_mul (Real.exp_le_exp.mpr (by linarith [hL l hσl])) _
      (mul_nonneg (by linarith) hΛl.le) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (hΛ l hσl) (by linarith)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)


/-! ### Anchoring at the good point of the cutoff node's room -/

/-- Along the vertical line, the leading part `Φ = ∑ c_l Re Z_l` of a row with coefficients vanishing
before `σ ≥ j` drops by at most `Ω` per room between the good point of room `r` and any point of a
room `a` with `r < a ≤ j`, when `Ω` dominates the per-room height times the variation rate. -/
private theorem band_chain {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (T : PacketTest F n b R) (hT : ChartTestRooms E T) {sign : Bool} {r j σ : Fin m}
    (c : Fin m → ℝ) (hc : ∀ l, l < σ → c l = 0) (hjσ : j ≤ σ) {u : ℝ}
    (hu : T.geometry.commonStart < u) (he : T.geometry.error.value u ≤ 1 / 10)
    (hL : ∀ l, σ ≤ l → T.path.referenceLog l u ≤ T.path.referenceLog σ u)
    (hΛ : ∀ l, σ ≤ l → T.path.rate l u ≤ T.path.rate σ u) (Ω : ℝ)
    (hΩ : ∀ a : Fin m, ∀ (ha : 0 < a.val), r.val < a.val → a ≤ j →
      3 * (T.geometry.epsilon ⟨a.val - 1, by omega⟩ +
          (T.path.rate ⟨a.val - 1, by omega⟩ u - T.path.rate a u)) /
        (T.path.rate ⟨a.val - 1, by omega⟩ u * T.path.rate a u) *
        ((∑ l, |c l|) * (Real.exp (T.path.referenceLog σ u + T.geometry.error.value u) *
          ((1 + 2 * T.geometry.error.value u) * T.path.rate σ u))) ≤ Ω) :
    ∀ d : ℕ, ∀ a : Fin m, a.val = r.val + 1 + d → a ≤ j → ∀ t,
      atHeight sign u t ∈ (T.geometry.room sign a).domain →
      (∑ l, c l * (flagScales E (T.input (atHeight sign u
          ((T.geometry.room sign r).good u))) l).re) - ((d : ℝ) + 1) * Ω ≤
        ∑ l, c l * (flagScales E (T.input (atHeight sign u t)) l).re := by
  have hstart : ∀ x : Fin m, (T.geometry.room sign x).start < u := fun x => by
    rw [T.geometry.common_start]; exact hu
  have he0 := T.geometry.error.nonnegative u
  have hW0 : 0 ≤ (∑ l, |c l|) * (Real.exp (T.path.referenceLog σ u + T.geometry.error.value u) *
        ((1 + 2 * T.geometry.error.value u) * T.path.rate σ u)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by linarith) (T.geometry.rates_positive sign σ u (hstart σ)).le))
  -- one room
  have step : ∀ a : Fin m, ∀ (ha : 0 < a.val), r.val < a.val → a ≤ j → ∀ t,
      atHeight sign u t ∈ (T.geometry.room sign a).domain →
      (∑ l, c l * (flagScales E (T.input (atHeight sign u
          ((T.geometry.room sign ⟨a.val - 1, by omega⟩).good u))) l).re) - Ω ≤
        ∑ l, c l * (flagScales E (T.input (atHeight sign u t)) l).re := by
    intro a ha hra haj t ht
    have hqp := Hilbert16.Separation.good_height_mem_band
      (T.geometry.room sign ⟨a.val - 1, by omega⟩) (hstart _)
    have hqa : atHeight sign u ((T.geometry.room sign ⟨a.val - 1, by omega⟩).good u) ∈
        (T.geometry.room sign a).domain := by
      apply T.geometry.entering_overlap sign a ha
      refine ⟨hqp, ?_⟩
      rw [Hilbert16.Separation.signedHeight_atHeight, Hilbert16.Separation.atHeight_re, sub_self,
        abs_zero]
      exact (T.geometry.room sign _).collar_positive u (hstart _)
    have hagree := band_logarithm_agree E T hT hqp hqa a
    have haσ : a ≤ σ := haj.trans hjσ
    have hΛp := T.geometry.rates_positive sign ⟨a.val - 1, by omega⟩ u (hstart _)
    have hΛa := T.geometry.rates_positive sign a u (hstart a)
    have hpk : (⟨a.val - 1, by omega⟩ : Fin m) < a := Fin.lt_def.mpr (by simp; omega)
    have hΛpa := T.geometry.real_rate_order sign a ⟨a.val - 1, by omega⟩ a u (hstart a) hpk
    have hε := (T.geometry.epsilon_positive ⟨a.val - 1, by omega⟩).le
    -- height bound between two points of the room
    have hheight : ∀ t₁ t₂, atHeight sign u t₁ ∈ (T.geometry.room sign a).domain →
        atHeight sign u t₂ ∈ (T.geometry.room sign a).domain → t₁ ≤ t₂ →
        t₂ - t₁ ≤ 3 * (T.geometry.epsilon ⟨a.val - 1, by omega⟩ +
          (T.path.rate ⟨a.val - 1, by omega⟩ u - T.path.rate a u)) /
          (T.path.rate ⟨a.val - 1, by omega⟩ u * T.path.rate a u) := by
      intro t₁ t₂ h₁ h₂ h12
      obtain ⟨hm, -⟩ := band_phase_mvt T.geometry le_rfl h₁ h₂ h12
      obtain ⟨hlo, -⟩ := band_phase_window T.geometry ha hu he hagree h₁
      obtain ⟨-, hhi⟩ := band_phase_window T.geometry ha hu he hagree h₂
      rw [le_div_iff₀ (mul_pos hΛp hΛa)]
      have h3 : 0 ≤ t₂ - t₁ := sub_nonneg.mpr h12
      have hA := mul_le_mul_of_nonneg_left hm hΛp.le
      have hB := mul_lt_mul_of_pos_left hhi hΛp
      have hP1 := mul_nonneg (mul_nonneg (mul_nonneg h3 hΛa.le) hΛp.le) (sub_nonneg.mpr he)
      linarith only [hA, hB, hlo, hP1, hε, hΛpa]
    rcases le_total t ((T.geometry.room sign ⟨a.val - 1, by omega⟩).good u) with htg | hgt
    · have hv := band_sum_vertical_variation E T hT c hc haσ htg ht hqa hL hΛ
      have hh := hheight t _ ht hqa htg
      have h1 := mul_le_mul_of_nonneg_right hh hW0
      have h2 := hΩ a ha hra haj
      have h3 := (abs_le.mp hv).2
      linarith
    · have hv := band_sum_vertical_variation E T hT c hc haσ hgt hqa ht hL hΛ
      have hh := hheight _ t hqa ht hgt
      have h1 := mul_le_mul_of_nonneg_right hh hW0
      have h2 := hΩ a ha hra haj
      have h3 := (abs_le.mp hv).1
      linarith
  intro d
  induction d with
  | zero =>
    intro a had haj t ht
    have ha : 0 < a.val := by omega
    have hra : r.val < a.val := by omega
    have hpr : (⟨a.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp; omega)
    have := step a ha hra haj t ht
    rw [hpr] at this
    simpa using this
  | succ d ih =>
    intro a had haj t ht
    have ha : 0 < a.val := by omega
    have hra : r.val < a.val := by omega
    have hp : (⟨a.val - 1, by omega⟩ : Fin m).val = r.val + 1 + d := by simp; omega
    have hpj : (⟨a.val - 1, by omega⟩ : Fin m) ≤ j :=
      le_trans (Fin.le_def.mpr (by simp)) haj
    have hqp := Hilbert16.Separation.good_height_mem_band
      (T.geometry.room sign ⟨a.val - 1, by omega⟩) (hstart _)
    have h1 := ih ⟨a.val - 1, by omega⟩ hp hpj _ hqp
    have h2 := step a ha hra haj t ht
    push_cast
    linarith

/-! ### Readiness facts and small real bounds -/

/-- Readiness at the last logarithm and at the unit gap comparisons. -/
private theorem band_ready_facts {P : FreePath F} (G : AngularGeometry P) (Y : ℝ)
    {H : RateThreshold m} (hm : 0 < m)
    (hY : (RateExpression.logarithm (⟨m - 1, by omega⟩ : Fin m), Y) ∈ H.comparisons)
    (hgap : ∀ e ∈ allGapComparisons m 1, e ∈ H.comparisons) {u : ℝ}
    (hu : G.commonStart < u) (hr : H.Ready P u) :
    Y ≤ Real.exp u ∧ (∀ a b : Fin m, a < b → 1 ≤ P.referenceLog a u - P.referenceLog b u) ∧
      ∀ a : Fin m, Real.exp u ≤ P.referenceLog a u := by
  have hPu : P.start < u := lt_of_le_of_lt G.path_start hu
  have hlast : P.smallestNode = ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    have := P.smallest_last
    simp only
    omega
  have hL : P.referenceLog ⟨m - 1, by omega⟩ u = Real.exp u := by
    rw [← hlast, P.smallest_log u hPu]
  have h1 : Y ≤ Real.exp u := by
    have := hr _ hY
    change Y ≤ P.referenceLog ⟨m - 1, by omega⟩ u at this
    rw [hL] at this
    exact this
  have h2 : ∀ a b : Fin m, a < b → 1 ≤ P.referenceLog a u - P.referenceLog b u := by
    intro a b hab
    have := hr _ (hgap _ (mem_allGapComparisons.mpr ⟨a, b, hab, rfl⟩))
    change 1 ≤ P.referenceLog a u + -1 * P.referenceLog b u at this
    linarith
  refine ⟨h1, h2, fun a => ?_⟩
  have ha : a ≤ (⟨m - 1, by omega⟩ : Fin m) := Fin.le_def.mpr (by simp; omega)
  rcases lt_or_eq_of_le ha with h | h
  · have := h2 _ _ h
    linarith
  · rw [h, hL]

/-- A gap rate bounded by `C g (1 + log g)^p` with `g ≥ 1`, `C ≤ M`, `p ≤ pp` is at most
`M g^(pp+1)`. -/
private theorem band_gap_poly {Cg M g : ℝ} {pi pp : ℕ} (hC : 0 < Cg) (hCM : Cg ≤ M)
    (hg : 1 ≤ g) (hp : pi ≤ pp) : Cg * g * (1 + Real.log g) ^ pi ≤ M * g ^ (pp + 1) := by
  have hlog0 : 0 ≤ Real.log g := Real.log_nonneg hg
  have hlog1 : 1 + Real.log g ≤ g := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < g)
    linarith
  have h1 : (1 + Real.log g) ^ pi ≤ g ^ pi := pow_le_pow_left₀ (by linarith) hlog1 pi
  have h2 : g ^ pi ≤ g ^ pp := pow_le_pow_right₀ hg hp
  have hg0 : 0 ≤ g := by linarith
  calc Cg * g * (1 + Real.log g) ^ pi ≤ M * g * g ^ pp := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hCM hg0) (h1.trans h2)
          (pow_nonneg (by linarith) _)
        exact mul_nonneg (le_trans hC.le hCM) hg0
    _ = M * g ^ (pp + 1) := by ring

/-- A gap rate against a decaying weight below `exp (-(g/2))` stays below `M (pp+1)! 2^(pp+1)`. -/
private theorem band_gap_exp {Cg M g x E : ℝ} {pi pp : ℕ} (hC : 0 < Cg) (hCM : Cg ≤ M)
    (hg : 1 ≤ g) (hp : pi ≤ pp) (hx : x ≤ Cg * g * (1 + Real.log g) ^ pi) (hE : 0 ≤ E)
    (hEle : E ≤ Real.exp (-(g / 2))) :
    E * x ≤ M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) := by
  have hM : 0 < M := lt_of_lt_of_le hC hCM
  have h1 := band_gap_poly hC hCM hg hp
  have hg0 : 0 ≤ g := by linarith
  have h2 : 0 ≤ M * g ^ (pp + 1) := mul_nonneg hM.le (pow_nonneg hg0 _)
  have h3 := band_pow_mul_exp_neg_half_le (pp + 1) g hg0
  calc E * x ≤ E * (M * g ^ (pp + 1)) := mul_le_mul_of_nonneg_left (hx.trans h1) hE
    _ ≤ Real.exp (-(g / 2)) * (M * g ^ (pp + 1)) := mul_le_mul_of_nonneg_right hEle h2
    _ = M * (g ^ (pp + 1) * Real.exp (-(g / 2))) := by ring
    _ ≤ M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) := mul_le_mul_of_nonneg_left h3 hM.le

/-- `(x + 1) e^{-x} ≤ 16 / x` for `x ≥ 1`. -/
private theorem band_succ_exp_neg {x : ℝ} (hx : 1 ≤ x) : (x + 1) * Real.exp (-x) ≤ 16 / x := by
  have hx0 : 0 < x := by linarith
  have h2 := band_pow_mul_exp_neg_half_le 2 x hx0.le
  have he : Real.exp (-x) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hE0 := (Real.exp_pos (-x)).le
  have h3 : x ^ 2 * Real.exp (-x) ≤ 8 := by
    have : x ^ 2 * Real.exp (-x) ≤ x ^ 2 * Real.exp (-(x / 2)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    norm_num [Nat.factorial] at h2
    linarith
  rw [le_div_iff₀ hx0]
  nlinarith

/-! ### The estimate at one point -/

/-- Case A: the leading term of the cutoff row beats the band logarithm. -/
private theorem band_caseA {Lj Lσ Q KB Rf u Ll Rl : ℝ} (hQ : Lj ≤ Q) (hQσ : Lσ ≤ Q)
    (hσu : u + 1 ≤ Lσ) (_hKB : 0 ≤ KB) (hRf : 2 * Q - KB ≤ Rf) (hLl : Ll ≤ Lj)
    (hRl : Rl ≤ Ll + 1) (_hLj : 0 ≤ Lj) {A Bv : ℝ} (hA : A ≤ Real.exp Rl)
    (hB : Bv ≤ Lj + 1) :
    A + Bv ≤ 2 * Real.exp (1 + KB) * Real.exp (-u) * Real.exp Rf := by
  have h1 : Real.exp Rl ≤ Real.exp (Lj + 1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Lj + 1 ≤ Real.exp (Lj + 1) := by
    have := Real.add_one_le_exp (Lj + 1); linarith
  have h3 : 2 * Real.exp (Lj + 1) ≤ 2 * Real.exp (1 + KB) * Real.exp (-u) * Real.exp Rf := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have : Lj + 1 ≤ 1 + KB + (-u + Rf) := by linarith
    have := Real.exp_le_exp.mpr this
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- The estimate at one ready point of the band room, for one member of the family. -/
private theorem band_point {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (Ti : PacketTest F n b R) (hTi : ChartTestRooms E Ti) {sign : Bool} {j r σ : Fin m}
    (hrj : r < j) (hrdep : r ∉ Set.range F.freeNode) (hjσ : j ≤ σ)
    (hcσ : 0 < F.coefficient r σ) (hbefore : ∀ l, l < σ → F.coefficient r l = 0)
    {M Eb KB X₀ Y₁ Y : ℝ} {Bb pp : ℕ} (hM : 0 < M) (hEb : ∀ a, Ti.geometry.epsilon a ≤ Eb)
    (hKB : 0 ≤ KB) (hCM : Ti.geometry.constant ≤ M) (hBb : Ti.geometry.bufferPower ≤ Bb)
    (hpp : Ti.geometry.polylogPower ≤ pp)
    (hbg : ∀ (a : Fin m) (w : ℂ), w ∈ (Ti.geometry.room sign a).domain → |w.im| ≤ 1 →
      ‖(Ti.geometry.determination sign a).background w r‖ ≤ KB)
    (hX₀ : ∀ x, X₀ ≤ x → ∀ b', b' ≤ Bb →
      x ≤ F.coefficient r σ / 4 * Real.exp x / (1 + x) ^ (b' + 1))
    (hY₁ : ∀ (Cg e x Lj Λσ Λj X G : ℝ) (bi pi : ℕ),
      0 < Cg → Cg ≤ M → 0 ≤ e → e ≤ 1 / 10 → bi ≤ Bb → pi ≤ pp → Y₁ ≤ x →
      F.coefficient r σ / 4 * Real.exp x / (1 + x) ^ (bi + 1) < Lj →
      Lj / Cg ≤ Λj →
      Λσ ≤ Cg * x * (1 + Real.log x) ^ pi →
      1 ≤ G → G ≤ ((∑ l, |F.coefficient r l|) + M) * Real.exp x →
      0 ≤ X → X ≤ Cg * G * (1 + Real.log G) ^ pi →
      (m : ℝ) * (3 * (Eb + X) / Λj ^ 2 *
          ((∑ l, |F.coefficient r l|) * (Real.exp (x + e) * ((1 + 2 * e) * Λσ)))) ≤
        1 / 2 + G / 2)
    (hYX : X₀ ≤ Y) (hYY : Y₁ ≤ Y) (hYM : M ^ 2 + 1 ≤ Y)
    {z : ℂ} (hz : z ∈ (Ti.geometry.room sign j).domain)
    (hrefbg : ∀ w : ℂ, w ∈ (Ti.geometry.room sign j).domain → |w.im| ≤ 1 →
      |Ti.path.referenceBackground w.re r| ≤ M)
    (hpdz : F.coefficient r σ / 2 * ((Ti.geometry.determination sign j).scale σ z).re ≤
      (∑ l, (F.coefficient r l : ℂ) * (Ti.geometry.determination sign j).scale l z).re)
    (he : Ti.geometry.error.value z.re ≤ 1 / 10) (hYu : Y ≤ Real.exp z.re)
    (hgap : ∀ a b : Fin m, a < b →
      1 ≤ Ti.path.referenceLog a z.re - Ti.path.referenceLog b z.re)
    (hLu : ∀ a : Fin m, Real.exp z.re ≤ Ti.path.referenceLog a z.re)
    {l : Fin m} (hjl : j ≤ l) :
    |(flagScales E (Ti.input z) l).re| + logPlusNorm (flagScales E (Ti.input z) l) ≤
      (2 * Real.exp (1 + KB) + Real.exp (1 + 2 * KB + 1) *
        (2 * (Eb + M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1))) * M +
          2 * M ^ 3 * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) + 16)) *
        Real.exp (-z.re) * ‖flagScales E (Ti.input z) r‖ := by
  -- common facts at the real part `u = z.re`
  have hu : Ti.geometry.commonStart < z.re := by
    have := hz.1; rwa [Ti.geometry.common_start] at this
  have hstart : ∀ x : Fin m, (Ti.geometry.room sign x).start < z.re := fun x => by
    rw [Ti.geometry.common_start]; exact hu
  have hPu : Ti.path.start < z.re := lt_of_le_of_lt Ti.geometry.path_start hu
  have he0 := Ti.geometry.error.nonnegative z.re
  have hC0 := Ti.geometry.constant_positive
  have hexpu : 0 < Real.exp z.re := Real.exp_pos _
  have hL1 : ∀ a, 1 ≤ Ti.path.referenceLog a z.re := fun a => by
    linarith only [hLu a, hYu, hYM, sq_nonneg M]
  have hΛpos : ∀ a, 0 < Ti.path.rate a z.re := fun a =>
    Ti.geometry.rates_positive sign a z.re (hstart a)
  have hΛlow : ∀ a, Ti.path.referenceLog a z.re / Ti.geometry.constant ≤ Ti.path.rate a z.re :=
    fun a => (Ti.geometry.real_rate_bounds sign j a z.re (hstart j)).1
  have hΛu : ∀ a, Real.exp z.re / M ≤ Ti.path.rate a z.re := fun a => by
    calc Real.exp z.re / M ≤ Ti.path.referenceLog a z.re / M :=
          div_le_div_of_nonneg_right (hLu a) hM.le
      _ ≤ Ti.path.referenceLog a z.re / Ti.geometry.constant :=
          div_le_div_of_nonneg_left (by linarith [hL1 a]) hC0 hCM
      _ ≤ Ti.path.rate a z.re := hΛlow a
  have hΛord : ∀ a a' : Fin m, a ≤ a' → Ti.path.rate a' z.re ≤ Ti.path.rate a z.re := by
    intro a a' h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (Ti.geometry.real_rate_order sign j a a' z.re (hstart j) h).le
    · exact le_rfl
  have hLord : ∀ a a' : Fin m, a ≤ a' →
      Ti.path.referenceLog a' z.re ≤ Ti.path.referenceLog a z.re := by
    intro a a' h
    rcases lt_or_eq_of_le h with h | rfl
    · linarith [hgap a a' h]
    · exact le_rfl
  have hMu : M ≤ Real.exp z.re / M := by
    rw [le_div_iff₀ hM]
    have hsq : M * M = M ^ 2 := by ring
    linarith only [hYu, hYM, hsq]
  have him : ∀ (a : Fin m) (w : ℂ), w ∈ (Ti.geometry.room sign a).domain → w.re = z.re →
      |w.im| ≤ 1 := by
    intro a w hw hre
    have h := Ti.geometry.angular_width sign a w hw
    rw [hre] at h
    have hΛM : Ti.geometry.constant ≤ Ti.path.rate a z.re := by linarith [hΛu a]
    exact h.trans ((div_le_one (hΛpos a)).mpr hΛM)
  -- scales at `z`
  have hS : ∀ x, flagScales E (Ti.input z) x = (Ti.geometry.determination sign j).scale x z :=
    flagScales_input_eq_scale E Ti hz (hTi.1 sign j z hz)
  have hnorm : ∀ x, ‖flagScales E (Ti.input z) x‖ =
      Real.exp ((Ti.geometry.determination sign j).logarithm x z).re := by
    intro x; rw [hS]; simp [BandDetermination.scale, Complex.norm_exp]
  have hreal : ∀ x, j ≤ x →
      |((Ti.geometry.determination sign j).logarithm x z).re - Ti.path.referenceLog x z.re| ≤
        Ti.geometry.error.value z.re := fun x hx => Ti.geometry.angular_real sign j x z hx hz
  have hfl : ((Ti.geometry.determination sign j).logarithm l z).re ≤
      Ti.path.referenceLog l z.re + Ti.geometry.error.value z.re :=
    by linarith [(abs_le.mp (hreal l hjl)).2]
  have hlogplus : logPlusNorm (flagScales E (Ti.input z) l) ≤
      Ti.path.referenceLog j z.re + 1 := by
    unfold logPlusNorm
    rw [hnorm]
    have h1 : max 1 (Real.exp ((Ti.geometry.determination sign j).logarithm l z).re) ≤
        Real.exp (Ti.path.referenceLog j z.re + 1) := by
      apply max_le
      · exact Real.one_le_exp (by linarith [hL1 j])
      · exact Real.exp_le_exp.mpr (by linarith [hLord j l hjl])
    calc Real.log (max 1 _) ≤ Real.log (Real.exp (Ti.path.referenceLog j z.re + 1)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1
      _ = Ti.path.referenceLog j z.re + 1 := Real.log_exp _
  have hfr : ((Ti.geometry.determination sign j).logarithm r z).re =
      (∑ x, (F.coefficient r x : ℂ) * (Ti.geometry.determination sign j).scale x z).re +
        ((Ti.geometry.determination sign j).background z r).re := by
    rw [(Ti.geometry.determination sign j).dependency_identity z
      (Ti.geometry.domain_inside sign j hz) r hrdep, Complex.add_re]
    rfl
  have hbgz : |((Ti.geometry.determination sign j).background z r).re| ≤ KB :=
    (Complex.abs_re_le_norm _).trans (hbg j z hz (him j z hz rfl))
  set K := 2 * Real.exp (1 + KB) + Real.exp (1 + 2 * KB + 1) *
        (2 * (Eb + M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1))) * M +
          2 * M ^ 3 * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) + 16) with hK
  have hEb0 : 0 ≤ Eb := (Ti.geometry.epsilon_positive j).le.trans (hEb j)
  have hKp : 0 < ((pp + 1).factorial : ℝ) * 2 ^ (pp + 1) := by positivity
  have hKBpart : 0 ≤ Real.exp (1 + 2 * KB + 1) *
        (2 * (Eb + M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1))) * M +
          2 * M ^ 3 * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) + 16) := by
    apply mul_nonneg (Real.exp_pos _).le
    have h1 : 0 ≤ 2 * (Eb + M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1))) * M :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [mul_pos hM hKp])) hM.le
    have h2 : 0 ≤ 2 * M ^ 3 * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_pos hM 3).le) hKp.le
    linarith
  rw [hnorm r]
  by_cases hA : Ti.path.referenceLog j z.re ≤ F.coefficient r σ / 4 *
      Real.exp (Ti.path.referenceLog σ z.re) /
        (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1)
  · -- case A: the leading term of the row
    have hbuf := Ti.geometry.retained_buffer sign j σ z hjσ hz
    have hLσ1 := hL1 σ
    have hQ2 : 2 * (F.coefficient r σ / 4 * Real.exp (Ti.path.referenceLog σ z.re) /
        (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1)) ≤
        F.coefficient r σ / 2 * (Ti.path.scale σ z.re /
          (1 + Ti.path.referenceLog σ z.re) ^ Ti.geometry.bufferPower) := by
      unfold FreePath.scale
      have hp1 : (1 + Ti.path.referenceLog σ z.re) ^ Ti.geometry.bufferPower ≤
          (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
      have hp0 : 0 < (1 + Ti.path.referenceLog σ z.re) ^ Ti.geometry.bufferPower :=
        pow_pos (by linarith) _
      have hdiv := div_le_div_of_nonneg_left (Real.exp_pos (Ti.path.referenceLog σ z.re)).le
        hp0 hp1
      have hc := hcσ.le
      calc 2 * (F.coefficient r σ / 4 * Real.exp (Ti.path.referenceLog σ z.re) /
            (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1))
          = F.coefficient r σ / 2 * (Real.exp (Ti.path.referenceLog σ z.re) /
            (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1)) := by ring
        _ ≤ F.coefficient r σ / 2 * (Real.exp (Ti.path.referenceLog σ z.re) /
            (1 + Ti.path.referenceLog σ z.re) ^ Ti.geometry.bufferPower) :=
          mul_le_mul_of_nonneg_left hdiv (by linarith)
    have hRf : 2 * (F.coefficient r σ / 4 * Real.exp (Ti.path.referenceLog σ z.re) /
        (1 + Ti.path.referenceLog σ z.re) ^ (Ti.geometry.bufferPower + 1)) - KB ≤
        ((Ti.geometry.determination sign j).logarithm r z).re := by
      have h1 := mul_le_mul_of_nonneg_left hbuf (by linarith : 0 ≤ F.coefficient r σ / 2)
      rw [hfr]
      linarith [(abs_le.mp hbgz).1]
    have hQσ := hX₀ (Ti.path.referenceLog σ z.re) (hYX.trans (hYu.trans (hLu σ)))
      Ti.geometry.bufferPower hBb
    have hσu : z.re + 1 ≤ Ti.path.referenceLog σ z.re :=
      (Real.add_one_le_exp z.re).trans (hLu σ)
    have hAl : |(flagScales E (Ti.input z) l).re| ≤
        Real.exp ((Ti.geometry.determination sign j).logarithm l z).re :=
      (Complex.abs_re_le_norm _).trans_eq (hnorm l)
    have key := band_caseA hA hQσ hσu hKB hRf (hLord j l hjl) (by linarith) (by linarith [hL1 j])
      hAl hlogplus
    calc _ ≤ 2 * Real.exp (1 + KB) * Real.exp (-z.re) *
          Real.exp ((Ti.geometry.determination sign j).logarithm r z).re := key
      _ ≤ K * Real.exp (-z.re) *
          Real.exp ((Ti.geometry.determination sign j).logarithm r z).re := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [hK]; linarith only [hKBpart]
  · push Not at hA
    have hj0 : 0 < j.val := by have := Fin.lt_def.mp hrj; omega
    have hLσ : ∀ x, σ ≤ x → Ti.path.referenceLog x z.re ≤ Ti.path.referenceLog σ z.re :=
      fun x hx => hLord σ x hx
    have hΛσ : ∀ x, σ ≤ x → Ti.path.rate x z.re ≤ Ti.path.rate σ z.re :=
      fun x hx => hΛord σ x hx
    have hSc : 0 ≤ ∑ x, |F.coefficient r x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have hX0 : 0 ≤ Ti.path.rate r z.re - Ti.path.rate j z.re := by
      linarith [hΛord r j hrj.le]
    have hSW : 0 ≤ (∑ x, |F.coefficient r x|) *
        (Real.exp (Ti.path.referenceLog σ z.re + Ti.geometry.error.value z.re) *
          ((1 + 2 * Ti.geometry.error.value z.re) * Ti.path.rate σ z.re)) :=
      mul_nonneg hSc (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (hΛpos σ).le))
    set Ω := 3 * (Eb + (Ti.path.rate r z.re - Ti.path.rate j z.re)) / Ti.path.rate j z.re ^ 2 *
      ((∑ x, |F.coefficient r x|) *
        (Real.exp (Ti.path.referenceLog σ z.re + Ti.geometry.error.value z.re) *
          ((1 + 2 * Ti.geometry.error.value z.re) * Ti.path.rate σ z.re))) with hΩ_def
    have hΩ0 : 0 ≤ Ω := by
      rw [hΩ_def]
      exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) hSW
    have hΩroom : ∀ a : Fin m, ∀ (ha : 0 < a.val), r.val < a.val → a ≤ j →
        3 * (Ti.geometry.epsilon ⟨a.val - 1, by omega⟩ +
            (Ti.path.rate ⟨a.val - 1, by omega⟩ z.re - Ti.path.rate a z.re)) /
          (Ti.path.rate ⟨a.val - 1, by omega⟩ z.re * Ti.path.rate a z.re) *
          ((∑ l, |F.coefficient r l|) *
            (Real.exp (Ti.path.referenceLog σ z.re + Ti.geometry.error.value z.re) *
              ((1 + 2 * Ti.geometry.error.value z.re) * Ti.path.rate σ z.re))) ≤ Ω := by
      intro a ha hra haj
      rw [hΩ_def]
      apply mul_le_mul_of_nonneg_right _ hSW
      have hrp : r ≤ (⟨a.val - 1, by omega⟩ : Fin m) := Fin.le_def.mpr (by simp; omega)
      have hpj : (⟨a.val - 1, by omega⟩ : Fin m) ≤ j :=
        Fin.le_def.mpr (by simp; have := Fin.le_def.mp haj; omega)
      have hpa : (⟨a.val - 1, by omega⟩ : Fin m) ≤ a := Fin.le_def.mpr (by simp)
      have h1 := hΛord r _ hrp
      have h2 := hΛord a j haj
      have h3 := hΛord _ j hpj
      have h4 := hEb ⟨a.val - 1, by omega⟩
      have hε := (Ti.geometry.epsilon_positive ⟨a.val - 1, by omega⟩).le
      have hΛp' := hΛpos ⟨a.val - 1, by omega⟩
      have hΛa' := hΛpos a
      have hΛj' := hΛpos j
      have h5 := hΛord _ a hpa
      have hden : Ti.path.rate j z.re ^ 2 ≤
          Ti.path.rate ⟨a.val - 1, by omega⟩ z.re * Ti.path.rate a z.re := by
        rw [sq]; exact mul_le_mul h3 h2 hΛj'.le hΛp'.le
      calc 3 * (Ti.geometry.epsilon ⟨a.val - 1, by omega⟩ +
            (Ti.path.rate ⟨a.val - 1, by omega⟩ z.re - Ti.path.rate a z.re)) /
            (Ti.path.rate ⟨a.val - 1, by omega⟩ z.re * Ti.path.rate a z.re)
          ≤ 3 * (Eb + (Ti.path.rate r z.re - Ti.path.rate j z.re)) /
            (Ti.path.rate ⟨a.val - 1, by omega⟩ z.re * Ti.path.rate a z.re) :=
            div_le_div_of_nonneg_right (by linarith) (mul_pos hΛp' hΛa').le
        _ ≤ 3 * (Eb + (Ti.path.rate r z.re - Ti.path.rate j z.re)) /
            Ti.path.rate j z.re ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (pow_pos hΛj' 2) hden
    have hz' : atHeight sign z.re (signedHeight sign z) ∈ (Ti.geometry.room sign j).domain := by
      rw [Hilbert16.Separation.atHeight_signedHeight]; exact hz
    have hdj : j.val = r.val + 1 + (j.val - r.val - 1) := by
      have := Fin.lt_def.mp hrj; omega
    have hchain := band_chain E Ti hTi (F.coefficient r) hbefore hjσ hu he hLσ hΛσ Ω hΩroom
      (j.val - r.val - 1) j hdj le_rfl _ hz'
    rw [Hilbert16.Separation.atHeight_signedHeight] at hchain
    -- the anchor at the good point of room `r`
    have hqr := Hilbert16.Separation.good_height_mem_band (Ti.geometry.room sign r) (hstart r)
    have hanc := Ti.geometry.angular_real sign r r _ le_rfl hqr
    rw [Hilbert16.Separation.atHeight_re] at hanc
    have hdec : ∀ (a : Fin m) (w : ℂ), w ∈ (Ti.geometry.room sign a).domain →
        ((Ti.geometry.determination sign a).logarithm r w).re =
          (∑ x, F.coefficient r x * (flagScales E (Ti.input w) x).re) +
            ((Ti.geometry.determination sign a).background w r).re := by
      intro a w hw
      rw [(Ti.geometry.determination sign a).dependency_identity w
        (Ti.geometry.domain_inside sign a hw) r hrdep, Complex.add_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [flagScales_input_eq_scale E Ti hw (hTi.1 sign a w hw) x]
      simp only [BandDetermination.scale, Complex.re_ofReal_mul]
    have hbgq := (Complex.abs_re_le_norm _).trans (hbg r _ hqr
      (him r _ hqr (Hilbert16.Separation.atHeight_re _ _ _)))
    have hdq := hdec r _ hqr
    have hdz := hdec j z hz
    have hdm : ((j.val - r.val - 1 : ℕ) : ℝ) + 1 ≤ m := by
      have : j.val - r.val - 1 + 1 ≤ m := by have := j.isLt; omega
      exact_mod_cast this
    -- the anchoring loss
    have hdep := Ti.path.dependent_agreement r z.re hPu hrdep
    have hsumle : ∑ x, F.coefficient r x * Real.exp (Ti.path.referenceLog x z.re) ≤
        (∑ x, |F.coefficient r x|) * Real.exp (Ti.path.referenceLog σ z.re) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hcx : F.coefficient r x = 0
      · rw [hcx]; simp
      have hσx : σ ≤ x := by
        by_contra h; exact hcx (hbefore x (lt_of_not_ge h))
      calc F.coefficient r x * Real.exp (Ti.path.referenceLog x z.re)
          ≤ |F.coefficient r x| * Real.exp (Ti.path.referenceLog x z.re) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
        _ ≤ |F.coefficient r x| * Real.exp (Ti.path.referenceLog σ z.re) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hLσ x hσx)) (abs_nonneg _)
    have hexpσ : 1 ≤ Real.exp (Ti.path.referenceLog σ z.re) := Real.one_le_exp (by linarith [hL1 σ])
    have hGle : Ti.path.referenceLog r z.re - Ti.path.referenceLog j z.re ≤
        ((∑ x, |F.coefficient r x|) + M) * Real.exp (Ti.path.referenceLog σ z.re) := by
      have h1 := (abs_le.mp (hrefbg z hz (him j z hz rfl))).2
      have h2 : M ≤ M * Real.exp (Ti.path.referenceLog σ z.re) := le_mul_of_one_le_right hM.le hexpσ
      have h3 : ((∑ x, |F.coefficient r x|) + M) * Real.exp (Ti.path.referenceLog σ z.re) =
          (∑ x, |F.coefficient r x|) * Real.exp (Ti.path.referenceLog σ z.re) +
            M * Real.exp (Ti.path.referenceLog σ z.re) := by ring
      linarith only [hdep, hsumle, hL1 j, h1, h2, h3]
    have hmΩ := hY₁ Ti.geometry.constant (Ti.geometry.error.value z.re)
      (Ti.path.referenceLog σ z.re) (Ti.path.referenceLog j z.re) (Ti.path.rate σ z.re)
      (Ti.path.rate j z.re) (Ti.path.rate r z.re - Ti.path.rate j z.re)
      (Ti.path.referenceLog r z.re - Ti.path.referenceLog j z.re) Ti.geometry.bufferPower
      Ti.geometry.polylogPower hC0 hCM he0 he hBb hpp (hYY.trans (hYu.trans (hLu σ))) hA
      (hΛlow j) (Ti.geometry.real_rate_bounds sign j σ z.re (hstart j)).2 (hgap r j hrj) hGle hX0
      (Ti.geometry.real_gap_bounds sign j r j z.re (hstart j) hrj).2
    rw [← hΩ_def] at hmΩ
    have hdΩ : (((j.val - r.val - 1 : ℕ) : ℝ) + 1) * Ω ≤ (m : ℝ) * Ω :=
      mul_le_mul_of_nonneg_right hdm hΩ0
    have hRf : (Ti.path.referenceLog r z.re + Ti.path.referenceLog j z.re) / 2 -
        (1 + 2 * KB) ≤ ((Ti.geometry.determination sign j).logarithm r z).re := by
      have hbz := (abs_le.mp hbgz).1
      have hbq := (abs_le.mp hbgq).2
      have ha1 := (abs_le.mp hanc).1
      linarith only [hdz, hbz, hchain, hdΩ, hmΩ, hdq, hbq, ha1, he]
    -- the phase window of the band room at `z`
    have hqp := Hilbert16.Separation.good_height_mem_band
      (Ti.geometry.room sign ⟨j.val - 1, by omega⟩) (hstart _)
    have hqpj : atHeight sign z.re ((Ti.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re) ∈
        (Ti.geometry.room sign j).domain := by
      apply Ti.geometry.entering_overlap sign j hj0
      refine ⟨hqp, ?_⟩
      rw [Hilbert16.Separation.signedHeight_atHeight, Hilbert16.Separation.atHeight_re, sub_self,
        abs_zero]
      exact (Ti.geometry.room sign _).collar_positive z.re (hstart _)
    have hagree := band_logarithm_agree E Ti hTi hqp hqpj j
    obtain ⟨hwin1, hwin2⟩ := band_phase_window Ti.geometry hj0 hu he hagree hz'
    have ht0 : 0 < signedHeight sign z :=
      Hilbert16.Separation.signedHeight_positive_of_nonroot Ti.geometry hj0 hz
    have htle : signedHeight sign z ≤ M / Ti.path.rate j z.re := by
      have h1 : signedHeight sign z ≤ |z.im| := by
        have : |signedHeight sign z| = |z.im| := by
          cases sign <;> simp [signedHeight, lateralSign]
        rw [← this]; exact le_abs_self _
      have h2 := Ti.geometry.angular_width sign j z hz
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right hCM (hΛpos j).le))
    -- the phase of node `l` against the band phase
    have hgapl : 0 ≤ Hilbert16.Separation.signedPhase Ti.geometry sign j j z.re
          (signedHeight sign z) -
          Hilbert16.Separation.signedPhase Ti.geometry sign j l z.re (signedHeight sign z) ∧
        Hilbert16.Separation.signedPhase Ti.geometry sign j j z.re (signedHeight sign z) -
          Hilbert16.Separation.signedPhase Ti.geometry sign j l z.re (signedHeight sign z) ≤
          signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) *
            (1 + Ti.geometry.error.value z.re) := by
      rcases lt_or_eq_of_le hjl with hjl' | rfl
      · obtain ⟨g1, g2⟩ := band_phase_gap Ti.geometry le_rfl hjl' hz' ht0.le
        refine ⟨le_trans ?_ g1, g2⟩
        have := hΛord j l hjl
        apply mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
      · simp
    set φj := Hilbert16.Separation.signedPhase Ti.geometry sign j j z.re (signedHeight sign z)
      with hφj
    set φl := Hilbert16.Separation.signedPhase Ti.geometry sign j l z.re (signedHeight sign z)
      with hφl
    -- the real part of the scale of node `l`
    have hReS : (flagScales E (Ti.input z) l).re =
        Real.exp ((Ti.geometry.determination sign j).logarithm l z).re * Real.cos φl := by
      rw [hS l, hφl]
      have := band_scale_re Ti.geometry sign j l z.re (signedHeight sign z)
      rw [Hilbert16.Separation.atHeight_signedHeight] at this
      exact this
    have hReS0 : 0 ≤ (flagScales E (Ti.input z) l).re := by
      rw [hS l]
      have hbuf := Ti.geometry.retained_buffer sign j l z hjl hz
      refine le_trans ?_ hbuf
      exact (div_pos (Real.exp_pos _) (pow_pos (by linarith [hL1 l]) _)).le
    have hcos : Real.cos φl ≤ (Real.pi / 2 - φj) +
        signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) *
          (1 + Ti.geometry.error.value z.re) := by
      have h0 : 0 ≤ Real.pi / 2 - φl := by linarith only [hgapl.1, hwin2]
      have h1 := Real.sin_le h0
      rw [Real.sin_pi_div_two_sub] at h1
      linarith only [h1, hgapl.2]
    have hAl : |(flagScales E (Ti.input z) l).re| ≤
        Real.exp (Ti.path.referenceLog l z.re + Ti.geometry.error.value z.re) *
          ((Real.pi / 2 - φj) + signedHeight sign z *
            (Ti.path.rate j z.re - Ti.path.rate l z.re) * (1 + Ti.geometry.error.value z.re)) := by
      rw [abs_of_nonneg hReS0, hReS]
      have hc0 : 0 ≤ Real.cos φl := by
        have h := hReS0
        rw [hReS] at h
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg (Real.exp_pos
          ((Ti.geometry.determination sign j).logarithm l z).re) hneg
        linarith only [h, this]
      exact mul_le_mul (Real.exp_le_exp.mpr hfl) hcos hc0 (Real.exp_pos _).le
    -- the final comparison
    have hpj : (⟨j.val - 1, by omega⟩ : Fin m) < j := Fin.lt_def.mpr (by simp; omega)
    have hrp : r ≤ (⟨j.val - 1, by omega⟩ : Fin m) :=
      Fin.le_def.mpr (by simp; have := Fin.lt_def.mp hrj; omega)
    have hxp : Real.exp (-((Ti.path.referenceLog r z.re - Ti.path.referenceLog j z.re) / 2)) *
        (Ti.path.rate ⟨j.val - 1, by omega⟩ z.re - Ti.path.rate j z.re) ≤
        M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) :=
      band_gap_exp hC0 hCM (hgap _ j hpj) hpp
        (Ti.geometry.real_gap_bounds sign j _ j z.re (hstart j) hpj).2 (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by linarith [hLord r _ hrp]))
    have hy0 : 0 ≤ Ti.path.rate j z.re - Ti.path.rate l z.re := by linarith [hΛord j l hjl]
    have hy : Real.exp (-(Ti.path.referenceLog j z.re - Ti.path.referenceLog l z.re)) *
        (Ti.path.rate j z.re - Ti.path.rate l z.re) ≤
        M * (((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) := by
      rcases lt_or_eq_of_le hjl with hjl' | rfl
      · have hg := hgap j l hjl'
        exact band_gap_exp hC0 hCM hg hpp
          (Ti.geometry.real_gap_bounds sign j j l z.re (hstart j) hjl').2 (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (by linarith))
      · simp only [sub_self, mul_zero]
        exact (mul_pos hM hKp).le
    have hT2 : 0 ≤ signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) *
        (1 + Ti.geometry.error.value z.re) :=
      mul_nonneg (mul_nonneg ht0.le hy0) (by linarith)
    have hT2le : signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) *
        (1 + Ti.geometry.error.value z.re) ≤
        11 / 10 * (M / Ti.path.rate j z.re) * (Ti.path.rate j z.re - Ti.path.rate l z.re) := by
      have h1 : signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) ≤
          M / Ti.path.rate j z.re * (Ti.path.rate j z.re - Ti.path.rate l z.re) :=
        mul_le_mul_of_nonneg_right htle hy0
      have h2 : 0 ≤ M / Ti.path.rate j z.re * (Ti.path.rate j z.re - Ti.path.rate l z.re) :=
        mul_nonneg (div_nonneg hM.le (hΛpos j).le) hy0
      calc signedHeight sign z * (Ti.path.rate j z.re - Ti.path.rate l z.re) *
            (1 + Ti.geometry.error.value z.re)
          ≤ M / Ti.path.rate j z.re * (Ti.path.rate j z.re - Ti.path.rate l z.re) * (11 / 10) :=
            mul_le_mul h1 (by linarith) (by linarith) h2
        _ = 11 / 10 * (M / Ti.path.rate j z.re) *
            (Ti.path.rate j z.re - Ti.path.rate l z.re) := by ring
    have hfinal := band_caseB_final (KD := 1 + 2 * KB)
      (Kp := ((pp + 1).factorial : ℝ) * 2 ^ (pp + 1)) hRf (hLord r j hrj.le) (hLord j l hjl)
      he0 he hM (by positivity) (hEb _) (Ti.geometry.epsilon_positive _).le
      (by linarith [hwin2]) hwin1 hxp (hΛu _) hT2 hT2le hy0 hy (hΛu j) hAl hlogplus
      (band_succ_exp_neg (hL1 j)) (hLu j)
    refine hfinal.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [hK]
    have := Real.exp_pos (1 + KB)
    linarith only [this]

/-! ### One cutoff pair, and all of them -/

/-- The estimate for one pair `(j, r)`, with a constant times `e^{-u}` as modulus. -/
private theorem band_main {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight) (j r : Fin m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      r ∈ cutoffNodes F j → ∀ i sign z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ l : Fin m, j ≤ l →
          |(flagScales E ((T.test i).input z) l).re| +
              logPlusNorm (flagScales E ((T.test i).input z) l) ≤
            K * Real.exp (-z.re) * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  by_cases hr : r ∈ cutoffNodes F j
  swap
  · exact ⟨0, le_rfl, ⟨[]⟩, by simp, fun _ _ hr' => absurd hr' hr⟩
  obtain ⟨hrj, hrdep, hrzero⟩ := mem_cutoffNodes.mp hr
  obtain ⟨σ, -, hcσ, hbefore⟩ := F.leading r hrdep
  have hjσ : j ≤ σ := by
    by_contra h
    exact absurd (hrzero σ (lt_of_not_ge h)) hcσ.ne'
  have hfirst : flagFirstIndex (F.coefficient r) = σ.val :=
    flagFirstIndex_eq_of_leading_local σ hcσ hbefore
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hM := T.commonBound_positive
  have hSc : 0 ≤ ∑ l, |F.coefficient r l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEb : 0 ≤ ∑ a, R.maximumJoinEpsilon a :=
    Finset.sum_nonneg fun a _ => (R.maximumJoinEpsilon_positive a).le
  obtain ⟨Hpd, hHpd, hpd⟩ := chart_primary_dominance (n := n) (b := b) (C := C)
    (F.coefficient r) σ hcσ hbefore T.commonBound (max T.bufferBound T.polylogBound)
    T.geometry_error
  obtain ⟨X₀, -, hX₀⟩ := band_le_exp_div_pow (F.coefficient r σ) hcσ T.bufferBound
  obtain ⟨Y₁, -, hY₁⟩ := band_anchor_loss_small T.commonBound (F.coefficient r σ)
    (∑ l, |F.coefficient r l|) (∑ a, R.maximumJoinEpsilon a) hM hcσ hSc hEb m T.bufferBound
    T.polylogBound
  obtain ⟨Ue, hUe⟩ : ∃ U, ∀ u ≥ U, T.geometry_error.value u ≤ 1 / 10 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num)))
  have hKB0 : 0 ≤ ((R.taylorOrder : ℝ) + 2) * T.commonBound :=
    mul_nonneg (by positivity) hM.le
  have hKp : 0 < ((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1) := by positivity
  have hKpos : 0 ≤ 2 * Real.exp (1 + ((R.taylorOrder : ℝ) + 2) * T.commonBound) +
      Real.exp (1 + 2 * (((R.taylorOrder : ℝ) + 2) * T.commonBound) + 1) *
        (2 * ((∑ a, R.maximumJoinEpsilon a) + T.commonBound *
            (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1))) * T.commonBound +
          2 * T.commonBound ^ 3 *
            (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1)) + 16) := by
    have h1 : 0 ≤ 2 * ((∑ a, R.maximumJoinEpsilon a) + T.commonBound *
        (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1))) * T.commonBound :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [mul_pos hM hKp])) hM.le
    have h2 : 0 ≤ 2 * T.commonBound ^ 3 *
        (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_pos hM 3).le) hKp.le
    have h3 := Real.exp_pos (1 + ((R.taylorOrder : ℝ) + 2) * T.commonBound)
    have h4 := Real.exp_pos (1 + 2 * (((R.taylorOrder : ℝ) + 2) * T.commonBound) + 1)
    have h5 := mul_nonneg h4.le (by linarith : (0 : ℝ) ≤ 2 * ((∑ a, R.maximumJoinEpsilon a) +
      T.commonBound * (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1))) *
        T.commonBound + 2 * T.commonBound ^ 3 *
          (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1)) + 16)
    linarith
  refine ⟨2 * Real.exp (1 + ((R.taylorOrder : ℝ) + 2) * T.commonBound) +
      Real.exp (1 + 2 * (((R.taylorOrder : ℝ) + 2) * T.commonBound) + 1) *
        (2 * ((∑ a, R.maximumJoinEpsilon a) + T.commonBound *
            (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1))) * T.commonBound +
          2 * T.commonBound ^ 3 *
            (((T.polylogBound + 1).factorial : ℝ) * 2 ^ (T.polylogBound + 1)) + 16),
    hKpos,
    ⟨Hpd.comparisons ++ ((RateExpression.logarithm ⟨m - 1, by omega⟩,
      max (max X₀ Y₁) (max (T.commonBound ^ 2 + 1) (Real.exp Ue))) :: allGapComparisons m 1)⟩,
    ?_, ?_⟩
  · intro e he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · rcases hHpd e he with ⟨a, ha⟩ | ⟨a, b', hab, ha⟩
      · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons a
        exact ⟨t, ht, ha.trans hte.symm⟩
      · obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
        exact ⟨t, ht, ha.trans hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons ⟨m - 1, by omega⟩
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b' hab
      exact ⟨t, ht, hte.symm⟩
  intro H hH _ i sign z hz hready l hjl
  have hHpd' : ∀ e ∈ Hpd.comparisons, e ∈ H.comparisons := fun e he =>
    hH e (List.mem_append_left _ he)
  have hYm : (RateExpression.logarithm (⟨m - 1, by omega⟩ : Fin m),
      max (max X₀ Y₁) (max (T.commonBound ^ 2 + 1) (Real.exp Ue))) ∈ H.comparisons :=
    hH _ (List.mem_append_right _ (List.mem_cons_self))
  have hgapH : ∀ e ∈ allGapComparisons m 1, e ∈ H.comparisons := fun e he =>
    hH e (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hu : (T.test i).geometry.commonStart < z.re := by
    have := hz.1; rwa [(T.test i).geometry.common_start] at this
  obtain ⟨hYu, hgap, hLu⟩ := band_ready_facts (T.test i).geometry _ hm hYm hgapH hu hready
  have hreadyPd : Hpd.Ready (T.test i).path z.re := fun e he => hready e (hHpd' e he)
  have he : (T.test i).geometry.error.value z.re ≤ 1 / 10 := by
    have hUez : Ue ≤ z.re := by
      have : Real.exp Ue ≤ Real.exp z.re :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hYu
      exact Real.exp_le_exp.mp this
    exact (T.geometry_error_bound i z.re ((T.test i).cut_le_re_of_mem_room hz)).trans (hUe z.re hUez)
  have hsw : 2 + 4 * ∑ l, |if l = σ then 0 else F.coefficient r l / F.coefficient r σ| ≤
      (T.test i).geometry.sideWeight := by
    have h := hside i r hrdep
    have hσeq : (⟨flagFirstIndex (F.coefficient r),
        flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hrdep).1⟩ : Fin m) = σ :=
      Fin.ext hfirst
    rw [hσeq] at h
    exact h
  have hpdz := hpd E (T.test i).errorFromStart (hrooms i) hsw (T.geometry_bound i)
    ((T.buffer_bound i).trans (le_max_left _ _)) ((T.polylog_bound i).trans (le_max_right _ _))
    (T.errorFromStart_error_le i) sign j z hjσ hz hreadyPd
  exact band_point E (T.test i) (hrooms i) hrj hrdep hjσ hcσ hbefore hM
    (fun a => ((T.test i).join_epsilon_guard a).trans
      (Finset.single_le_sum (fun a _ => (R.maximumJoinEpsilon_positive a).le)
        (Finset.mem_univ a)))
    hKB0 (T.geometry_bound i) (T.buffer_bound i) (T.polylog_bound i)
    (fun a w hw hv => (band_background_bounds T i sign a r hw ((T.test i).cut_le_re_of_mem_room hw) hv).1) hX₀ hY₁
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _)) hz
    (fun w hw hv => (band_background_bounds T i sign j r hw ((T.test i).cut_le_re_of_mem_room hw) hv).2) hpdz he hYu hgap hLu hjl

/-- Source dominance for the scales from the band on.

Proof (`σ := flagFirstIndex (F.coefficient r) ≥ j`, `L := referenceLog`, `Λ := rate` at `u = z.re`,
`Z_l := flagScales E (input z) l = (det sign j).scale l z = e^{f_l}`, `U := |Z_r| = e^{Re f_r}`,
`Re f_r = Re ∑ c_l Z_l + Re B_r` with bounded background `B_r`).
* Case A, `L_j ≤ Q := (c_σ/4) e^{L_σ}/(1 + L_σ)^{b+1}` (this covers `σ = j`): by
  `chart_primary_dominance` and `retained_buffer`, `Re f_r ≥ 2Q - C ≥ L_j + u + 1 - C`, while
  `|Re Z_l| + log⁺|Z_l| ≤ 2 e^{L_j + 1}` for `l ≥ j`.
* Case B, `L_j > Q`: anchor at the good point of room `r` on the vertical line through `z`, where
  `angular_real` for node `r` gives `Re f_r ≥ L_r - e`. Between consecutive good points the rooms
  `r + 1, …, j` are thin: on room `a` the own phase lies in `[π/2 - 2 (ε_{a-1} + Λ_{a-1} - Λ_a)/Λ_{a-1},
  π/2)` (`good_equation`, `good_phase`, `angular_gap`, `angular_imaginary`, `collar_width_quarter`
  at the good point of `a - 1`; `retained_buffer` keeps it below `π/2`), and it rises at rate
  `≥ (1 - e) Λ_a` (`angular_speed`). Along these heights `∑ c_l Re Z_l` varies by at most
  `(∑ |c_l|) e^{L_σ + e} (1 + 2e) Λ_σ` per unit height (`angular_speed`, `vertical_real_speed`), so
  in total by at most `1/2 + (L_r - L_j)/2` (`real_rate_bounds`, `real_gap_bounds`; `Λ_j ≥ L_j/C`
  is exponentially large against `Λ_σ`). Hence `U ≥ exp ((L_r + L_j)/2 - C)`. On room `j` the real
  part `Re Z_l = e^{Re f_l} cos φ_l ≥ 0` has `cos φ_l ≤ π/2 - φ_l`, bounded by the phase window
  and the gap phase `≤ |Im z| (Λ_j - Λ_l)(1 + e)`; the factors `e^{-(L_r - L_j)/2}` and
  `e^{-(L_j - L_l)}` absorb the rate gaps, which are polylogarithmic in the logarithm gaps.
  So `|Re Z_l| + log⁺|Z_l| ≤ C e^{-u} U`.
All constants are uniform through `geometry_bound`, `geometry_error_bound`, `buffer_bound`,
`polylog_bound`, `background_bound`, `join_epsilon_guard`, `hside`; `ψ u := K e^{-u}`.
Source: `06-additive.tex:1458–1495`; `02-flags.tex:352–407,581–727`. -/
theorem chart_sourceDominance_band {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hside : ∀ i (u : Fin m) (hu : u ∉ Set.range F.freeNode),
      dominanceSideWeight (F.coefficient u)
        ⟨flagFirstIndex (F.coefficient u),
          flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩ ≤
        (T.test i).geometry.sideWeight) :
    ∃ ψ : VanishingModulus, ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i sign (j r : Fin m), r ∈ cutoffNodes F j → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        ∀ l : Fin m, j ≤ l →
          |(flagScales E ((T.test i).input z) l).re| +
              logPlusNorm (flagScales E ((T.test i).input z) l) ≤
            ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  choose K hK H₀ hH₀ hmain using fun p : Fin m × Fin m => band_main E T hrooms hside p.1 p.2
  have hKs : 0 ≤ ∑ p, K p := Finset.sum_nonneg fun p _ => hK p
  refine ⟨⟨fun u => (∑ p, K p) * Real.exp (-u), fun u => mul_nonneg hKs (Real.exp_pos _).le, ?_⟩,
    ⟨(List.finRange m).flatMap fun j => (List.finRange m).flatMap fun r => (H₀ (j, r)).comparisons⟩,
    ?_, ?_⟩
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∑ p, K p))
  · intro e he
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at he
    obtain ⟨j, r, he⟩ := he
    exact hH₀ (j, r) e he
  intro H hH i sign j r hr z hz hready l hjl
  have hsub : ∀ e ∈ (H₀ (j, r)).comparisons, e ∈ H.comparisons := by
    intro e he
    apply hH
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨j, r, he⟩
  refine (hmain (j, r) H hsub hr i sign z hz hready l hjl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  show K (j, r) * Real.exp (-z.re) ≤ (∑ p, K p) * Real.exp (-z.re)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ _)

end Hilbert16.AdditiveA
