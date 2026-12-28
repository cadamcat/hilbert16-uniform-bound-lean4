import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.MonoRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Level curves of the band phases

On each signed vertical line the phase of the own band logarithm is strictly
increasing, with speed close to the rate. A continuous target level below
`π/2` is therefore attained at a unique height in `(0, 2/Λ)`, which moves
continuously with the real part.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

theorem rate_continuous (P : FreePath F) (i : Fin m) : Continuous (P.rate i) :=
  ContDiff.continuous_deriv (P.referenceLog_smooth i) (by simp)

theorem rate_pos (H : PathEstimates P D N width start) (i : Fin m) {u : ℝ} (hu : start < u) :
    0 < P.rate i u :=
  (H.positive i u hu).2

theorem th_zero (H : PathEstimates P D N width start) (hw : 0 < width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {u : ℝ} (hu : start < u) : th (D σ j) σ i u 0 = 0 := by
  have hs : |(0 : ℝ)| < width / P.rate j u := by
    rw [abs_zero]; exact div_pos hw (rate_pos H j hu)
  have h := th_close H σ hji hu hs
  simp only [zero_mul, abs_zero, mul_zero, sub_zero] at h
  exact abs_nonpos_iff.mp h

/-- The phases are strictly increasing across the broad angular range. -/
theorem th_strictMonoOn (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m}
    (hji : j ≤ i) {u : ℝ} (hu : start < u) (he : H.error.value u < 1) :
    StrictMonoOn (th (D σ j) σ i u)
      (Ioo (-(width / P.rate j u)) (width / P.rate j u)) := by
  have hmem : ∀ t ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u),
      |t| < width / P.rate j u := fun t ht => abs_lt.2 ht
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    obtain ⟨d, hd, _⟩ := th_speed H σ hji hu (hmem t ht)
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    obtain ⟨d, hd, hb⟩ := th_speed H σ hji hu (hmem t ht)
    rw [hd.deriv]
    have hΛ := rate_pos H i hu
    have h1 := (abs_le.1 hb).1
    nlinarith

/-- The phase bounds the height from both sides. -/
theorem height_le_of_th (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m}
    (hji : j ≤ i) {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) (hs0 : 0 ≤ s) :
    s * P.rate i u * (1 - H.error.value u) ≤ th (D σ j) σ i u s ∧
      th (D σ j) σ i u s ≤ s * P.rate i u * (1 + H.error.value u) := by
  have h := abs_le.1 (th_close H σ hji hu hs)
  rw [abs_of_nonneg hs0] at h
  constructor <;> nlinarith [h.1, h.2]

/-- A continuous phase level below `π/2` is reached on a continuous curve. -/
theorem phase_root (H : PathEstimates P D N width start) (hw : 4 ≤ width) (σ : Bool)
    (j : Fin m) {S0 : ℝ} (hS0 : start ≤ S0) (he : ∀ u, S0 < u → H.error.value u ≤ 1 / 10)
    {τ : ℝ → ℝ} (hτ : ContinuousOn τ (Ioi S0))
    (hτpos : ∀ u, S0 < u → 0 < τ u ∧ τ u ≤ Real.pi / 2) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi S0) ∧ ∀ u, S0 < u →
      0 < r u ∧ r u < 2 / P.rate j u ∧ th (D σ j) σ j u (r u) = τ u := by
  have hst : ∀ u, S0 < u → start < u := fun u hu => lt_of_le_of_lt hS0 hu
  have hΛ : ∀ u, S0 < u → 0 < P.rate j u := fun u hu => rate_pos H j (hst u hu)
  have hrange : ∀ u, S0 < u → ∀ t, 0 ≤ t → t ≤ 2 / P.rate j u → |t| < width / P.rate j u := by
    intro u hu t ht0 ht1
    rw [abs_of_nonneg ht0]
    exact lt_of_le_of_lt ht1 (div_lt_div_of_pos_right (by linarith) (hΛ u hu))
  obtain ⟨r, hr, hrc⟩ := continuous_root (S := S0) (lo := fun _ => 0)
    (hi := fun u => 2 / P.rate j u) (F := fun u t => th (D σ j) σ j u t - τ u)
    (fun u hu => div_pos two_pos (hΛ u hu))
    continuousOn_const
    (by
      apply ContinuousOn.div continuousOn_const (rate_continuous P j).continuousOn
      intro u hu; exact (hΛ u hu).ne')
    (by
      intro u t hu ht0 ht1
      have hmem := mem_det H σ j (hst u hu) (hrange u hu t ht0 ht1)
      have hτc : ContinuousAt τ u := hτ.continuousAt (isOpen_Ioi.mem_nhds hu)
      exact (th_continuousAt₂ (D σ j) σ j hmem).sub
        (hτc.comp continuousAt_fst))
    (by
      intro u hu
      have hmono := th_strictMonoOn H σ (le_refl j) (hst u hu)
        (lt_of_le_of_lt (he u hu) (by norm_num))
      intro a ha b hb hab
      have ha' : a ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
        abs_lt.1 (hrange u hu a ha.1 ha.2)
      have hb' : b ∈ Ioo (-(width / P.rate j u)) (width / P.rate j u) :=
        abs_lt.1 (hrange u hu b hb.1 hb.2)
      have := hmono ha' hb' hab
      simp only
      linarith)
    (by
      intro u hu
      left
      have h0 := th_zero H (by linarith) σ (le_refl j) (hst u hu)
      have hτu := hτpos u hu
      refine ⟨show th (D σ j) σ j u 0 - τ u < 0 by linarith, ?_⟩
      have hb := height_le_of_th H σ (le_refl j) (hst u hu)
        (hrange u hu _ (div_pos two_pos (hΛ u hu)).le le_rfl) (div_pos two_pos (hΛ u hu)).le
      have h2 : 2 / P.rate j u * P.rate j u = 2 := by field_simp [(hΛ u hu).ne']
      rw [h2] at hb
      have := he u hu
      have hpi : Real.pi / 2 < 9 / 5 := by linarith [Real.pi_lt_d2]
      show 0 < th (D σ j) σ j u (2 / P.rate j u) - τ u
      linarith [hb.1])
  exact ⟨r, hrc, fun u hu => ⟨(hr u hu).1.1, (hr u hu).1.2, by linarith [(hr u hu).2]⟩⟩

end Hilbert16.PackageProofs.RetainedContours
