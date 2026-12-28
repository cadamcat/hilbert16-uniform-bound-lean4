import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

variable (T : Setup H)

/-- The own real part on the good contour. -/
theorem good_lower (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.ε j * P.joinCost j u / T.Cg ≤
      ((D σ j).scale j (atHeight σ u (T.good σ j u))).re := by
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  rw [scale_re_eq]
  have hc : Real.cos (th (D σ j) σ j u (T.good σ j u)) = T.ε j / P.rate j u := by
    have := (T.lroot_spec σ j 0 hu).2.2
    unfold good; rw [this, Real.cos_arccos (by linarith [T.level_pos hu j 0])
      (by linarith [T.level_le hu j 0])]; rfl
  rw [hc, FreePath.joinCost, FreePath.scale]
  have hρ := (rl_bounds hR T.hw σ (le_refl j) hta).1
  have hexp : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hCg := T.Cg_ge.1
  have hε := T.ε_pos j
  calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) / T.Cg
      ≤ Real.exp (P.referenceLog j u) * (49 / 50) * (T.ε j / P.rate j u) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) := by positivity
        calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u)
            = Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * 1 := by ring
          _ ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * ((49 / 50) * T.Cg) :=
              mul_le_mul_of_nonneg_left (by nlinarith) this
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)

/-- The later real parts on the good contour. -/
theorem good_later (σ : Bool) {j i : Fin m} (hji : j < i) {u : ℝ} (hu : T.S0 < u) :
    let comparison := P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u
    comparison / T.Cg ≤ ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ∧
      ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ≤ T.Cg * comparison := by
  intro comparison
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  have hr := in_range hR T.hw hta
  have hg0 := (T.lroot_spec σ j 0 hu).1
  have hgl := good_later_cos (T.err_le hu) (T.level_pos hu j 0).le
    (by linarith [T.level_le hu j 0]) (T.lroot_spec σ j 0 hu).2.2 hg0.le
    (T.lroot_spec σ j 0 hu).2.1.le hΛ (hR.rate_pos' i).le (hR.rate_le hji.le)
    (th_close H σ (le_refl j) hR.start_lt hr) (th_close H σ hji.le hR.start_lt hr)
    (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  have hlev : T.level j 0 u + (P.rate j u - P.rate i u) / P.rate j u =
      (T.ε j + P.rate j u - P.rate i u) / P.rate j u := by
    simp only [level]; field_simp; ring
  rw [hlev] at hgl
  set a := (T.ε j + P.rate j u - P.rate i u) / P.rate j u with ha
  have ha0 : 0 ≤ a := by
    rw [ha]; apply div_nonneg _ hΛ.le; have := T.ε_pos j; have := hR.rate_le hji.le; linarith
  have hcomp : comparison = Real.exp (P.referenceLog i u) * a := by
    simp only [comparison, FreePath.scale, ha]; ring
  rw [hcomp, scale_re_eq]
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR T.hw σ hji.le hta
  have hE := Real.exp_pos (P.referenceLog i u)
  have hlo : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ i u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog i u) * (49 / 50)
        ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) hE.le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ1
  have hhi : Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
          Real.exp_le_exp.2 hρ2
      _ = Real.exp (P.referenceLog i u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) hE.le
  have hCg := T.Cg_ge.1
  have hc1 := hgl.1
  have hc2 := hgl.2
  have hcos0 : 0 ≤ Real.cos (th (D σ j) σ i u (T.good σ j u)) := le_trans (by positivity) hc1
  constructor
  · calc Real.exp (P.referenceLog i u) * a / T.Cg ≤
          Real.exp (P.referenceLog i u) * (49 / 50) * (1 / 2 * a) := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul hlo hc1 (by positivity) (Real.exp_pos _).le
  · calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) * Real.cos (th (D σ j) σ i u (T.good σ j u))
        ≤ Real.exp (P.referenceLog i u) * (51 / 50) * (4 * a) :=
          mul_le_mul hhi hc2 hcos0 (by positivity)
      _ ≤ T.Cg * (Real.exp (P.referenceLog i u) * a) := by
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith

end Setup

end Hilbert16.PackageProofs.RetainedContours
