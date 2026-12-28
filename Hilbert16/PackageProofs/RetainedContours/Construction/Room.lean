import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.MonoRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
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

/-- On the window between the levels `ε/(2Λ)` and the vertical zone, the phase is near
`π/2` from below. -/
theorem window_props (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) {t : ℝ}
    (ht : t ∈ Icc (T.lroot σ j 1 u) (T.lroot σ j 2 u)) :
    |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧ th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ T.ε j / (2 * P.rate j u) := by
  obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
  obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
  have ht0 : 0 ≤ t := le_trans h10.le ht.1
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_nonneg ht0]; exact le_trans ht.2 h21.le
  have hθ2 : th (D σ j) σ j u t ≤ Real.arccos (T.level j 2 u) := by
    rw [← h22]; exact (T.th_le_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 2 hu)).2 ht.2
  have hθ1 : Real.arccos (T.level j 1 u) ≤ th (D σ j) σ j u t := by
    rw [← h12]; exact (T.th_le_iff hu σ (le_refl j) (T.abs_lroot_le σ j 1 hu) hta).2 ht.1
  have hpi := T.arccos_level_le_pi_div_two hu j 2
  refine ⟨hta, ht0, by linarith, ?_⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (by linarith [Real.pi_pos]) hθ1
  rw [Real.cos_arccos (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])] at hc
  exact hc

/-- The side curve: the zero of the side barrier in the vertical window. -/
theorem exists_side (σ : Bool) (j : Fin m) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Ioi T.S0) ∧ ∀ u, T.S0 < u →
      T.lroot σ j 1 u < r u ∧ r u < T.lroot σ j 2 u ∧
        ((D σ j).barrier j T.w T.K (atHeight σ u (r u))).re = 0 := by
  obtain ⟨r, hr, hrc⟩ := continuous_root (S := T.S0) (lo := T.lroot σ j 1) (hi := T.lroot σ j 2)
    (F := fun u t => -((D σ j).barrier j T.w T.K (atHeight σ u t)).re)
    (fun u hu => T.lroot_lt σ j (by decide) hu) (T.lroot_cont σ j 1) (T.lroot_cont σ j 2)
    (by
      intro u t hu h1 h2
      have hw := T.window_props σ j hu ⟨h1, h2⟩
      have hmem := mem_det H σ j (T.start_lt hu) (in_range (T.reg hu) T.hw hw.1)
      exact (barrier_re_continuousAt₂ (D σ j) σ j T.w T.K hmem (T.slit_of_range hu σ j hw.1)).neg)
    (by
      intro u hu
      have hanti := barrier_strictAntiOn (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
        (T.ε_pos j).le σ j T.hK2 T.hK4 (fun t ht => T.window_props σ j hu ht)
      intro a ha b hb hab
      simp only
      linarith [hanti ha hb hab])
    (by
      intro u hu
      left
      have hR := T.reg hu
      obtain ⟨h10, h11, h12⟩ := T.lroot_spec σ j 1 hu
      obtain ⟨h20, h21, h22⟩ := T.lroot_spec σ j 2 hu
      constructor
      · have hcos : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u (T.lroot σ j 1 u)) := by
          rw [h12, Real.cos_arccos (by linarith [T.level_pos hu j 1])
            (by linarith [T.level_le hu j 1])]
          simp [level]
        have := barrier_re_pos hR T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2 T.hεmin σ j T.hK2
          (T.abs_lroot_le σ j 1 hu) hcos
        beta_reduce; linarith
      · have hcos : Real.cos (th (D σ j) σ j u (T.lroot σ j 2 u)) ≤
            1 / (32 * P.referenceLog j u ^ (T.K + 1)) := by
          rw [h22, Real.cos_arccos (by linarith [T.level_pos hu j 2])
            (by linarith [T.level_le hu j 2])]
          simp [level]
        have hθ : th (D σ j) σ j u (T.lroot σ j 2 u) ≤ Real.pi / 2 := by
          rw [h22]; exact (T.arccos_level_le_pi_div_two hu j 2).le
        have := barrier_re_neg hR T.hw σ j T.hK2 T.hK4 (by linarith [T.hwt])
          (T.abs_lroot_le σ j 2 hu) h20.le hθ hcos
        beta_reduce; linarith)
  exact ⟨r, hrc, fun u hu => ⟨(hr u hu).1.1, (hr u hu).1.2, by linarith [(hr u hu).2]⟩⟩

end Setup

end Hilbert16.PackageProofs.RetainedContours
