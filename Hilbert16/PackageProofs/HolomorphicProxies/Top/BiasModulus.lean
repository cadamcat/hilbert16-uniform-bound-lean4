import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.VanishingMajorant
/-! Common absolute bounds for holomorphic inward biases.
Source: 03-separation.tex:413–433,1376–1379. -/

noncomputable section
namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Uniform right decay admits a real vanishing bound on every sufficiently
late vertical fiber. No regularity of the real bound is required. -/
theorem exists_vertical_decay_modulus {h : ℂ → ℂ}
    (hlimit : Tendsto h (comap Complex.re atTop) (𝓝 0)) :
    ∃ (error : VanishingModulus) (U : ℝ),
      ∀ z : ℂ, U ≤ z.re → ‖h z‖ ≤ error.value z.re ∧ ‖h z‖ ≤ 1 := by
  classical
  have hnorm : Tendsto (fun z => ‖h z‖) (comap Complex.re atTop) (𝓝 0) := by
    simpa only [norm_zero] using hlimit.norm
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_comap.mp
    (hnorm.eventually (gt_mem_nhds zero_lt_one)))
  let values (u : ℝ) : Set ℝ := {x | ∃ z : ℂ, z.re = u ∧ ‖h z‖ = x}
  have hnonempty (u : ℝ) : (values u).Nonempty :=
    ⟨‖h (u : ℂ)‖, (u : ℂ), rfl, rfl⟩
  have hbounded {u : ℝ} (hu : U ≤ u) : BddAbove (values u) := by
    refine ⟨1, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    exact (hU u hu z hz).le
  let δ (u : ℝ) : ℝ := if U ≤ u then sSup (values u) else 0
  have hnonnegative (u : ℝ) : 0 ≤ δ u := by
    dsimp only [δ]
    split_ifs with hu
    · exact (norm_nonneg (h (u : ℂ))).trans
        (le_csSup (hbounded hu) ⟨(u : ℂ), rfl, rfl⟩)
    · exact le_rfl
  have hδlimit : Tendsto δ atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun u => ha.trans_le (hnonnegative u))
    · intro ε hε
      obtain ⟨V, hV⟩ := eventually_atTop.mp (eventually_comap.mp
        (hnorm.eventually (gt_mem_nhds (half_pos hε))))
      filter_upwards [eventually_ge_atTop (max U V)] with u hu
      have hUu := (le_max_left _ _).trans hu
      have hVu := (le_max_right _ _).trans hu
      have hsup : sSup (values u) ≤ ε / 2 := by
        apply csSup_le (hnonempty u)
        rintro x ⟨z, hz, rfl⟩
        exact (hV u hVu z hz).le
      dsimp only [δ]
      rw [ite_eq_left hUu]
      exact hsup.trans_lt (half_lt_self hε)
  refine ⟨⟨δ, hnonnegative, hδlimit⟩, U, ?_⟩
  intro z hz
  refine ⟨?_, (hU z.re hz z rfl).le⟩
  change ‖h z‖ ≤ δ z.re
  dsimp only [δ]
  rw [ite_eq_left hz]
  exact le_csSup (hbounded hz) ⟨z, rfl, rfl⟩

/-- A strictly positive vanishing target leaves room to move an approximate
side inward, including when the original geometric error vanishes. -/
def sideBiasTarget (error : VanishingModulus) : VanishingModulus where
  value := fun u => 4 * (error.value u + Real.exp (-u))
  nonnegative := fun u => mul_nonneg (by norm_num)
    (add_nonneg (error.nonnegative u) (Real.exp_pos _).le)
  tends_zero := by
    simpa only [add_zero, mul_zero] using
      (error.tends_zero.add Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 4

/-- One holomorphic bias dominates a common side error, has a common
absolute vanishing bound, and stays in a positive-real sector on the unit
strip. The choices precede all individual functions and working domains. -/
theorem exists_common_inward_bias (target : VanishingModulus) :
    ∃ (bias : ℂ → ℂ) (error : VanishingModulus) (U : ℝ), 0 ≤ U ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      ∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1 ∧ ‖bias z‖ ≤ error.value z.re ∧
        (|z.im| ≤ 1 → (sideBiasTarget target).value z.re ≤ (bias z).re ∧
          ‖bias z‖ ≤ 2 * (bias z).re) := by
  obtain ⟨bias, V, hV, hanalytic, hlimit, _, hsector, hmajorant⟩ :=
    exists_holomorphic_vanishing_strip_sector_majorant (sideBiasTarget target)
  obtain ⟨error, W, hbound⟩ := exists_vertical_decay_modulus hlimit
  let U := max V W
  have hU : 0 ≤ U := hV.trans (le_max_left _ _)
  refine ⟨bias, error, U, hU, hanalytic, hlimit, ?_⟩
  intro z hz
  have hW := hbound z ((le_max_right V W).trans hz)
  refine ⟨hW.2, hW.1, ?_⟩
  intro him
  exact ⟨hmajorant z ((le_max_left V W).trans hz) him,
    hsector z (hU.trans hz) him⟩

end Hilbert16.PackageProofs.HolomorphicProxies
