import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Jets of a gap at the real ray

A smooth function whose derivative of some order is bounded by a positive power of the height above a point has that
derivative zero at the point. Two determinations which agree on the real line near a point and whose vertical gap
has first derivative zero there have the same derivative at the point.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,675–687,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

/-- A derivative of a smooth function which is bounded by a positive power of the height above a point is zero at the
point. -/
theorem iteratedDeriv_zero_of_small {f : ℝ → ℂ} {U : Set ℝ} (openU : IsOpen U) (zero : (0 : ℝ) ∈ U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U) (r : ℕ) {C : ℝ} {e : ℕ} (e0 : 0 < e)
    (bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖iteratedDeriv r f t‖ ≤ C * t ^ e) : iteratedDeriv r f 0 = 0 := by
  have cont : ContinuousOn (iteratedDeriv r f) U := by
    have h := smooth.continuousOn_iteratedDerivWithin (m := r) (by exact_mod_cast le_top) openU.uniqueDiffOn
    exact h.congr fun x hx => (iteratedDerivWithin_of_isOpen openU hx).symm
  have at0 : ContinuousAt (iteratedDeriv r f) 0 := cont.continuousAt (openU.mem_nhds zero)
  have lim1 : Tendsto (iteratedDeriv r f) (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv r f 0)) :=
    at0.tendsto.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun t : ℝ => C * t ^ e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => C * t ^ e) (𝓝 0) (𝓝 (C * 0 ^ e)) :=
      (continuous_const.mul (continuous_pow e)).tendsto 0
    rw [zero_pow e0.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (iteratedDeriv r f) (𝓝[>] (0 : ℝ)) (𝓝 0) := squeeze_zero_norm' bound small
  exact tendsto_nhds_unique lim1 lim2

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical gap of two determinations is smooth on the heights where the first is defined, when the second is
defined on the whole plane. -/
theorem backgroundGap_contDiffOn (S D₀ : BandDetermination P) (whole : D₀.domain = univ) (u : ℝ) (i : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (backgroundGap S D₀ u i) {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ S.domain} := by
  intro w hw
  have hS := vertical_contDiffAt S hw i
  have hD := vertical_contDiffAt D₀ (show (u : ℂ) + Complex.I * (w : ℂ) ∈ D₀.domain by rw [whole]; exact mem_univ _) i
  exact (hS.sub hD).contDiffWithinAt

theorem backgroundGap_openHeights (S : BandDetermination P) (u : ℝ) :
    IsOpen {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ S.domain} :=
  S.domain_open.preimage (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))

/-- Two determinations which agree on the real line near a point, and whose vertical gap has first derivative zero
there, have the same derivative at the point. -/
theorem fderiv_eq_of_axis (S D₀ : BandDetermination P) {u : ℝ} (hS : (u : ℂ) ∈ S.domain)
    (hD : (u : ℂ) ∈ D₀.domain) (i : Fin m)
    (real : ∀ᶠ t : ℝ in 𝓝 u, S.background ((t : ℝ) : ℂ) i = D₀.background ((t : ℝ) : ℂ) i)
    (vertical : iteratedDeriv 1 (backgroundGap S D₀ u i) 0 = 0) :
    fderiv ℝ (fun w => S.background w i) u = fderiv ℝ (fun w => D₀.background w i) u := by
  have smoothS : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => S.background w i) (u : ℂ) :=
    (contDiff_apply ℝ ℂ i).contDiffAt.comp _ (S.background_smooth.contDiffAt (S.domain_open.mem_nhds hS))
  have smoothD : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => D₀.background w i) (u : ℂ) :=
    (contDiff_apply ℝ ℂ i).contDiffAt.comp _ (D₀.background_smooth.contDiffAt (D₀.domain_open.mem_nhds hD))
  have diffS := smoothS.differentiableAt (by simp)
  have diffD := smoothD.differentiableAt (by simp)
  let φ : ℂ → ℂ := fun w => S.background w i - D₀.background w i
  have hφ : HasFDerivAt φ (fderiv ℝ (fun w => S.background w i) u - fderiv ℝ (fun w => D₀.background w i) u) u :=
    diffS.hasFDerivAt.sub diffD.hasFDerivAt
  set L := fderiv ℝ (fun w => S.background w i) u - fderiv ℝ (fun w => D₀.background w i) u with hL
  -- along the real line
  have hreal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have realLine : HasDerivAt (fun t : ℝ => φ (t : ℂ)) (L 1) u :=
    HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun t : ℝ => (t : ℂ)) u hφ hreal
  have realZero : HasDerivAt (fun t : ℝ => φ (t : ℂ)) 0 u := by
    refine (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [real] with t ht
    simp [φ, ht]
  have one : L 1 = 0 := realLine.unique realZero
  -- along the vertical line
  have line : HasDerivAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) Complex.I 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I).const_add (u : ℂ)
    simpa using h
  have verticalLine : HasDerivAt (fun w : ℝ => φ ((u : ℂ) + Complex.I * (w : ℂ))) (L Complex.I) 0 := by
    have hφ' : HasFDerivAt φ L ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using hφ
    exact HasFDerivAt.comp_hasDerivAt (l := φ) (f := fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) (0 : ℝ) hφ' line
  have gapEq : (fun w : ℝ => φ ((u : ℂ) + Complex.I * (w : ℂ))) = backgroundGap S D₀ u i := rfl
  have derivZero : deriv (backgroundGap S D₀ u i) 0 = 0 := by
    simpa [iteratedDeriv_one] using vertical
  have I0 : L Complex.I = 0 := by
    have h := verticalLine.deriv
    rw [gapEq, derivZero] at h
    exact h.symm
  have zeroMap : L = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, one, I0]
    simp
  rw [hL] at zeroMap
  exact sub_eq_zero.mp zeroMap

end Hilbert16.CleanRoom
