import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AxisGaps
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
import Hilbert16.FlagPaths.DerivBounds
/-! # Controlled backgrounds from vertical Taylor bounds off the real ray

A determination whose vertical jets follow the Taylor polynomial of a high order of a reference at the points of an
open region off the real ray, by a power of the height, is a controlled background on the region at every lower
order: on the real ray the jets agree by continuity, and the Taylor polynomials of the two orders differ by the
higher jets of the reference.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

/-- Two functions whose derivatives of one order are close by a positive power of the distance to a point, off the
point, have equal derivatives at the point, when both are smooth there. -/
theorem iteratedDeriv_eq_of_small {f p : ℝ → ℂ} {U : Set ℝ} (openU : IsOpen U) (zero : (0 : ℝ) ∈ U)
    (smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U) (smoothp : ContDiff ℝ (⊤ : ℕ∞) p) (r : ℕ) {C : ℝ} {e : ℕ} (e0 : 0 < e)
    (bound : ∀ v ∈ U, v ≠ 0 → ‖iteratedDeriv r f v - iteratedDeriv r p v‖ ≤ C * |v| ^ e) :
    iteratedDeriv r f 0 = iteratedDeriv r p 0 := by
  have contF : ContinuousOn (iteratedDeriv r f) U := by
    have h := smooth.continuousOn_iteratedDerivWithin (m := r) (by exact_mod_cast le_top) openU.uniqueDiffOn
    exact h.congr fun x hx => (iteratedDerivWithin_of_isOpen openU hx).symm
  have contP : Continuous (iteratedDeriv r p) := smoothp.continuous_iteratedDeriv r (by exact_mod_cast le_top)
  have cont : ContinuousAt (fun v => iteratedDeriv r f v - iteratedDeriv r p v) 0 :=
    (contF.continuousAt (openU.mem_nhds zero)).sub contP.continuousAt
  have lim1 : Tendsto (fun v => iteratedDeriv r f v - iteratedDeriv r p v) (𝓝[≠] (0 : ℝ))
      (𝓝 (iteratedDeriv r f 0 - iteratedDeriv r p 0)) := cont.tendsto.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun t : ℝ => C * |t| ^ e) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => C * |t| ^ e) (𝓝 0) (𝓝 (C * |(0 : ℝ)| ^ e)) :=
      (continuous_const.mul (continuous_abs.pow e)).tendsto 0
    rw [abs_zero, zero_pow e0.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ v in 𝓝[≠] (0 : ℝ), ‖iteratedDeriv r f v - iteratedDeriv r p v‖ ≤ C * |v| ^ e := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (openU.mem_nhds zero), self_mem_nhdsWithin] with v hv hne
    exact bound v hv hne
  have lim2 := squeeze_zero_norm' near small
  exact sub_eq_zero.mp (tendsto_nhds_unique lim1 lim2)

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A controlled background of one node of a determination on an open region of its domain, from vertical Taylor
bounds of a higher order off the real ray. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–77,927–1004`. -/
theorem exists_controlOfBounds (S : BandDetermination P) (l : Fin m) {U : Set ℂ} (openU : IsOpen U)
    (sub : U ⊆ S.domain) (g : ℝ → ℂ) (smoothG : ContDiff ℝ (⊤ : ℕ∞) g) {N T : ℕ} (order : N ≤ T) {C M : ℝ}
    (C0 : 0 ≤ C) (M0 : 0 ≤ M) (unit : ∀ z ∈ U, |z.im| ≤ 1)
    (jets : ∀ u : ℝ, (∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ U) → ∀ e ≤ T + 1, ‖realJet e g u‖ ≤ M)
    (close : ∀ u v : ℝ, (u : ℂ) + Complex.I * v ∈ U → v ≠ 0 → ∀ p ≤ N,
      ‖realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * w) l) v - realJet p (realTaylor T g u) v‖ ≤
        C * |v| ^ (T + 1 - p)) :
    ∃ B : ControlledBackground N, B.domain = U ∧ B.value = (fun z => S.background z l) ∧ B.reference = g ∧
      B.constant = C + ((T - N : ℕ) : ℝ) * M + M + 1 := by
  classical
  -- the vertical lines of the region
  have heights (u : ℝ) : IsOpen {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ U} :=
    openU.preimage (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
  have vertical (u : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ => S.background ((u : ℂ) + Complex.I * (w : ℂ)) l)
      {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ U} := fun w hw =>
    (vertical_contDiffAt S (sub hw) l).contDiffWithinAt
  -- the comparison at the higher order, also on the real ray
  have closeAll : ∀ u v : ℝ, (u : ℂ) + Complex.I * v ∈ U → ∀ p ≤ N,
      ‖realJet p (fun w : ℝ => S.background ((u : ℂ) + Complex.I * w) l) v - realJet p (realTaylor T g u) v‖ ≤
        C * |v| ^ (T + 1 - p) := by
    intro u v hv p hp
    by_cases h : v = 0
    · subst h
      have zero : (0 : ℝ) ∈ {w : ℝ | (u : ℂ) + Complex.I * (w : ℂ) ∈ U} := hv
      have eq := iteratedDeriv_eq_of_small (heights u) zero (vertical u) (realTaylor_contDiff T g u) p
        (C := C) (e := T + 1 - p) (by omega) (fun w hw hne => by
          have b := close u w hw hne p hp
          rwa [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv] at b)
      rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, eq, sub_self,
        norm_zero]
      exact mul_nonneg C0 (pow_nonneg (abs_nonneg _) _)
    · exact close u v hv h p hp
  have constPos : 0 < C + ((T - N : ℕ) : ℝ) * M + M + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (T - N)) M0
    linarith
  refine ⟨{
    domain := U
    domain_open := openU
    reference := g
    value := fun z => S.background z l
    smooth := ((contDiffOn_pi.mp (S.background_smooth.mono sub)) l).of_le (by exact_mod_cast le_top)
    reference_smooth := smoothG.of_le (by exact_mod_cast le_top)
    constant := C + ((T - N : ℕ) : ℝ) * M + M + 1
    constant_positive := constPos
    comparison := fun a ha u v hv => ?_
    real_jet_bound := fun a ha u hu => ?_ }, rfl, rfl, rfl, rfl⟩
  · have hz : |v| ≤ 1 := by
      have h := unit _ hv
      simpa using h
    have first := closeAll u v hv a ha
    have second := realJet_realTaylor_gap g u (v := v) (C := M) ha order hz M0
      (fun e _ high => jets u ⟨v, hv⟩ e (by omega))
    have powLe : |v| ^ (T + 1 - a) ≤ |v| ^ (N + 1 - a) := pow_le_pow_of_le_one (abs_nonneg _) hz (by omega)
    have pow0 : 0 ≤ |v| ^ (N + 1 - a) := pow_nonneg (abs_nonneg _) _
    have via : ∀ x y w : ℂ, x - w = (x - y) + (y - w) := fun x y w => by ring
    rw [via _ (realJet a (realTaylor T g u) v)]
    calc _ ≤ C * |v| ^ (T + 1 - a) + ((T - N : ℕ) : ℝ) * M * |v| ^ (N + 1 - a) :=
          (norm_add_le _ _).trans (add_le_add first second)
      _ ≤ C * |v| ^ (N + 1 - a) + ((T - N : ℕ) : ℝ) * M * |v| ^ (N + 1 - a) :=
          add_le_add (mul_le_mul_of_nonneg_left powLe C0) le_rfl
      _ ≤ (C + ((T - N : ℕ) : ℝ) * M + M + 1) * |v| ^ (N + 1 - a) := by
          have : 0 ≤ (M + 1) * |v| ^ (N + 1 - a) := mul_nonneg (by linarith) pow0
          nlinarith
  · obtain ⟨v, hv⟩ := hu
    have h := jets u ⟨v, hv⟩ a (by omega)
    have : M ≤ C + ((T - N : ℕ) : ℝ) * M + M + 1 := by
      have : 0 ≤ ((T - N : ℕ) : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) M0
      linarith
    exact h.trans this

end Hilbert16.CleanRoom
