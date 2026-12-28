import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExponentUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.ExponentialRemainderOrder
import Hilbert16.ExponentialMonomial.Pending.MixedExponentialRemainderWord
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
/-! # A uniform Taylor order for the actual positive exponential -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- A sufficiently high analytic Taylor polynomial approximates the actual
positive exponential to any prescribed decay rate, in every matching room. -/
theorem positiveRoomMultiplier_taylor_uniformOrder
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m)
    (τ : TaylorTerm m j.val) :
    let r := Q.derivatives.sup List.length
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (M : ℝ) (N0 : ℕ), ∃ (N : ℕ) (D : ℝ), N0 ≤ N ∧ r ≤ N ∧ 1 ≤ D ∧
        ∀ (hnext : j.val + 1 < m) (idx : ι) (z : ℂ),
          z ∈ ((A.test idx).geometry.room sign j).fringe →
          B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
          ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j →
            (A.test idx).input z ∈ s.domain →
          ∀ (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩),
            S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ → (A.test idx).input z ∈ S.domain →
          ∀ word ∈ Q.derivatives,
          SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S x) -
            exponentialTaylor N (positiveRoomExponent hnext τ s S x)) ((A.test idx).input z) word
            (D * Real.exp (-M * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  intro r
  obtain ⟨H, Av, Dj, hAv, hDj, hH, hbounds⟩ :=
    positiveRoomExponent_fringe_value_jets A E B sign j τ 1 (by norm_num)
  refine ⟨H, hH, ?_⟩
  intro M N0
  have hsigma : 0 < B.fringePrecision / 2 := by have := B.fringePrecision_positive; positivity
  obtain ⟨N, hN0, hrN, horder⟩ := exponentialRemainderOrder_exists
    (B.fringePrecision / 2) 1 M hsigma (by norm_num) r N0
  let D := (r.factorial : ℝ) * Dj ^ r * (max 1 Av) ^ N * Real.exp Av
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) (one_le_pow₀ hDj))
      (one_le_pow₀ (le_max_left _ _))) (Real.one_le_exp hAv)
  refine ⟨N, D, hN0, hrN, hD, ?_⟩
  intro hnext idx z hz hb hr s hs hxs S hS hxS word hw v hv
  let u := (((A.test idx).geometry.determination sign j).scale j z).re
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx sign j hz
  obtain ⟨hvalue, hjets⟩ := hbounds hnext idx z hz hb hr s hs hxs S hS hxS
  have hvR : v.length ≤ r := (List.Sublist.length_le hv).trans (Finset.le_sup hw)
  have hTaylor := independentJet_exp_sub_taylor_separate_bounds
    (s.domain_open.inter S.domain_open) (positiveRoomExponent_smooth hnext τ s S) v N
    ⟨hxs, hxS⟩ Av Dj (B.fringePrecision / 2) 1 u hAv hDj hsigma.le (by norm_num) hu
    (hvR.trans hrN) hvalue (fun w hwv => by
      simpa only [one_mul] using (hjets word hw) w (hwv.trans hv))
  have hcoef : (v.length.factorial : ℝ) * Dj ^ v.length ≤ (r.factorial : ℝ) * Dj ^ r :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hvR)
      (pow_le_pow_right₀ hDj hvR) (by positivity) (by positivity)
  have hdecay : Real.exp (-(((N - v.length : ℕ) : ℝ) * (B.fringePrecision / 2) -
      (v.length : ℝ) * 1) * u) ≤ Real.exp (-M * u) := by
    apply Real.exp_le_exp.mpr
    have hpay := mul_le_mul_of_nonneg_right (horder v.length hvR) hu
    nlinarith
  calc
    _ ≤ (v.length.factorial : ℝ) * Dj ^ v.length * (max 1 Av) ^ N * Real.exp Av *
        Real.exp (-(((N - v.length : ℕ) : ℝ) * (B.fringePrecision / 2) -
          (v.length : ℝ) * 1) * u) := hTaylor
    _ ≤ D * Real.exp (-M * u) := by
      apply mul_le_mul _ hdecay (Real.exp_nonneg _) (by dsimp [D]; positivity)
      dsimp [D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
