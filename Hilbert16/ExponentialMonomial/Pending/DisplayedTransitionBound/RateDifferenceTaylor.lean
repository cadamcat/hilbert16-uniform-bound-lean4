import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExponentialTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateTranslationExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform analytic Taylor approximations for dependent rate differences -/

noncomputable section

open Classical Set Filter
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- A common threshold permits arbitrarily accurate Taylor approximation of
an actual dependent rate difference, including its outer scale multiplier. -/
theorem rateDifference_taylor_uniformOrder
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j l : Fin m)
    (hjl : j < l) (hl : l ∉ Set.range F.freeNode) :
    let r := Q.derivatives.sup List.length
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (M : ℝ) (N0 : ℕ), ∃ (N : ℕ) (D : ℝ), N0 ≤ N ∧ r ≤ N ∧ 0 ≤ D ∧
        ∀ (hnext : j.val + 1 < m) (idx : ι) (z : ℂ),
          z ∈ ((A.test idx).geometry.room sign j).fringe →
          B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
          ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j →
            (A.test idx).input z ∈ s.domain →
          ∀ (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩),
            S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ → (A.test idx).input z ∈ S.domain →
          ∀ word ∈ Q.derivatives,
          SubJetBound (fun x => s.scaleValue l x - S.scaleValue l x -
            S.scaleValue l x * (exponentialTaylor N (s.translationExponent S l x) - 1))
            ((A.test idx).input z) word
            (D * Real.exp (-M * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  intro r
  obtain ⟨Ht, hHt, htaylor⟩ := positiveRoomMultiplier_taylor_uniformOrder
    A E B sign j (rateTranslationTerm F l)
  obtain ⟨Hs, Ds, hDs, hHs, hscale⟩ :=
    currentRoom_scale_fringe_subJetBound A E B 1 (by norm_num)
  let H : RateThreshold m := ⟨Ht.comparisons ++ Hs.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHt e he
    · exact hHs e he
  · intro M N0
    obtain ⟨N, Dt, hN0, hrN, hDt, htail⟩ := htaylor (M + 1) N0
    let D := (2 : ℝ) ^ r * Ds * Dt
    have hDs0 : 0 ≤ Ds := zero_le_one.trans hDs
    have hDt0 : 0 ≤ Dt := zero_le_one.trans hDt
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨N, D, hN0, hrN, hD, ?_⟩
    intro hnext idx z hz hb hr s hs hxs S hS hxS word hw
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrs : Hs.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hjet := htail hnext idx z hz hb hrt s hs hxs S hS hxS word hw
    simp_rw [positiveRoomExponent_rateTranslationTerm hnext l hjl] at hjet
    let next : Fin m := ⟨j.val + 1, hnext⟩
    have hjN : j ≤ next := by rw [Fin.le_def]; dsimp [next]; omega
    have hNl : next ≤ l := by rw [Fin.le_def]; exact hjl
    have hzN := (SourceAlgebra.fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hsjet := hscale idx sign j word hw z hz hb hrs next hjN hzN S hS hxS l hNl
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    have hbracket : ContDiffOn ℝ (⊤ : ℕ∞) (s.translationExponent S l) U := by
      have hp := positiveRoomExponent_smooth hnext (rateTranslationTerm F l) s S
      have heq : positiveRoomExponent hnext (rateTranslationTerm F l) s S =
          s.translationExponent S l :=
        funext (positiveRoomExponent_rateTranslationTerm hnext l hjl s S)
      rw [heq] at hp
      exact hp
    have hmul := subJetBound_mul hU ((S.scale_smooth l).mono inter_subset_right)
      (hbracket.cexp.sub (exponentialTaylor_smooth hbracket N)) hxU hsjet hjet
    have hev : (fun x => s.scaleValue l x - S.scaleValue l x -
        S.scaleValue l x * (exponentialTaylor N (s.translationExponent S l x) - 1)) =ᶠ[
          𝓝 ((A.test idx).input z)]
        (fun x => S.scaleValue l x * (Complex.exp (s.translationExponent S l x) -
          exponentialTaylor N (s.translationExponent S l x))) := by
      filter_upwards [hU.mem_nhds hxU] with x hx
      rw [s.rate_difference S l hl x hx]
      ring
    intro v hv
    rw [(complexIndependentJet_eventuallyEq hev v).self_of_nhds]
    refine (hmul v hv).trans ?_
    let u := (((A.test idx).geometry.determination sign j).scale j z).re
    calc
      _ = ((2 : ℝ) ^ word.length * Ds * Dt) * Real.exp (-M * u) := by
        rw [show (1 : ℝ) * u = u by ring]
        calc
          _ = ((2 : ℝ) ^ word.length * Ds * Dt) *
              (Real.exp u * Real.exp (-(M + 1) * u)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ D * Real.exp (-M * u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) hDs0) hDt0) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
