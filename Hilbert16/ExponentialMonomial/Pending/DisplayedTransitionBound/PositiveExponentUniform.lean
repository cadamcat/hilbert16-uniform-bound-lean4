import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.IncrementCombinationBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleDifferenceDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.CurrentScaleValueAtInput
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Actual positive exponent with decaying value and controlled jets -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- The value keeps half the background decay rate, while every requested
subjet has any fixed positive growth rate. All constants are uniform. -/
theorem positiveRoomExponent_fringe_value_jets
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m)
    (τ : TaylorTerm m j.val) (η : ℝ) (hη : 0 < η) :
    ∃ (H : RateThreshold m) (Av D : ℝ), 0 ≤ Av ∧ 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : j.val + 1 < m) (idx : ι) (z : ℂ),
        z ∈ ((A.test idx).geometry.room sign j).fringe →
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j →
          (A.test idx).input z ∈ s.domain →
        ∀ (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩),
          S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ → (A.test idx).input z ∈ S.domain →
        let u := (((A.test idx).geometry.determination sign j).scale j z).re
        ‖positiveRoomExponent hnext τ s S ((A.test idx).input z)‖ ≤
          Av * Real.exp (-(B.fringePrecision / 2) * u) ∧
        ∀ word ∈ Q.derivatives,
          SubJetBound (positiveRoomExponent hnext τ s S) ((A.test idx).input z) word
            (D * Real.exp (η * u)) := by
  obtain ⟨Hv, hHv, hdecay⟩ := fringe_determination_scales_exp_decay B.toUniformPacketBounds
  obtain ⟨Hj, Dj, hDj, hHj, hscale⟩ := currentRoom_scale_fringe_subJetBound A E B η hη
  obtain ⟨Di, hDi, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  let p := ∑ l, ‖(τ.background l : ℂ)‖
  let μ := ∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBc : 0 ≤ B.constant := B.constant_positive.le
  let Av := p * B.constant + μ
  have hAv : 0 ≤ Av := by dsimp [Av]; positivity
  let r := Q.derivatives.sup List.length
  let D := 1 + (2 : ℝ) ^ r * (p * Di + μ * (Dj + Dj))
  have hD : 1 ≤ D := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ r * (p * Di + μ * (Dj + Dj)) := by positivity
    dsimp [D]
    linarith
  let H : RateThreshold m := ⟨Hv.comparisons ++ Hj.comparisons⟩
  refine ⟨H, Av, D, hAv, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHv e he
    · exact hHj e he
  · intro hnext idx z hz hb hr s hs hxs S hS hxS u
    have hrv : Hv.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrj : Hj.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx sign j hz
    have he : 1 ≤ Real.exp (η * u) := Real.one_le_exp (mul_nonneg hη.le hu)
    let next : Fin m := ⟨j.val + 1, hnext⟩
    have hzj := BandRoom.fringe_subset_belowSide _ hz
    have hzN := (SourceAlgebra.fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hjN : j ≤ next := by rw [Fin.le_def]; dsimp [next]; omega
    have hNl : ∀ l : Fin m, j < l → next ≤ l := by intro l hl; rw [Fin.le_def]; exact hl
    have hi := fun l => hinc idx sign j hnext l s S z hs hS hxs hxS hz hb
    have hival : ∀ l, ‖backgroundRoomIncrement hnext l s S ((A.test idx).input z)‖ ≤
        B.constant * Real.exp (-(B.fringePrecision / 2) * u) := by
      intro l
      refine (hi l).2.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        B.constant_positive.le)
      have ha := B.fringePrecision_positive
      nlinarith
    have hsval : ∀ l, j < l → ‖s.scaleValue l ((A.test idx).input z) -
        S.scaleValue l ((A.test idx).input z)‖ ≤ Real.exp (-(B.fringePrecision / 2) * u) := by
      intro l hl
      rw [CurrentRoom.scaleValue_at_input (E idx) s hs hz.1 hxs l,
        CurrentRoom.scaleValue_at_input (E idx) S hS hzN.1 hxS l]
      exact hdecay idx sign j hnext z hz hb hrv l hl
    constructor
    · refine (positiveRoomExponent_norm_le_increments hnext τ s S _ hival hsval).trans ?_
      change p * (B.constant * Real.exp (-(B.fringePrecision / 2) * u)) +
        μ * Real.exp (-(B.fringePrecision / 2) * u) ≤ _
      dsimp [Av]
      exact le_of_eq (by ring)
    · intro word hw
      have hsi : ∀ l, SubJetBound (backgroundRoomIncrement hnext l s S)
          ((A.test idx).input z) word Di :=
        fun l v hv => (hi l).2.2 v (Q.derivatives_sublist word hw v hv)
      have hsd : ∀ l, j < l → SubJetBound (fun x => s.scaleValue l x - S.scaleValue l x)
          ((A.test idx).input z) word (Dj * Real.exp (η * u) + Dj * Real.exp (η * u)) := by
        intro l hl
        exact subJetBound_sub (s.domain_open.inter S.domain_open)
          ((s.scale_smooth l).mono Set.inter_subset_left)
          ((S.scale_smooth l).mono Set.inter_subset_right) ⟨hxs, hxS⟩
          (hscale idx sign j word hw z hz hb hrj j le_rfl hzj s hs hxs l hl.le)
          (hscale idx sign j word hw z hz hb hrj next hjN hzN S hS hxS l (hNl l hl))
      have hraw := positiveRoomExponent_subJetBound_increments hnext τ s S hxs hxS word hsi hsd
      apply hraw.mono
      change (2 : ℝ) ^ word.length * (p * Di + μ *
        (Dj * Real.exp (η * u) + Dj * Real.exp (η * u))) ≤ _
      calc
        _ ≤ (2 : ℝ) ^ r * (p * Di * Real.exp (η * u) + μ *
            (Dj * Real.exp (η * u) + Dj * Real.exp (η * u))) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw))
            (add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ p * Di) he) le_rfl)
            (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ r * (p * Di + μ * (Dj + Dj))) * Real.exp (η * u) := by ring
        _ ≤ D * Real.exp (η * u) := mul_le_mul_of_nonneg_right
          (by dsimp [D]; linarith) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
