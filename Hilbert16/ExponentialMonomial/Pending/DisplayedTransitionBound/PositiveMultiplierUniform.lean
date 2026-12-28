import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleJetUniform
import Hilbert16.ExponentialMonomial.Pending.FringeDeterminationClose
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.CurrentScaleValueAtInput
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform small fringe losses for the actual positive exponential -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

/-- The actual positive exponential has any prescribed positive owning-phase
loss. Its threshold and prefactor precede all members, words and rooms. -/
theorem positiveRoomMultiplier_fringe_subJetBound
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m)
    (τ : TaylorTerm m j.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : j.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room sign j).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j →
          (A.test idx).input z ∈ s.domain →
        ∀ (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩),
          S.lift = (E idx).lift sign ⟨j.val + 1, hnext⟩ → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S x))
          ((A.test idx).input z) word
          (D * Real.exp (ε * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  let r := Q.derivatives.sup List.length
  let η := ε / ((r : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hrη : (r : ℝ) * η ≤ ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (r : ℝ) + 1)]
    nlinarith
  obtain ⟨Hs, Ds, hDs, hHs, hscale⟩ := currentRoom_scale_fringe_subJetBound A E B η hη
  obtain ⟨Hc, hHc, hclose⟩ := fringe_determination_scales_close B.toUniformPacketBounds
  obtain ⟨Kb, hKb⟩ := B.background_jets
  let Bb := max 1 Kb
  have hBb : 1 ≤ Bb := le_max_left _ _
  let p := ∑ l, ‖(τ.background l : ℂ)‖
  let μ := ∑ l ∈ Finset.univ.filter (j < ·), ‖(τ.rate l : ℂ)‖
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let V := p * (Bb + Bb) + μ
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let Ca := 1 + (2 : ℝ) ^ r * (p * (Bb + Bb) + μ * (Ds + Ds))
  have hCa : 1 ≤ Ca := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ r * (p * (Bb + Bb) + μ * (Ds + Ds)) := by positivity
    dsimp [Ca]
    linarith
  let D := (r.factorial : ℝ) * Ca ^ r * Real.exp V
  have hfact : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hfact (one_le_pow₀ hCa)) (Real.one_le_exp hV)
  let H : RateThreshold m := ⟨Hs.comparisons ++ Hc.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHs e he
    · exact hHc e he
  · intro hnext idx word hw z hz hb hr s hs hxs S hS hxS
    have hrs : Hs.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrc : Hc.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let next : Fin m := ⟨j.val + 1, hnext⟩
    let x := (A.test idx).input z
    let u := (((A.test idx).geometry.determination sign j).scale j z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx sign j hz
    have he : 1 ≤ Real.exp (η * u) := Real.one_le_exp (mul_nonneg hη.le hu)
    have hzj := BandRoom.fringe_subset_belowSide _ hz
    have hzN := (SourceAlgebra.fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hjN : j ≤ next := by rw [Fin.le_def]; dsimp [next]; omega
    have hNl : ∀ l : Fin m, j < l → next ≤ l := by
      intro l hl
      rw [Fin.le_def]
      change j.val + 1 ≤ l.val
      exact hl
    have hbg : ∀ (band : Fin m) (R : CurrentRoom C sign band),
        R.lift = (E idx).lift sign band → x ∈ R.domain →
        z ∈ ((A.test idx).geometry.room sign band).belowSide →
        ∀ l, SubJetBound ((C.background sign band l).value (R.background l)) x word Bb := by
      intro band R hR hxR hzR l v hv
      let rep : RepresentativeAt (C.background sign band l)
          (((E idx).background sign band l).lift) x :=
        ⟨R.background l, ((R.mem_domain _).mp hxR).2 l,
          (R.background_lift l).trans (hR.trans ((E idx).background_lift sign band l).symm)⟩
      rw [← evaluation_jet_at_representative ((E idx).background sign band l) hzR.1 rep v]
      exact (hKb idx sign band l v (Q.derivatives_sublist word hw v hv) z hzR hb).trans
        (le_max_right _ _)
    have hbcur := hbg j s hs hxs hzj
    have hbnxt := hbg next S hS hxS hzN
    have hsc : ∀ l, j < l → SubJetBound (s.scaleValue l) x word (Ds * Real.exp (η * u)) :=
      fun l hl => hscale idx sign j word hw z hz hb hrs j le_rfl hzj s hs hxs l hl.le
    have hsn : ∀ l, j < l → SubJetBound (S.scaleValue l) x word (Ds * Real.exp (η * u)) :=
      fun l hl => hscale idx sign j word hw z hz hb hrs next hjN hzN S hS hxS l (hNl l hl)
    have hraw := positiveRoomExponent_subJetBound hnext τ s S hxs hxS word hbcur hbnxt hsc hsn
    have ha : SubJetBound (positiveRoomExponent hnext τ s S) x word (Ca * Real.exp (η * u)) := by
      apply hraw.mono
      change (2 : ℝ) ^ word.length * (p * (Bb + Bb) + μ *
        (Ds * Real.exp (η * u) + Ds * Real.exp (η * u))) ≤ _
      calc
        _ ≤ (2 : ℝ) ^ r * (p * (Bb + Bb) * Real.exp (η * u) + μ *
            (Ds * Real.exp (η * u) + Ds * Real.exp (η * u))) := by
          apply mul_le_mul
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.le_sup hw))
            (add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ p * (Bb + Bb)) he) le_rfl)
            (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ r * (p * (Bb + Bb) + μ * (Ds + Ds))) * Real.exp (η * u) := by ring
        _ ≤ Ca * Real.exp (η * u) := mul_le_mul_of_nonneg_right
          (by dsimp [Ca]; linarith) (Real.exp_nonneg _)
    have hval : ‖positiveRoomExponent hnext τ s S x‖ ≤ V := by
      apply positiveRoomExponent_norm_le hnext τ s S x (zero_le_one.trans hBb)
        (fun l => (hbcur l).value_le) (fun l => (hbnxt l).value_le)
      intro l hl
      rw [CurrentRoom.scaleValue_at_input (E idx) s hs hz.1 hxs l,
        CurrentRoom.scaleValue_at_input (E idx) S hS hzN.1 hxS l]
      exact hclose idx sign j hnext z hz hb hrc l hl
    have hexp := subJetBound_exp (s.domain_open.inter S.domain_open)
      (positiveRoomExponent_smooth hnext τ s S) ⟨hxs, hxS⟩
      (one_le_mul_of_one_le_of_one_le hCa he) ha
    have hnorm : ‖Complex.exp (positiveRoomExponent hnext τ s S x)‖ ≤ Real.exp V := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hval)
    refine hexp.mono ?_
    have hwlen : word.length ≤ r := Finset.le_sup hw
    calc
      _ ≤ (r.factorial : ℝ) * (Ca * Real.exp (η * u)) ^ r * Real.exp V := by
        have hfa : (word.length.factorial : ℝ) ≤ r.factorial := by
          exact_mod_cast Nat.factorial_le hwlen
        have hpw := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hCa he) hwlen
        exact mul_le_mul (mul_le_mul hfa hpw (by positivity) (by positivity))
          hnorm (norm_nonneg _) (by positivity)
      _ = D * Real.exp ((r : ℝ) * η * u) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        dsimp [D]
        rw [show (r : ℝ) * (η * u) = (r : ℝ) * η * u by ring]
        ring
      _ ≤ D * Real.exp (ε * u) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrη hu)) (zero_le_one.trans hD)

end Hilbert16.ExponentialMonomial
