import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Lower ordinary Taylor profiles on the retained bounded-height rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private boundedHeight_pow from Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomTaylor

private theorem taylor_value_tail {N M : ℕ} (order : M ≤ N) (reference : ℝ → ℂ)
    (u v height K : ℝ) (nonnegative : 0 ≤ K) (hv : |v| ≤ height)
    (bound : ∀ a ≤ N, ‖realJet a reference u‖ ≤ K) :
    ‖realTaylor N reference u v - realTaylor M reference u v‖ ≤
      ((N + 1 : ℕ) : ℝ) * K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1) := by
  let factor := K * (max 1 height) ^ (N + 1) * |v| ^ (M + 1)
  unfold realTaylor
  rw [Finset.sum_range_sub_sum_range (Nat.add_le_add_right order 1)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ (Finset.range (N + 1)).filter (fun a => M + 1 ≤ a), factor := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨toN, fromM⟩ := Finset.mem_filter.mp ha
      have degree : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp toN)
      have denom : 1 ≤ (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
      have power := boundedHeight_pow N a (M + 1) fromM (degree.trans (Nat.le_succ N)) v height hv
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have coefficient := (div_le_self (pow_nonneg (abs_nonneg v) a) denom).trans power
      exact (mul_le_mul coefficient (bound a degree) (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp [factor]
        ring)
    _ ≤ ∑ _ ∈ Finset.range (N + 1), factor :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intro a member excluded; positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, factor]
      ring

variable {m n J N M : ℕ} {b : Space n} {ι : Type}
  {ordinary : ι → OrdinaryTest n b J} {rooms : ι → Bool → Fin m → Set ℂ}
  {forward anchor : ι → ℝ}

/-- The real jets through the original Taylor order suffice for every
lower Taylor comparison. One bound on the angular heights gives a single
constant on the retained regions.
Source: 04-calculus.tex:46–57,110–122,746–784. -/
def ordinaryTaylorProfile_lower (H : OrdinaryTaylorControlData ordinary rooms forward anchor N)
    (order : M ≤ N) (height : ℝ)
    (heightBound : ∀ i sign band z, z ∈ rooms i sign band → |z.im| ≤ height)
    (realDomain : ∀ i sign band z, z ∈ rooms i sign band → (z.re : ℂ) ∈ (ordinary i).domain) :
    OrdinaryTaylorControlData ordinary rooms forward anchor M := by
  let factor := fullRoomTaylorFactor N height
  have large : 1 ≤ factor := fullRoomTaylorFactor_one_le N height
  refine ⟨factor * H.constant, mul_pos (zero_lt_one.trans_le large) H.constant_positive, H.smallJets, ?_, ?_, ?_⟩
  · intro i j a ha u hu hf
    exact (H.real_jet_bound i j a (ha.trans order) u hu hf).trans
      (le_mul_of_one_le_left H.constant_positive.le large)
  · intro L i j a positive ha u hu hf near
    exact H.positive_jet_small L i j a positive (ha.trans order) u hu hf near
  · intro i sign band j u v here hf
    let z : ℂ := (u : ℂ) + Complex.I * v
    let reference := fun w => ((ordinary i).real_reference w j : ℂ)
    have hv : |v| ≤ height := by simpa [z] using heightBound i sign band z here
    have hu : (u : ℂ) ∈ (ordinary i).domain := by simpa [z] using realDomain i sign band z here
    have tail := taylor_value_tail order reference u v height H.constant H.constant_positive.le hv
      (fun a ha => H.real_jet_bound i j a ha u hu hf)
    have power := boundedHeight_pow N (N + 1) (M + 1) (Nat.add_le_add_right order 1) le_rfl v height hv
    have original := (H.comparison i sign band j u v here hf).trans
      (mul_le_mul_of_nonneg_left power H.constant_positive.le)
    change ‖(ordinary i).value z j - realTaylor M reference u v‖ ≤
      factor * H.constant * |v| ^ (M + 1)
    calc
      _ ≤ ‖(ordinary i).value z j - realTaylor N reference u v‖ +
          ‖realTaylor N reference u v - realTaylor M reference u v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        refine (add_le_add original tail).trans_eq ?_
        simp only [factor, fullRoomTaylorFactor, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring

#print axioms ordinaryTaylorProfile_lower

end Hilbert16.CleanRoom.JointGrowth
