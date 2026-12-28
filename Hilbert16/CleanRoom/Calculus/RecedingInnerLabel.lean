import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelValue
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
/-! # The common inner region for the value at one label -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- At positive reference levels, decreasing the side weight and
increasing the angular bound preserve the inner region at the same
power. Source: `03-separation.tex:40–56`; `04-calculus.tex:504–532`. -/
theorem InnerVerticalAt.mono_angle_weight {T : PacketTest F n b R} {sign : Bool} {p : Fin m} {z : ℂ}
    {angle smallAngle weight largeWeight power : ℝ} (held : InnerVerticalAt T smallAngle largeWeight power sign p z)
    (room : z ∈ (T.geometry.room sign p).domain)
    (levels : ∀ l, p < l → 0 ≤ T.path.referenceLog l z.re)
    (angles : smallAngle ≤ angle) (weights : weight ≤ largeWeight) :
    InnerVerticalAt T angle weight power sign p z := by
  let G := T.geometry.determination sign p
  have realScales : 0 ≤ ∑ l ∈ Finset.univ.filter (p < ·), (G.scale l z).re := by
    refine Finset.sum_nonneg fun l hl => ?_
    have after := (Finset.mem_filter.mp hl).2
    exact (by have := levels l after; unfold FreePath.scale; positivity : 0 ≤
      T.path.scale l z.re / (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower).trans
      (T.geometry.retained_buffer sign p l z after.le room)
  have rate := T.geometry.rates_positive sign p z.re room.1
  refine ⟨held.1.trans (div_le_div_of_nonneg_right angles rate.le), held.2.trans ?_⟩
  change (G.barrier p largeWeight power z).re ≤ (G.barrier p weight power z).re
  simp only [BandDetermination.barrier, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  linarith [mul_le_mul_of_nonneg_right weights realScales]

/-- Points in progressively smaller angular parts and progressively
higher side weights eventually lie in any fixed inner part at that
power, once the reference levels are positive. -/
theorem eventually_innerVerticalAt_of_levels
    (A : ControlledPacketTests F b R ι) (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool) (p : Fin m)
    {angle weight power : ℝ} (angle0 : 0 < angle)
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (levels : ∀ᶠ q in atTop, ∀ l, p < l → 0 ≤ (A.test (i q)).path.referenceLog l (z q).re)
    (narrow : ∀ q, InnerVerticalAt (A.test (i q)) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power sign p (z q)) :
    ∀ᶠ q in atTop, InnerVerticalAt (A.test (i q)) angle weight power sign p (z q) := by
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max (1 / angle) weight)
  filter_upwards [large, levels] with q enough level
  have nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have angleBound : 1 / ((q : ℝ) + 1) ≤ angle := by
    have h := (le_max_left (1 / angle) weight).trans enough
    rw [div_le_iff₀ angle0] at h
    rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) + 1)]
    nlinarith
  exact (narrow q).mono_angle_weight (room q) level angleBound (by linarith [le_max_right (1 / angle) weight])

/-- A value estimate along subsequences with measured positive rates
gives one level, one depth and one inner part for the evaluated family.
The parameters used in the test sequences are fixed at each level.
Source: `03-separation.tex:91–112`; `04-calculus.tex:504–532`. -/
theorem labelValueDecayInnerPastPowerFrom_of_receding_sequences
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (sign : Bool) (p : Fin m) (label : PacketLabel m) (power : ℝ)
    (H : ℕ → RateThreshold m) (cut : ι → ℝ)
    (along : ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (H q) sign p .fringe ∧ cut (i q) + (q : ℝ) ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power sign p (z q)) →
      ∃ (ψ : ℕ → ℕ) (K decay : ℝ), StrictMono ψ ∧ 0 < decay ∧
        ∀ᶠ q in atTop,
          ‖((E (i (ψ q))).raw sign label).jet [] (z (ψ q))‖ ≤
            K * Real.exp (-decay * (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom A E sign p label
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) (H q) cut (q : ℝ) := by
  by_contra no
  push_neg at no
  have bad (q : ℕ) : ∃ (i : ι) (z : ℂ),
      (z ∈ (A.test i).admittedRegion (H q) sign p .fringe ∧ cut i + (q : ℝ) ≤ z.re ∧
        InnerVerticalAt (A.test i) (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) power sign p z) ∧
      ((q : ℝ) + 1) * Real.exp (-(1 / ((q : ℝ) + 1)) * (A.test i).path.joinCost p z.re) <
        ‖((E i).raw sign label).jet [] z‖ := by
    have fail := no q
    unfold LabelValueDecayInnerPastPowerFrom at fail
    push_neg at fail
    obtain ⟨i, z, adm, depth, inner, breach⟩ := fail
    exact ⟨i, z, ⟨adm, depth, inner⟩, breach⟩
  choose i z tested breach using bad
  obtain ⟨ψ, K, decay, mono, decay0, values⟩ := along i z tested
  have numbers := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp mono.tendsto_atTop).eventually_ge_atTop
    (max K (1 / decay))
  obtain ⟨q, bound, enough⟩ := (values.and numbers).exists
  change max K (1 / decay) ≤ (ψ q : ℝ) at enough
  let N := (ψ q : ℝ) + 1
  have N0 : 0 < N := by dsimp [N]; positivity
  have Kbound : K ≤ N := by
    dsimp [N]
    linarith [le_max_left K (1 / decay)]
  have decayBound : 1 / N ≤ decay := by
    have h := (le_max_right K (1 / decay)).trans enough
    rw [div_le_iff₀ decay0] at h
    rw [div_le_iff₀ N0]
    dsimp [N]
    nlinarith
  let V := (A.test (i (ψ q))).path.joinCost p (z (ψ q)).re
  have V0 : 0 ≤ V := joinCost_nonneg_of_mem_room _ (tested (ψ q)).1.1.1
  have expBound : Real.exp (-decay * V) ≤ Real.exp (-(1 / N) * V) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have upper : K * Real.exp (-decay * V) ≤ N * Real.exp (-(1 / N) * V) :=
    mul_le_mul Kbound expBound (Real.exp_pos _).le N0.le
  exact (not_lt_of_ge (bound.trans upper)) (breach (ψ q))

#print axioms InnerVerticalAt.mono_angle_weight
#print axioms eventually_innerVerticalAt_of_levels
#print axioms labelValueDecayInnerPastPowerFrom_of_receding_sequences

end Hilbert16.CleanRoom.Cleanup
