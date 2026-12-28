import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorErrors
import Hilbert16.LocalElimination.TestLaws
/-! # Finite differentiated accuracy of the selected reverse Taylor replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R Q : RealPacketField Tag F n b} {B : PacketRegimeWitness R.core}
  {f : Space (n+k) → ℝ}

private theorem reverse_line_mem_segment {D : ℕ} (ξ : Fin D) (x : Space D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coordinateLine ξ x (-x ξ) t ∈ segment ℝ x (transverseCenter ξ x) := by
  refine ⟨1-t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
  rw [← coordinateLine_to_center]
  funext i
  simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- One finite Taylor depth supplies all requested differentiated
comparisons on the actual selected transverse segments. The positive
packet bounds the jets on those segments before the choice of ordinary
variations. Source: `05-elimination.tex:264–281,307–332,454–470`. -/
theorem prepared_reverseTaylor_accuracy
    (law : ComplexDatumLaw Q.core) (cut : PacketRestriction R.core Q.core)
    (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (w : Fin n) (order accuracy : ℕ) (L : ℝ) (hL : 0 < L) :
    let ξ := Fin.castAdd k w
    let J := accuracy + order + 1
    ∃ K : ℝ, 0 < K ∧
      ∀ (x : ℕ → Space (n+k)) (s : ℕ → ℕ) (ρ : NumericalWidth),
        Tracks B.point b x s →
        (∀ᶠ a in atTop, x a ∈ R.core.realDomain) →
        (∀ᶠ a in atTop, |x a ξ| ≤ L * ρ.value a) →
        ∀ᶠ a in atTop, ∀ q ≤ order,
          ‖iteratedFDeriv ℝ q (reverseTaylorError ξ J f) (x a)‖ ≤ K * ρ.value a ^ accuracy := by
  dsimp only
  let ξ := Fin.castAdd k w
  let J := accuracy + order + 1
  obtain ⟨M, hM, segmentBound⟩ :=
    selected_positive_uniform_segment (B := B) law cut read pos [] (J + order)
  let c : ℝ := ((n+k : ℕ) : ℝ) + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let K := c ^ order * (2 : ℝ) ^ order * M * L ^ accuracy
  have hK : 0 < K := by
    have hc₀ : 0 < c := zero_lt_one.trans_le hc
    unfold K
    positivity
  refine ⟨K, hK, ?_⟩
  intro x s ρ tracks inside transverse
  let center (a : ℕ) := transverseCenter ξ (x a)
  have fixed (a : ℕ) : center a ∈ frozenSlice id x a := by
    intro i
    have sep : Fin.natAdd n i ≠ ξ := by
      simp only [ξ, Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simpa only [center, ξ, transverseCenter, id_eq, Function.update_of_ne sep]
  have width : Tendsto (fun a => L * ρ.value a) atTop (𝓝 0) := by
    simpa only [mul_zero] using ρ.tends_zero.const_mul L
  have near : Tendsto (fun a => center a - x a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (transverse.mono fun a ha => ?_) width
    rw [← dist_eq_norm, dist_comm, Hilbert16.EliminationBounds.dist_transverseCenter]
    exact ha
  have small := width.eventually (gt_mem_nhds one_pos)
  filter_upwards [segmentBound x center s tracks inside (Eventually.of_forall fixed) near, transverse, small]
    with a onSegment thick small
  intro q hq
  have pays (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    onSegment _ (reverse_line_mem_segment ξ (x a) ht)
  have h := reverseTaylor_full_error_on_segment ξ q J accuracy
    (by dsimp [J]; omega) (by dsimp [J]; omega) M hM.le (thick.trans small.le)
    (fun t ht => (pays t ht).2.1) (fun l hl t ht => (pays t ht).2.2.2 l (by omega))
  change ‖iteratedFDeriv ℝ q (reverseTaylorError ξ J f) (x a)‖ ≤ K * ρ.value a ^ accuracy
  refine h.trans ?_
  have dim : ((n+k : ℕ) : ℝ) ^ q ≤ c ^ order :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ hc hq)
  have two : (2 : ℝ) ^ q ≤ 2 ^ order := pow_le_pow_right₀ (by norm_num) hq
  have scale : |x a ξ| ^ accuracy ≤ (L * ρ.value a) ^ accuracy :=
    pow_le_pow_left₀ (abs_nonneg _) thick _
  calc
    _ ≤ c ^ order * (2 ^ order * (M * (L * ρ.value a) ^ accuracy)) := by
      exact mul_le_mul dim (mul_le_mul two (mul_le_mul_of_nonneg_left scale hM.le)
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = K * ρ.value a ^ accuracy := by unfold K; rw [mul_pow]; ring

#print axioms prepared_reverseTaylor_accuracy

end Hilbert16.CleanRoom.Route
