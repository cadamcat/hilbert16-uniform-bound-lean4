import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphPreparedCommonSeams
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamLoss
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledJetEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateSeams
/-! # The cutoffs for gluing the weighted jets

Use the cutoffs of the original controlled family. A single
exponent bounds the derivative of each cutoff by a power of its
own scale. On the first half of each collar the gluing leaves
the inner value unchanged.
Source: `03-separation.tex:270–294,379–411,435–481`,
`04-calculus.tex:34–77,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {T : PacketTest F n b R} {s : Bool} {j p : Fin m} {H : RateThreshold m} {z : ℂ}

theorem seamNorms (σ : StateSeams T H p) (earlier : j < p)
    (collar : z ∈ (T.geometry.room s j).collar) :
    ‖1 - (σ.rule s j earlier).value z‖ ≤ 1 ∧ ‖(σ.rule s j earlier).value z‖ ≤ 1 := by
  obtain ⟨x, ⟨lo, hi⟩, eq⟩ := (σ.rule s j earlier).real_range z collar
  rw [← eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo]
  exact ⟨sub_le_self _ lo, hi⟩

set_option maxHeartbeats 1500000 in
theorem wedgeSeams (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold)
    (angular : O.family.InAngularRooms) (empty : [] ∈ R.derivatives) (p : Fin m) :
    ∃ (H : RateThreshold m) (D : ℝ) (σ : ∀ i, StateSeams (O.family.test i) H p),
      0 < D ∧ CommonFar A H ∧ ∀ i s j (hj : j < p) z,
        z ∈ ((O.family.test i).geometry.room s j).collar → H.Ready (A.test i).path z.re →
        ‖pathDefect ((σ i).rule s j hj).value z‖ ≤
          2 * Real.exp (D * (O.family.test i).path.referenceLog j z.re) := by
  rcases isEmpty_or_nonempty ι with none | yes
  · exact ⟨A.threshold, 1, fun i => isEmptyElim i, one_pos, rates, fun i => isEmptyElim i⟩
  let i₀ : ι := Classical.choice yes
  obtain ⟨angle, _, rooms⟩ := angular
  have pos j := ((O.family.test i₀).geometry.epsilon_positive j).trans_eq ((rooms i₀).1 j)
  let B := O.bounds
  obtain ⟨G, _, names, _, make⟩ := exists_graphPreparedStateSeams B empty angle rooms pos
  obtain ⟨N, D, common, D0, bound⟩ := exists_graphPreparedSeam_logDerivative B empty angle rooms pos
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ G.comparisons ++ N.comparisons⟩
  obtain ⟨σ, _, formula⟩ := make H (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
    (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) p
  have base : CommonFar A B.threshold := by
    intro e he
    obtain ⟨d, hd, eq⟩ := B.threshold_expressions e he
    obtain ⟨x, hx, ex⟩ := O.family_threshold_expressions d hd
    rw [eq, ex]
    exact rates x hx
  refine ⟨H, D, σ, D0, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact (List.mem_append.mp h).elim (base e) (names e)
    · exact common e h
  intro i s j hj z collar ready
  obtain ⟨all, rn⟩ := (RateThreshold.ready_append _ N).mp ((O.ready_iff i H z.re).mpr ready)
  have win : (O.family.test i).InWindow B.threshold z.re :=
    ⟨(O.family.test i).cut_le_re_of_mem_room collar.1, ((RateThreshold.ready_append B.threshold G).mp all).1⟩
  have estimate := bound i s j z collar.1 win rn
  have one := norm_le_exp_of_logPlusNorm_le (estimate 1 (by simp))
  have imag := norm_le_exp_of_logPlusNorm_le (estimate Complex.I (by simp))
  rw [formula]
  unfold pathDefect
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, two_mul]
  exact add_le_add imag one

#print axioms seamNorms
#print axioms wedgeSeams

end Hilbert16.CleanRoom.Route
