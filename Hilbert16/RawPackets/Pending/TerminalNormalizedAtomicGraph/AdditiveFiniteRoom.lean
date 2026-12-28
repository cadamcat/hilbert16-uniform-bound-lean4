import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.StableRealField
/-! # Larger analytic rooms at actual finite additive limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

theorem additive_finite_limit_parameters
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    limit ∈ additiveFiniteControl C ∧ (C.layout limit).1 ≤ (C.layout limit).2.1 ∧
      ‖(C.layout limit).2.2.2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := by
  have hl := C.layout.continuous.tendsto limit |>.comp converges
  have hq := hl.fst_nhds
  have hQ := hl.snd_nhds.fst_nhds
  have hδ := hl.snd_nhds.snd_nhds.fst_nhds
  have hη := hl.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hqlo : C.threshold ≤ (C.layout limit).1 := ge_of_tendsto hq
    (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).1.le)
  have hQlo : 0 ≤ (C.layout limit).2.1 - 4 * (C.layout limit).1 :=
    ge_of_tendsto (hQ.sub (hq.const_mul 4)) (Eventually.of_forall fun n => by
      have h : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 :=
        ((C.admitted _).mp (admitted n)).2.1
      change 0 ≤ (C.layout (sequence n)).2.1 - 4 * (C.layout (sequence n)).1
      linarith only [h])
  have hδlo : |(C.layout limit).2.2.1| ≤ C.amplitude := le_of_tendsto hδ.abs
    (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.1.le)
  have hqpos : 0 < (C.layout limit).1 := by linarith [C.threshold_large]
  refine ⟨⟨hqpos, by linarith, hδlo.trans_lt
    (C.amplitude_small.trans_le (min_le_right _ _)), ?_⟩, by linarith, ?_⟩
  · change 3 / 4 < (C.layout limit).2.1 / (C.layout limit).1
    exact (lt_div_iff₀ hqpos).mpr (by linarith)
  · exact le_of_tendsto (hη.sub_const S.parameterCenter |>.norm)
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.2.2.le)

private theorem append_limits {b c : ℕ} {u : ℕ → Space b} {v : ℕ → Space c}
    {u₀ : Space b} {v₀ : Space c}
    (h : Tendsto (fun n => Fin.append (u n) (v n)) atTop (𝓝 (Fin.append u₀ v₀))) :
    Tendsto u atTop (𝓝 u₀) ∧ Tendsto v atTop (𝓝 v₀) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Fin.append_left] using (tendsto_pi_nhds.mp h) (i.castAdd c)
  · apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Fin.append_right] using (tendsto_pi_nhds.mp h) (i.natAdd b)

/-- Closed original profile bounds pass to each fixed time at a finite
corner. The same original field contains the entire larger state tube.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem additive_finite_limit_room
    (working : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : |z| < S.stateRadius) :
    (limit, t, z) ∈ additiveFiniteDomain C := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  obtain ⟨hc, hqQ, hη⟩ := additive_finite_limit_parameters C sequence admitted limit converges
  have hphysical : 0 < additiveFinitePhysical C limit t := by
    have he := additiveFiniteEndpoint_ge_inner C limit hc hqQ
    dsimp only [additiveFinitePhysical]
    exact add_pos_of_pos_of_nonneg hc.1 (mul_nonneg ht.1 (sub_nonneg.mpr he))
  have ha := (additiveFiniteArgument_analytic C (limit, t, z) ⟨hc, hphysical⟩).continuousAt
  have harg := ha.tendsto.comp
    (converges.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  have hparts := append_limits (append_limits (append_limits (append_limits harg).1).1).1
  have hslow := hparts.1
  have hleft := hparts.2
  have hright := (append_limits (append_limits (append_limits harg).1).1).2
  have hold (n : ℕ) : additiveFinitePhysical C (sequence n) t =
      (C.layout (sequence n)).1 + t * (C.outerEndpoint (sequence n) - (C.layout (sequence n)).1) := by
    rw [additiveFinitePhysical, additiveFiniteEndpoint_original C _ (admitted n)]
  have hslowB := le_of_tendsto hslow.norm (Eventually.of_forall fun n => by
    change ‖slowProfiles S.slow (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
      (additiveFinitePhysical C (sequence n) t) (C.layout (sequence n)).2.2.2.1‖ ≤ ρ
    rw [hold n]
    exact (hb _ (admitted n) t ht).1)
  have hleftB := le_of_tendsto hleft.norm (Eventually.of_forall fun n => by
    change ‖additiveLeftProfiles S.left S.leftPower (C.layout (sequence n)).1
      (C.layout (sequence n)).2.2.1 (additiveFinitePhysical C (sequence n) t)
      (C.layout (sequence n)).2.2.2.2.1‖ ≤ ρ
    rw [hold n]
    exact (hb _ (admitted n) t ht).2.1)
  have hrightB := le_of_tendsto hright.norm (Eventually.of_forall fun n => by
    change ‖additiveRightProfiles S.right S.rightPower (C.layout (sequence n)).1
      (C.layout (sequence n)).2.1 (C.layout (sequence n)).2.2.1
      (additiveFinitePhysical C (sequence n) t) (C.layout (sequence n)).2.2.2.2.2.1‖ ≤ ρ
    rw [hold n]
    exact (hb _ (admitted n) t ht).2.2.1)
  have hsC : ‖complexify (slowProfiles S.slow (C.layout limit).1 (C.layout limit).2.1
      (additiveFinitePhysical C limit t) (C.layout limit).2.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact hslowB.trans_lt hρS
  have heC : ‖complexify (additiveLeftProfiles S.left S.leftPower (C.layout limit).1
      (C.layout limit).2.2.1 (additiveFinitePhysical C limit t) (C.layout limit).2.2.2.2.1)‖ <
      S.profileRadius := by rw [norm_complexify]; exact hleftB.trans_lt hρS
  have hdC : ‖complexify (additiveRightProfiles S.right S.rightPower (C.layout limit).1
      (C.layout limit).2.1 (C.layout limit).2.2.1 (additiveFinitePhysical C limit t)
      (C.layout limit).2.2.2.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]; exact hrightB.trans_lt hρS
  refine ⟨⟨hc, hphysical⟩, ?_⟩
  have hzC : ‖((z + S.stateCenter : ℝ) : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa only [← Complex.ofReal_sub, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] using hz
  have hηC : ‖complexify (C.layout limit).2.2.2.2.2.2.2 - complexify S.parameterCenter‖ <
      S.parameterRadius := by
    rw [norm_complexify_sub]
    exact hη.trans_lt C.parameterSlack_small
  have hstate : complexify (fun _ : Fin 1 => z + S.stateCenter) =
      (fun _ : Fin 1 => ((z + S.stateCenter : ℝ) : ℂ)) := rfl
  change complexify (additiveFiniteArgument C (limit, t, z)) ∈ S.field.domain
  simpa only [additiveFiniteArgument, Hilbert16.TerminalAnnuli.complexify_append, hstate] using
    S.larger_room _ _ _ _ _ hsC heC hdC hzC hηC

end Hilbert16.RawPackets
