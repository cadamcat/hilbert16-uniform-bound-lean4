import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.StableRealField
/-! # Retained analytic rooms for finite damped additive clocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_finite_limit_parameters
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    limit ∈ additiveAFiniteControl C ∧ (C.layout limit).1 ≤ (C.layout limit).2.1 ∧
      ‖(C.layout limit).2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack := by
  have hl := C.layout.continuous.tendsto limit |>.comp converges
  have hq := hl.fst_nhds
  have hQ := hl.snd_nhds.fst_nhds
  have hδ := hl.snd_nhds.snd_nhds.fst_nhds
  have hη := hl.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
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
    ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)), ?_⟩,
    by linarith, ?_⟩
  · change 3 / 4 < (C.layout limit).2.1 / (C.layout limit).1
    exact (lt_div_iff₀ hqpos).mpr (by linarith)
  · exact le_of_tendsto (hη.sub_const S.parameterCenter |>.norm)
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.le)

theorem additiveAFinitePhysical_positive (x : Space a) (hx : x ∈ additiveAFiniteControl C)
    (hqQ : (C.layout x).1 ≤ (C.layout x).2.1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < additiveAFinitePhysical C x t := by
  have he := additiveAFiniteEndpoint_ge_inner C x hx hqQ
  have hs (u : ℝ) (hu : 0 ≤ u) :
      0 < (C.layout x).1 + u * (additiveAFiniteEndpoint C x - (C.layout x).1) :=
    add_pos_of_pos_of_nonneg hx.1 (mul_nonneg hu (sub_nonneg.mpr he))
  unfold additiveAFinitePhysical
  split_ifs
  · exact hs t ht.1
  · convert hs (1 - t) (sub_nonneg.mpr ht.2) using 1 <;> ring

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

/-- Original profile bounds apply in forward or reversed physical time.
They retain the entire larger analytic state tube at each finite limit.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:772–789. -/
theorem additiveA_finite_limit_room
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : |z| < S.stateRadius) :
    (limit, t, z) ∈ additiveAFiniteDomain C := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  obtain ⟨hc, hqQ, hη⟩ := additiveA_finite_limit_parameters C sequence admitted limit converges
  have hphysical := additiveAFinitePhysical_positive C limit hc hqQ t ht
  have ha := (additiveAFiniteArgument_analytic C (limit, t, z) ⟨hc, hphysical⟩).continuousAt
  have harg := ha.tendsto.comp
    (converges.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
  have hslow := (append_limits (append_limits harg).1).1
  let τ := if S.sign = -1 then t else 1 - t
  have hτ : τ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [τ]
    split_ifs
    · exact ht
    · constructor <;> linarith [ht.1, ht.2]
  have hold (n : ℕ) : additiveAFinitePhysical C (sequence n) t =
      (C.layout (sequence n)).1 + τ *
        (C.outerEndpoint (sequence n) - (C.layout (sequence n)).1) := by
    dsimp only [additiveAFinitePhysical, τ]
    rw [additiveAFiniteEndpoint_original C _ (admitted n)]
    split_ifs <;> ring
  have hslowB := le_of_tendsto hslow.norm (Eventually.of_forall fun n => by
    change ‖slowProfiles S.slow (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
      (additiveAFinitePhysical C (sequence n) t) (C.layout (sequence n)).2.2.2.1‖ ≤ ρ
    rw [hold n]
    exact (hb _ (admitted n) τ hτ).1)
  have hsC : ‖complexify (slowProfiles S.slow (C.layout limit).1 (C.layout limit).2.1
      (additiveAFinitePhysical C limit t) (C.layout limit).2.2.2.1)‖ < S.profileRadius := by
    rw [norm_complexify]
    exact hslowB.trans_lt hρS
  have hzC : ‖(z : ℂ)‖ < S.stateRadius := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hηC : ‖complexify (C.layout limit).2.2.2.2.2 - complexify S.parameterCenter‖ <
      S.parameterRadius := by
    rw [norm_complexify_sub]
    exact hη.trans_lt C.parameterSlack_small
  refine ⟨⟨hc, hphysical⟩, ?_⟩
  have hstate : complexify (fun _ : Fin 1 => z) = (fun _ : Fin 1 => (z : ℂ)) := rfl
  change complexify (additiveAFiniteArgument C (limit, t, z)) ∈ S.field.domain
  simpa only [additiveAFiniteArgument, Hilbert16.TerminalAnnuli.complexify_append, hstate] using
    S.larger_room _ _ _ hsC hzC hηC

end Hilbert16.RawPackets
