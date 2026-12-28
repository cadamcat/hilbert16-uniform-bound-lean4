import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.OfTrackingPerturbation
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `_root_.Hilbert16.Blueprint.PacketCore.exists_tracking_perturbation_in_neighborhoods`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- Given any open neighborhood `U q` of each anchor `A.point q` and a free-input
slot `j : Fin k`, there exists a tracking `PacketRegimeWitness C` whose `q`-th
point lies in `U q ∩ C.realDomain` and differs from `A.point q` in the `j`-th
free coordinate.
Source: `05-elimination.tex:1106–1135`. -/
theorem _root_.Hilbert16.Blueprint.PacketCore.exists_tracking_perturbation_in_neighborhoods
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (A : PacketRegimeWitness C) (j : Fin k)
    (U : ℕ → Set (Space (n + k))) (hUopen : ∀ q, IsOpen (U q))
    (hUmem : ∀ q, A.point q ∈ U q) :
    ∃ W : PacketRegimeWitness C,
      (∀ q, W.point q ∈ U q) ∧
      (∀ q, W.point q ∈ C.realDomain) ∧
      (∀ q, W.point q (Fin.natAdd n j) ≠ A.point q (Fin.natAdd n j)) := by
  have hex : ∀ q : ℕ, ∃ x : Space (n + k),
      x ∈ U q ∧ x ∈ C.realDomain ∧
      x (Fin.natAdd n j) ≠ A.point q (Fin.natAdd n j) ∧
      dist x (A.point q) ≤ 1 / ((q : ℝ) + 1) ∧
      dist (C.realScaleFunction x) (C.realScaleFunction (A.point q)) ≤ 1 / ((q : ℝ) + 1) ∧
      dist (C.realBackgroundFunction x) (C.realBackgroundFunction (A.point q)) ≤
        1 / ((q : ℝ) + 1) := by
    intro q
    let p := A.point q
    have hp : p ∈ C.realDomain := A.admissible q
    let r : ℝ := 1 / ((q : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hnhds : U q ∩ C.realDomain ∩ Metric.ball p r ∩
        (C.realScaleFunction ⁻¹' Metric.ball (C.realScaleFunction p) r) ∩
        (C.realBackgroundFunction ⁻¹' Metric.ball (C.realBackgroundFunction p) r) ∈ 𝓝 p := by
      refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_) ?_
      · exact (hUopen q).mem_nhds (hUmem q)
      · exact C.realDomain_open.mem_nhds hp
      · exact Metric.ball_mem_nhds p hr
      · exact (C.realScale_analytic p hp).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr)
      · exact (C.realBackground_analytic p hp).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hr)
    obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_nhds_iff.mp hnhds
    let idx : Fin (n + k) := Fin.natAdd n j
    let line : ℝ → Space (n + k) := fun t => Function.update p idx t
    have hline : Continuous line := by
      apply continuous_pi_iff.mpr
      intro i
      by_cases hi : i = idx
      · subst hi
        have heq : (fun t : ℝ => Function.update p idx t idx) = id := by funext t; simp
        rw [heq]; exact continuous_id
      · have heq : (fun t : ℝ => Function.update p idx t i) = fun _ => p i := by
          funext t; exact Function.update_of_ne hi _ _
        rw [heq]; exact continuous_const
    have hpre : IsOpen (line ⁻¹' V) := hVopen.preimage hline
    have hmem_pre : p idx ∈ line ⁻¹' V := by
      have hline_eq : line (p idx) = p := by
        ext i; by_cases hi : i = idx
        · subst hi; simp [line]
        · simp [line, Function.update_of_ne hi]
      change line (p idx) ∈ V
      rwa [hline_eq]
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hpre (p idx) hmem_pre
    let t : ℝ := p idx + δ / 2
    have hdist_t : dist t (p idx) < δ := by
      have hδ2 : (0 : ℝ) < δ / 2 := by linarith
      have : t - p idx = δ / 2 := by simp only [t]; ring
      rw [dist_eq_norm, this, Real.norm_eq_abs, abs_of_pos hδ2]
      linarith
    have hxV : line t ∈ V := hball (Metric.mem_ball.mpr hdist_t)
    have hxS := hVsub hxV
    rcases hxS with ⟨⟨⟨⟨hxU, hxDom⟩, hxBall⟩, hxScale⟩, hxBg⟩
    refine ⟨line t, hxU, hxDom, ?_, le_of_lt (Metric.mem_ball.mp hxBall),
      le_of_lt (Metric.mem_ball.mp hxScale), le_of_lt (Metric.mem_ball.mp hxBg)⟩
    have hlt : line t idx = t := by simp [line]
    rw [hlt]
    simp only [t]
    linarith
  choose pts hUpts hadm hne hdist_le hscale_le hbg_le using hex
  have hlim : Tendsto (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist : Tendsto (fun q => dist (pts q) (A.point q)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hdist_le hlim
  have hscale : Tendsto (fun q => dist (C.realScaleFunction (pts q))
      (C.realScaleFunction (A.point q))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hscale_le hlim
  have hbg : Tendsto (fun q => dist (C.realBackgroundFunction (pts q))
      (C.realBackgroundFunction (A.point q))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hbg_le hlim
  exact ⟨PacketRegimeWitness.of_tracking_perturbation A pts hadm hdist hscale hbg,
    hUpts, hadm, hne⟩
