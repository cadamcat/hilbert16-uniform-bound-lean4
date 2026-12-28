import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
/-! # Actual finite action-ratio parameters selected before a fast cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionNonclockBox : Set (ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension) :=
  Icc (-C.amplitude) C.amplitude ×ˢ (closedBall 0 C.amplitude ×ˢ
    (Icc (-C.amplitude) C.amplitude ×ˢ closedBall S.parameterCenter C.parameterSlack))

theorem additiveAActionNonclockBox_compact : IsCompact (additiveAActionNonclockBox C) :=
  isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))

def additiveAActionSlowParameters (x : Space a) : Space (S.ordinaryDimension + S.slow.count + 2) :=
  slowActionParameter (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1
    (C.layout x).2.2.1 (additiveAActionLength C x / (C.layout x).1)

theorem slowActionParameter_tendsto {p s : ℕ}
    {η : ℕ → Space p} {χ : ℕ → Space s} {δ M : ℕ → ℝ}
    {η₀ : Space p} {χ₀ : Space s} {δ₀ M₀ : ℝ}
    (hη : Tendsto η atTop (𝓝 η₀)) (hχ : Tendsto χ atTop (𝓝 χ₀))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) (hM : Tendsto M atTop (𝓝 M₀)) :
    Tendsto (fun n => slowActionParameter (η n) (χ n) (δ n) (M n)) atTop
      (𝓝 (slowActionParameter η₀ χ₀ δ₀ M₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [slowActionParameter, Fin.append_left] using tendsto_pi_nhds.mp hη i
    · simpa only [slowActionParameter, Fin.append_left, Fin.append_right] using tendsto_pi_nhds.mp hχ i
  · fin_cases i
    · simpa [slowActionParameter] using hδ
    · simpa [slowActionParameter] using hM

/-- Original admission and a finite old clock-ratio limit produce the
actual limiting slow tuple on one strict subsequence. This choice precedes
every source radius, fast cut and derivative request. The action damping
diverges on this same subsequence. Source: 10-terminal.tex:333–347,530–555;
11-counting.tex:724–767. -/
theorem additiveA_selected_action_parameters
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (ratio : ℝ) (hratio : Tendsto
      (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 ratio)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ p : ℝ × Space S.slow.count × ℝ × Space S.ordinaryDimension,
        p ∈ additiveAActionNonclockBox C ∧ |p.1| < 1 / 4 ∧
        ‖p.2.2.2 - S.parameterCenter‖ < S.parameterRadius ∧ 0 ≤ ratio - 1 ∧
        Tendsto (fun n => (C.layout (sequence (σ n))).2.2) atTop (𝓝 p) ∧
        Tendsto (fun n => additiveAActionSlowParameters C (sequence (σ n))) atTop
          (𝓝 (slowActionParameter p.2.2.2 p.2.1 p.1 (ratio - 1))) ∧
        Tendsto (fun n => additiveAActionLength C (sequence (σ n))) atTop atTop := by
  have hq (n : ℕ) := (additiveAAction_admitted C (admitted n)).1
  have hQ (n : ℕ) : 4 * (C.layout (sequence n)).1 < (C.layout (sequence n)).2.1 :=
    ((C.admitted _).mp (admitted n)).2.1
  have hr : 4 ≤ ratio := ge_of_tendsto hratio (Eventually.of_forall fun n =>
    (le_div_iff₀ (hq n)).mpr (by simpa only [mul_comm] using (hQ n).le))
  have hM : Tendsto (fun n => additiveAActionLength C (sequence n) / (C.layout (sequence n)).1)
      atTop (𝓝 (ratio - 1)) := by
    simpa only [additiveAActionLength, sub_div, div_self (hq _).ne'] using hratio.sub_const 1
  have hT : Tendsto (fun n => additiveAActionLength C (sequence n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp only [additiveAActionLength]; linarith [hq n, hQ n]) large
  have inside (n : ℕ) : (C.layout (sequence n)).2.2 ∈ additiveAActionNonclockBox C := by
    have h := (C.admitted _).mp (admitted n)
    refine ⟨abs_le.mp h.2.2.1.le, ?_, abs_le.mp h.2.2.2.2.1.le, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact h.2.2.2.1.le
    · rw [mem_closedBall, dist_eq_norm]
      exact h.2.2.2.2.2.le
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := (additiveAActionNonclockBox_compact C).tendsto_subseq inside
  have hδ := (continuous_fst.tendsto p).comp hlimit
  have hχ := ((continuous_fst.comp continuous_snd).tendsto p).comp hlimit
  have hη := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto p).comp hlimit
  have hδsmall : |p.1| < 1 / 4 := (abs_le.mpr hp.1).trans_lt
    ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hηsmall : ‖p.2.2.2 - S.parameterCenter‖ < S.parameterRadius := by
    have h := hp.2.2.2
    rw [mem_closedBall, dist_eq_norm] at h
    exact h.trans_lt C.parameterSlack_small
  refine ⟨σ, hσ, p, hp, hδsmall, hηsmall, by linarith only [hr], hlimit, ?_, hT.comp hσ.tendsto_atTop⟩
  exact slowActionParameter_tendsto hη hχ hδ (hM.comp hσ.tendsto_atTop)

end Hilbert16.RawPackets
