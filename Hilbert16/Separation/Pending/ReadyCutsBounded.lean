import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.ReadyCutsMargin
/-!
# Forward cuts a bounded distance after the working anchors

At a positive coupling depth the family's forward readiness gives one far position from which a threshold
over the family's expressions is ready on every member, past the member's own start and past the positions of the
threshold's anchor-clock comparisons. Starting a window one unit beyond these puts every selected start within two
units after the later of the far position and a fixed distance after the working anchor (the largest value of the
threshold, which covers its clock comparisons): the narrowings of the proxy construction then start within one
allowance of the anchors once the anchors are far.
Source: 03-separation.tex:91–112,321–433,1380–1392.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Uniform forward readiness bounds the start of every chosen cut, at positive depth, by the later of a
far position and a fixed offset from the working anchor. Source: 03-separation.tex:1380–1392. -/
theorem exists_coupled_ready_cuts_bounded_window (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ (far : CoupledFarThreshold G) (K T : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start ∧
        (0 < p.val → start ≤ max ((A.test i).workingAnchor + K) T) ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep - 1 ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ a, (A.test i).geometry.commonStart ≤ a →
          (∀ u, a - 1 ≤ u → far.threshold.Ready (A.test i).path u) → start < a + 1) := by
  obtain ⟨far, hbase, hcuts⟩ := exists_coupled_ready_cuts_margin_window base cutFloor
  have onset : ∃ T : ℝ, 0 < p.val → ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      far.threshold.Ready (A.test i).path u := by
    by_cases hp : 0 < p.val
    · obtain ⟨T, hT⟩ := Q.forward_ready hp far.threshold far.expressions
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  obtain ⟨T, hT⟩ := onset
  set V := far.threshold.largestValue with hV
  have hV0 : 0 ≤ V := far.threshold.largestValue_nonneg
  refine ⟨far, V + 2, T + 2, hbase, fun i => ?_⟩
  obtain ⟨cut, start, h₁, h₂, h₃, h₄, hw⟩ := hcuts i
  refine ⟨cut, start, h₁, h₂, ?_, h₃, h₄, hw⟩
  intro hp
  set a := max (max ((A.test i).geometry.commonStart + 1) (T + 1))
    ((A.test i).path.anchor + V + 1) with ha
  have ha₁ : (A.test i).geometry.commonStart + 1 ≤ a :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have ha₂ : T + 1 ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha₃ : (A.test i).path.anchor + V + 1 ≤ a := le_max_right _ _
  have hstart := hw a (by linarith) (fun u hu => hT hp i u (by linarith) (by linarith)
    (fun e he _ => by linarith [far.threshold.le_largestValue he]))
  have hcw := (A.test i).commonStart_lt_workingAnchor
  have haw := (A.test i).working_anchor_after_tuning
  have hfinal : a + 1 ≤ max ((A.test i).workingAnchor + (V + 2)) (T + 2) := by
    rcases le_total (max ((A.test i).geometry.commonStart + 1) (T + 1))
        ((A.test i).path.anchor + V + 1) with hle | hle
    · rw [ha, max_eq_right hle]
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [ha, max_eq_left hle]
      rcases le_total ((A.test i).geometry.commonStart + 1) (T + 1) with hle' | hle'
      · rw [max_eq_right hle']
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left hle']
        exact le_trans (by linarith) (le_max_left _ _)
  linarith

/-- At a positive depth, ready cuts above a floor with half-unit start margins whose real starts lie
within one allowance after the working anchors once these are far.
Source: 03-separation.tex:91–112,321–433,1380–1392. -/
theorem exists_coupled_ready_cuts_bounded (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ (far : CoupledFarThreshold G) (K T : ℝ),
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start ∧
        start ≤ max ((A.test i).workingAnchor + K) T ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep - 1 ∧
          start < max ((A.test i).workingAnchor - R.backstep)
            ((A.test i).geometry.commonStart + 1)) := by
  obtain ⟨far, K, T, hbase, hcuts⟩ := exists_coupled_ready_cuts_bounded_window Q base cutFloor
  refine ⟨far, K, T, hbase, fun i => ?_⟩
  obtain ⟨cut, start, h₁, h₂, h₃, h₄, h₅, -⟩ := hcuts i
  refine ⟨cut, start, h₁, h₂, h₃ hp, h₄, fun h => ?_⟩
  rw [(A.test i).geometry_backstep,
    max_eq_right (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))]
  exact h₅ h

end Hilbert16.Separation
