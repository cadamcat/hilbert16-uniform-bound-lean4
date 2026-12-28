import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardCuts
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
/-!
Ready cuts whose real start keeps half a unit from the room start and from
the cut. An eligible member keeps the cut one spare unit before its backstep
and starts before the backstep endpoint or one unit past the room start,
whichever is later.
Source: 03-separation.tex:321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The selected start has a half-unit margin and covers every ready window
from one unit past its left endpoint. Source: 03-separation.tex:91–112,321–433. -/
theorem exists_coupled_ready_cuts_margin_window (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep - 1 ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ a, (A.test i).geometry.commonStart ≤ a →
          (∀ u, a - 1 ≤ u → far.threshold.Ready (A.test i).path u) → start < a + 1) := by
  classical
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base (cutFloor + 1)
  refine ⟨far, hbase, ?_⟩
  intro i
  by_cases heligible : (A.test i).BackstepEligible far.threshold
  · let endpoint := (A.test i).workingAnchor - R.backstep
    have hgeometry : (A.test i).geometry.commonStart = endpoint := (A.test i).geometry_backstep
    have hpath : (A.test i).path.start ≤ endpoint :=
      (A.test i).geometry.path_start.trans hgeometry.le
    have hclock : cutFloor + 1 < endpoint :=
      hfloor i endpoint hpath (heligible.2 endpoint (by dsimp only [endpoint]; linarith))
    let cut := endpoint - 1
    let start := endpoint + 1 / 2
    have hendpoint : start < endpoint + 1 := by dsimp only [start]; linarith
    refine ⟨cut, start, ?_, ?_, ?_, fun _ => ⟨rfl, hendpoint⟩, ?_⟩
    · dsimp only [cut]
      linarith
    · rw [hgeometry]
      dsimp only [start, cut]
      rw [max_eq_left (by linarith : endpoint - 1 ≤ endpoint)]
    · intro u hu
      exact heligible.2 u hu
    · intro a ha _
      rw [hgeometry] at ha
      dsimp only [start]
      linarith
  · let S : Set ℝ := {a | (A.test i).geometry.commonStart ≤ a ∧
      ∀ u, a - 1 ≤ u → far.threshold.Ready (A.test i).path u}
    obtain ⟨readyStart, hreadyStart⟩ :=
      eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
    have hne : S.Nonempty := by
      refine ⟨max (A.test i).geometry.commonStart (readyStart + 1), le_max_left _ _, ?_⟩
      intro u hu
      have := le_max_right (A.test i).geometry.commonStart (readyStart + 1)
      exact hreadyStart u (by linarith)
    have hbdd : BddBelow S := ⟨(A.test i).geometry.commonStart, fun a ha => ha.1⟩
    obtain ⟨a₀, ha₀, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (by norm_num : (0 : ℝ) < 1 / 4))
    have hpath : (A.test i).path.start ≤ a₀ := (A.test i).geometry.path_start.trans ha₀.1
    have hclock : cutFloor + 1 < a₀ := hfloor i a₀ hpath (ha₀.2 a₀ (by linarith))
    refine ⟨a₀ - 1, a₀ + 1 / 2, by linarith,
      add_le_add (max_le ha₀.1 (by linarith)) le_rfl, ha₀.2,
      fun h => (heligible h).elim, ?_⟩
    intro a ha hr
    have := csInf_le hbdd ⟨ha, hr⟩
    linarith

/-- Ready cuts with a half-unit margin from the room start and the cut. -/
theorem exists_coupled_ready_cuts_margin (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep - 1 ∧
          start < max ((A.test i).workingAnchor - R.backstep)
            ((A.test i).geometry.commonStart + 1)) := by
  obtain ⟨far, hbase, hcuts⟩ := exists_coupled_ready_cuts_margin_window base cutFloor
  refine ⟨far, hbase, fun i => ?_⟩
  obtain ⟨cut, start, h₁, h₂, h₃, h₄, -⟩ := hcuts i
  refine ⟨cut, start, h₁, h₂, h₃, fun h => ?_⟩
  rw [(A.test i).geometry_backstep,
    max_eq_right (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))]
  exact h₄ h

end Hilbert16.Separation
