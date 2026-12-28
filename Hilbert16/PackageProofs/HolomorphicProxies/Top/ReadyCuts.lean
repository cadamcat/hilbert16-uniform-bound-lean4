import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
/-!
# Ready cuts retaining the backstep window

The common threshold precedes every member. A member's cut and later start
retain its requested backstep window, from one unit past its start,
whenever that member is eligible.
Source: 03-separation.tex:91–112,321–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Common numerical readiness permits cuts above any fixed real floor.
For eligible members a cut is exactly one spare unit before the backstep,
and its later start lies less than one unit past the window start. Every
member's start lies less than one unit past each admissible window start: a
point from the common start on, with readiness from one unit before it. -/
theorem exists_coupled_ready_cuts_window (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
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
    refine ⟨cut, start, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, hendpoint⟩, ?_⟩
    · dsimp only [cut]
      linarith
    · rw [hgeometry]
      dsimp only [start]
      linarith
    · dsimp only [cut, start]
      linarith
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
    refine ⟨a₀ - 1, a₀ + 1 / 2, by linarith, by linarith [ha₀.1], by linarith, ha₀.2,
      fun h => (heligible h).elim, ?_⟩
    intro a ha hr
    have := csInf_le hbdd ⟨ha, hr⟩
    linarith

/-- Common numerical readiness permits cuts above any fixed real floor.
For eligible members a cut is exactly one spare unit before the backstep,
and its later start lies less than one unit past the window start. -/
theorem exists_coupled_ready_cuts (base : CoupledFarThreshold G) (cutFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ cut start : ℝ,
        cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep - 1 ∧
          start < (A.test i).workingAnchor - R.backstep + 1) := by
  obtain ⟨far, hbase, hcuts⟩ := exists_coupled_ready_cuts_window base cutFloor
  refine ⟨far, hbase, fun i => ?_⟩
  obtain ⟨cut, start, h₁, h₂, h₃, h₄, h₅, -⟩ := hcuts i
  exact ⟨cut, start, h₁, h₂, h₃, h₄, h₅⟩

end Hilbert16.PackageProofs.HolomorphicProxies
