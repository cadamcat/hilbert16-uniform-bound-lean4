import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.ReadyCutsBounded
/-! # Ready cuts for the outer proxies

The rate comparisons pay the cut floor. Only the bound on anchor-clock
comparisons enters the relative distance to a late working anchor.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

theorem exists_coupled_ready_cuts_margin_window_clockWithin (base : CoupledFarThreshold G) (cutFloor : ℝ)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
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
  obtain ⟨far, farClock, hbase, hfloor⟩ := exists_coupled_threshold_real_floor_clockWithin base clock (cutFloor + 1)
  refine ⟨far, farClock, hbase, ?_⟩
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


theorem exists_coupled_ready_cuts_bounded_window_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) (cutFloor : ℝ)
    {v : ℝ} (clock : ClockValuesAtMost base.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K T : ℝ), ClockValuesAtMost far.threshold v ∧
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
  obtain ⟨far, farClock, hbase, hcuts⟩ := exists_coupled_ready_cuts_margin_window_clockWithin base cutFloor clock
  have onset : ∃ T : ℝ, 0 < p.val → ∀ i u, (A.test i).geometry.commonStart ≤ u → T ≤ u →
      (∀ e ∈ far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 ≤ u) →
      far.threshold.Ready (A.test i).path u := by
    by_cases hp : 0 < p.val
    · obtain ⟨T, hT⟩ := Q.forward_ready hp far.threshold far.expressions
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  obtain ⟨T, hT⟩ := onset
  let V := max 0 v
  have hV0 : 0 ≤ V := le_max_left _ _
  refine ⟨far, V + 2, T + 2, farClock, hbase, fun i => ?_⟩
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
    (fun e he heClock => by linarith [(farClock e he heClock).trans (le_max_right 0 v)]))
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


#print axioms exists_coupled_ready_cuts_margin_window_clockWithin
#print axioms exists_coupled_ready_cuts_bounded_window_clockWithin

end Hilbert16.CleanRoom
