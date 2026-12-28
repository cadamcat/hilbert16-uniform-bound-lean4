import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameRawSource
/-! # Coverage of original cohort tests away from an exact start restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s a : ℝ}

private theorem ownerRegion_after_start (cut : PacketTestStartRestriction T U s a)
    (sign : Bool) (j : Fin m) (r : PacketRegion) {z : ℂ}
    (inside : z ∈ T.ownerRegion sign j r) (late : s < z.re) :
    z ∈ U.ownerRegion sign j r := by
  cases r
  · change z ∈ (U.geometry.room sign j).belowSide
    change z ∈ (T.geometry.room sign j).belowSide at inside
    exact ⟨by rw [cut.domains]; exact ⟨inside.1, late⟩,
      by rw [(cut.rooms sign j).2.2.1]; exact inside.2⟩
  · change z ∈ (U.geometry.room sign j).collar
    rw [cut.collars]
    exact ⟨inside, late⟩
  · change z ∈ (U.geometry.room sign j).fringe
    rw [cut.fringes]
    exact ⟨inside, late⟩

private theorem requested_main_domain {core : PacketCore (FlagLift F) F n b}
    (eval : PacketEvaluation core U) (sign : Bool) (α : PacketLabel m)
    {z : ℂ} (window : U.InWindow eval.coverageThreshold z.re)
    (demand : U.MainDemandAt R sign α z) : z ∈ eval.domain sign α := by
  rcases demand with ⟨j, p, rfl, requested, inside⟩ | ⟨use, requested, background, side, label, own, inside⟩
  · exact eval.requested_band sign j p requested ⟨inside, window⟩
  · subst sign
    subst α
    have request := eval.requested_domains use requested
    simp only [background] at request
    exact request own ⟨inside, window⟩

/-- A cohort member's evaluation on an exact later restriction supplies raw
coverage of the original test beyond one extra logarithm comparison.
Source: `03-separation.tex:91–112,142–147`, `04-calculus.tex:46–77,90–158`. -/
theorem chartRawCovered_of_exact_startEvaluation
    {core : PacketCore (FlagLift F) F n b}
    (source : ChartFrameRawSource E core) (cut : PacketTestStartRestriction T U s a)
    (eval : PacketEvaluation core U) :
    ∃ H : RateThreshold m, ChartRawCovered core.toPacketAtlas T H ∧
      ∀ᶠ u in atTop, H.Ready T.path u := by
  let floor := max s (U.workingAnchor - R.backstep) + 1
  let clock : RateExpression m × ℝ := (.logarithm T.path.smallestNode, Real.exp floor)
  let H : RateThreshold m := ⟨clock :: eval.coverageThreshold.comparisons⟩
  have earlier : ∀ᶠ u in atTop, eval.coverageThreshold.Ready T.path u := by
    rw [← cut.path]
    exact eval.coverage_ready
  have eventual : ∀ᶠ u in atTop, H.Ready T.path u := by
    filter_upwards [earlier, eventually_ge_atTop floor, eventually_gt_atTop T.path.start] with u hu hf hp
    intro e belongs
    rcases List.mem_cons.mp belongs with same | prior
    · subst e
      change Real.exp floor ≤ T.path.referenceLog T.path.smallestNode u
      rw [T.path.smallest_log u hp]
      exact Real.exp_le_exp.mpr hf
    · exact hu e prior
  refine ⟨H, ?_, eventual⟩
  intro sign α z ready demand
  have pathStarted : T.path.start < z.re := by
    rcases demand with ⟨j, p, _, _, inside⟩ | ⟨use, _, _, _, _, _, inside⟩
    · exact T.path_backstep.trans_lt (T.cut_lt_re_of_mem_room
        (T.ownerRegion_subset_domain sign j .band inside))
    · exact T.path_backstep.trans_lt (T.cut_lt_re_of_mem_room
        (T.ownerRegion_subset_domain use.sign use.owner use.region inside))
  have clockReady := ready.2 clock (List.mem_cons_self ..)
  change Real.exp floor ≤ T.path.referenceLog T.path.smallestNode z.re at clockReady
  rw [T.path.smallest_log z.re pathStarted] at clockReady
  have above := Real.exp_le_exp.mp clockReady
  have start : s < z.re := by dsimp [floor] at above; linarith [le_max_left s (U.workingAnchor - R.backstep)]
  have Uready : eval.coverageThreshold.Ready U.path z.re := by
    rw [cut.path]
    exact fun e he => ready.2 e (List.mem_cons_of_mem _ he)
  have window : U.InWindow eval.coverageThreshold z.re := by
    refine ⟨?_, Uready⟩
    dsimp [floor] at above
    linarith [le_max_right s (U.workingAnchor - R.backstep)]
  have demandU : U.MainDemandAt R sign α z := by
    rcases demand with ⟨j, p, label, wanted, inside⟩ |
      ⟨use, wanted, background, side, label, own, inside⟩
    · exact Or.inl ⟨j, p, label, wanted, ownerRegion_after_start cut sign j .band inside start⟩
    · exact Or.inr ⟨use, wanted, background, side, label, own,
        ownerRegion_after_start cut use.sign use.owner use.region inside start⟩
  obtain ⟨represented, _⟩ := (eval.raw sign α).sample_representative
    (requested_main_domain eval sign α window demandU)
  have hit : T.input z ∈ (core.raw sign α).domain represented.representative :=
    cut.input ▸ represented.contains
  rcases source with ⟨d, K, model, input, word, array, J, hm, rfl, copies⟩
  exact copies sign α represented.representative _ (T.input z) hit

#print axioms chartRawCovered_of_exact_startEvaluation

end Hilbert16.RawPackets
