import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.UniformFamilies
/-! # The bound of the clocks of a forward reply

A forward reply pays its bounds at the cut when the rate and gap
comparisons hold there. On a certified family there are late members at
whose cuts both sets of comparisons hold. Thus any clock comparison of the
actual reply has a bound from the offset of its working anchor.
Source: `03-separation.tex:91–112,1335–1392`; `04-calculus.tex:46–77,101–122`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ}

/-- The clock of any threshold paid at the forward targets is bounded by the
common working-anchor offset minus the request's backstep. -/
theorem clockValuesAtMost_of_forwardTargets (forward : A.UniformClockFreeThresholds)
    {far H : RateThreshold m} (common : CommonFar A far)
    (boundsReady : ∀ i z, ForwardTarget A far i z → H.Ready (A.test i).path z.re)
    {M : ℝ} (offset : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + M) :
    ClockValuesAtMost H (M - R.backstep) := by
  classical
  let rates := A.threshold.comparisons.filter (fun e => decide e.1.ClockFree)
  let gate : RateThreshold m := ⟨rates ++ far.comparisons⟩
  have clockFree : gate.ClockFree := by
    intro comparison he
    rcases List.mem_append.mp he with mine | theirs
    · exact of_decide_eq_true (List.mem_filter.mp mine).2
    · exact common.clockFree comparison theirs
  have named : familyGate A gate := by
    intro comparison he
    rcases List.mem_append.mp he with mine | theirs
    · exact ⟨comparison, (List.mem_filter.mp mine).1, rfl⟩
    · exact common.expressions comparison theirs
  obtain ⟨N, ready⟩ := forward gate clockFree named (R.backstep + 1) le_rfl
  let cut := (A.test N).workingAnchor - R.backstep
  have atCut : gate.Ready (A.test N).path cut := ready N le_rfl cut (by dsimp only [cut]; linarith)
  have rateCut : RateReady A.threshold (A.test N).path cut := by
    intro comparison he rate
    exact atCut comparison (List.mem_append_left _ (List.mem_filter.mpr ⟨he, decide_eq_true rate.clockFree⟩))
  have farCut : far.Ready (A.test N).path cut :=
    fun d hd => atCut d (List.mem_append_right _ hd)
  have bound := boundsReady N (cut : ℂ) ⟨by simp [cut], by simpa using rateCut, by simpa using farCut⟩
  intro e he clock
  have h := bound e he
  rw [clock] at h
  simp only [Complex.ofReal_re, RateExpression.eval] at h
  dsimp only [cut] at h
  linarith [offset N]

#print axioms clockValuesAtMost_of_forwardTargets

end Hilbert16.CleanRoom
