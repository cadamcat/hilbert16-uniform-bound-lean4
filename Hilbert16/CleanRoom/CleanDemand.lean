import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DeeperRequest
import Hilbert16.CleanRoom.TransitionChoice
import Hilbert16.CleanRoom.TrimTransition
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The prepared input transition on each set of retained targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {t : PacketTest F n b Q}

/-- At the higher budget, use the actual finite truncation
and its differentiated cleaned formula. Its region may be any
set containing the target point.
Source: `04-calculus.tex:46–77,95–109,494–537`. -/
def cleanedInputAt {L : PacketRequest m n k b} (P : PlannedPacketRequest C L)
    (E : PacketEvaluation C t) (u : TransitionRequest m)
    (r : ℕ) (z : ℂ) (B : ℝ) : Prop :=
  let v := deeperInput u
  let T := (((t.geometry.determination u.sign u.band).scale u.band z).re)
  ∃ hit : v ∈ P.working.transitions,
    let S := P.truncation v hit
    ∃ region : Set ℂ, z ∈ region ∧
    ∃ V : FormulaEvaluation E (cleanedTransitionFormula C v S.terms) region,
    ∀ w : List (ComplexDerivativeSlot (n+k)), w.length ≤ r →
      ‖V.jet w z‖ ≤ B * Real.exp (-v.budget * T)

theorem deeperInput_paid (ref : (deeperRequest R).Refines Q)
    (u : TransitionRequest m) (hu : u ∈ R.transitions) (zero : u.prefixValues = 0) :
    deeperInput u ∈ Q.transitions :=
  ref.2.2.2.2.2.2.1 _ (deeperRequest_mem.mpr (.inr ⟨u,hu,zero,rfl⟩))

theorem cleanedInputAt_of_plan {P : PlannedPacketRequest C Q} {ι : Type}
    {tests : ControlledPacketTests F b P.working ι}
    {E : ∀ i, PacketEvaluation C (tests.test i)}
    (clean : CleanedZeroPrefixFamily P tests E)
    (ref : (deeperRequest R).Refines P.working)
    {r : ℕ} (depth : jetWords (n+k) r ⊆ P.working.derivatives)
    (i : ι) (u : TransitionRequest m) (hu : u ∈ R.transitions)
    (zero : u.prefixValues = 0) {z : ℂ}
    (hz : z ∈ ((tests.test i).geometry.room u.sign u.band).fringe)
    (anchor : (tests.test i).workingAnchor ≤ z.re)
    (ready : clean.threshold.Ready (tests.test i).path z.re) :
    cleanedInputAt P (E i) u r z clean.constant := by
  have hit := deeperInput_paid ref u hu zero
  refine ⟨hit,_,?_,
    clean.transition i _ hit zero,?_⟩
  · exact ⟨hz,(sub_le_self _ P.working.backstep_nonnegative).trans anchor,ready⟩
  intro w hw
  exact clean.estimate i _ hit zero w (depth (mem_jetWords.mpr hw)) z hz anchor ready

theorem letterLoss_half {p : ℕ} (pos : 0 < p) : letterLoss p ≤ 1/2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast pos
  unfold letterLoss
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

#print axioms deeperInput_paid
#print axioms cleanedInputAt_of_plan
#print axioms letterLoss_half

end Hilbert16.CleanRoom.Calculation
