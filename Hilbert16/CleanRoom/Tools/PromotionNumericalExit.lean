import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionSelectedExit
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The negligible-center exit from its original numerical limit

For the exact and inherited negligible modes it suffices to read
the nonzero normalized Taylor limit at the original physical hits.
The inherited leading monomial is then negligible on that selected
clock, where the immediate coarse construction applies.
Source: `05-elimination.tex:836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

namespace PromotionCall

variable (Q : PromotionCall origin)

/-- The nonzero normalized limit is sufficient for the two
nonvisible alternatives, with the original selected transverse
width and the original distinguished scalar. -/
theorem answer_of_original_limit (insert : InsertFloor origin.prepared)
    (room : InitialRoom origin.prepared)
    (nonvisible : ∀ δ, Q.mode ≠ .visible δ) (v : ℕ → ℕ) (hv : StrictMono v)
    (nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero) (G : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (limit : Tendsto (fun a => G a / Q.θ.value (v a) ^ Q.r) atTop (𝓝 c))
    (factor : ∀ᶠ a in atTop,
      Q.X.samples Q.i (Q.clock (v a)) = Q.X.leadingSize Q.i nz (Q.clock (v a)) * G a) :
    answer Q.X Q.i Q.mode := by
  have strict := Q.center.1.2.1.comp hv
  let width := alongFloor Q.θ v hv
  have ask := Q.active.1
  cases mode : Q.mode with
  | zeros =>
    have vanish : asks Q.X Q.i .zeros := mode ▸ ask
    obtain ⟨a,eq,nonzero⟩ := (factor.and (limit.eventually_ne hc)).exists
    have hl : Q.X.leadingSize Q.i nz (Q.clock (v a)) ≠ 0 := Real.exp_ne_zero _
    have hG : G a ≠ 0 := fun h => nonzero (by rw [h,zero_div])
    exact ((mul_ne_zero hl hG) (eq.symm.trans (vanish _))).elim
  | visible δ => exact (nonvisible δ mode).elim
  | coarse δ =>
    have small : asks Q.X Q.i (.coarse δ) := mode ▸ ask
    have transverse : Visible (alongFloor δ (Q.clock ∘ v) strict) width.value := by
      obtain ⟨eq,vanish | ⟨δ',hs,kind,vis⟩⟩ := Q.transverse
      · rw [mode] at vanish; cases vanish
      · have same : δ' = δ := by
          rcases kind with h | h
          · exact (nonvisible δ' h).elim
          · exact Mode.coarse.inj (h.symm.trans mode)
        subst δ'
        obtain ⟨N,hN,bound⟩ := vis
        refine ⟨N,hN,?_⟩
        filter_upwards [hv.tendsto_atTop.eventually bound] with a ha
        change δ.value (Q.clock (v a)) ^ N ≤ |Q.θ.value (v a)|
        rw [eq,abs_abs]
        exact ha
    have negligible := VisibleCenter.leading_negligible_of_promoted_limit
      width.positive transverse hc limit factor
        (negligible_reindex (show FloorNegligible δ (Q.X.samples Q.i) from small) (Q.clock ∘ v) strict)
    let t := (Q.clock ∘ v) ∘ Nat.succ
    have succStrict : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
    have ht : StrictMono t := strict.comp succStrict
    have positive : 0 < t 0 := (Nat.zero_le ((Q.clock ∘ v) 0)).trans_lt (strict Nat.zero_lt_one)
    apply coarse_of_selected_leading Q.available.1 Q.available.2.1 insert room Q.X Q.i δ t ht positive
    intro newNZ
    exact negligible_reindex negligible Nat.succ succStrict

end PromotionCall

/-- A nonzero real sequence can be restricted to a cofinal sequence
with a fixed signed ratio to its absolute value. -/
theorem signed_absolute_selection (w : ℕ → ℝ) (nz : ∀ a, w a ≠ 0) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ c : ℝ, c ≠ 0 ∧ ∀ a, w (s a) / |w (s a)| = c := by
  by_cases positive : ∃ᶠ a in atTop, 0 < w a
  · obtain ⟨s,hs,pos⟩ := extraction_of_frequently_atTop positive
    exact ⟨s,hs,1,one_ne_zero,fun a => by rw [abs_of_pos (pos a),div_self (nz _)]⟩
  · have negative : ∀ᶠ a in atTop, w a < 0 := by
      filter_upwards [not_frequently.mp positive] with a ha
      exact lt_of_le_of_ne (le_of_not_gt ha) (nz a)
    obtain ⟨N,hN⟩ := eventually_atTop.mp negative
    let s (a : ℕ) := a+N
    refine ⟨s,fun _ _ h => Nat.add_lt_add_right h _,-1,by norm_num,fun a => ?_⟩
    rw [abs_of_neg (hN _ (Nat.le_add_left _ _)),div_neg,div_self (nz _)]

#print axioms PromotionCall.answer_of_original_limit
#print axioms signed_absolute_selection

end Hilbert16.CleanRoom.InductionCases
