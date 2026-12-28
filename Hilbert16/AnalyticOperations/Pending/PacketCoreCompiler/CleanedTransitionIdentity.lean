import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketDesign.DerivativeCore
/-! # Exact zero-child isolation in the actual cleaned transition -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The finite Leibniz convolution of the current weight and the original
raw child, before substituting the path. -/
def weightedRawChildJet (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun uv => transitionWeightJet E sign j a uv.1 z *
    (E.raw sign (PacketLabel.child j α a)).jet uv.2 z).sum

/-- The zero-weight convolution is exactly the original zero-child jet. -/
theorem weightedRawChildJet_zero (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    weightedRawChildJet E sign j α 0 word z =
      (E.raw sign (PacketLabel.child j α 0)).jet word z :=
  wordSplits_transitionWeightJet_zero E sign j word z
    (fun w => (E.raw sign (PacketLabel.child j α 0)).jet w z)

/-- Raw absence is literal local zero, hence kills every actual independent
evaluation jet wherever that evaluation is defined. -/
theorem absent_child_evaluation_jet (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (ha : a ∉ C.tree.children sign j α)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.child j α a)) :
    (E.raw sign (PacketLabel.child j α a)).jet word z = 0 := by
  obtain ⟨W, r, _, hzW, _, hlocal⟩ :=
    (E.raw sign (PacketLabel.child j α a)).locally_represented z hz
  rw [(hlocal z ⟨hzW, hz⟩).2 word]
  exact (Hilbert16.PacketDesign.complexIndependentJet_eqOn
    ((C.raw sign (PacketLabel.child j α a)).domain_open r)
    (fun x hx => C.absent_raw sign j α a ha r x hx) word
    (hlocal z ⟨hzW, hz⟩).1).trans
      (congrFun (Hilbert16.PacketDesign.complexIndependentJet_zero word) (T.input z))

/-- At a proper transition, the zero child is literally the next
zero-prefix label of the same raw atlas. -/
theorem zero_child_label_next (j : Fin m) (h : j.val + 1 < m) :
    PacketLabel.child j 0 0 =
      (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩ : PacketLabel m) := by
  have coordinates : Fin.snoc (0 : Space j.val) (0 : ℝ) = (0 : Space (j.val + 1)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro a; simp
  exact congrArg (fun α : Space (j.val + 1) =>
    (⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) coordinates

/-- Removing negative terms leaves the actual zero child and a finite
strictly positive sum. A missing zero term has zero actual jet by absence. -/
theorem nonnegative_transition_increment_jet (E : PacketEvaluation C T)
    (t : TransitionRequest m)
    (S : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hbudget : 0 ≤ t.budget) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz0 : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z -
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet word z =
      transitionRemainderJet E t (S.terms.filter (0 ≤ ·)) word z +
        ∑ a ∈ S.terms.filter (0 < ·),
          weightedRawChildJet E t.sign t.band t.prefixValues a word z := by
  classical
  let f : ℝ → ℂ := fun a => weightedRawChildJet E t.sign t.band t.prefixValues a word z
  have hsum : ∑ a ∈ S.terms.filter (0 ≤ ·), f a =
      f 0 + ∑ a ∈ S.terms.filter (0 < ·), f a := by
    by_cases hzero : 0 ∈ S.terms
    · have hsets : S.terms.filter (0 ≤ ·) = insert 0 (S.terms.filter (0 < ·)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hnonneg⟩
          by_cases ha0 : a = 0
          · exact Or.inl ha0
          · exact Or.inr ⟨ha, lt_of_le_of_ne hnonneg (Ne.symm ha0)⟩
        · rintro (rfl | ⟨ha, hpos⟩)
          · exact ⟨hzero, le_rfl⟩
          · exact ⟨ha, hpos.le⟩
      rw [hsets, Finset.sum_insert (by simp)]
    · have habsent : 0 ∉ C.tree.children t.sign t.band t.prefixValues := by
        intro ha
        exact hzero ((S.exact_terms 0).mpr ⟨ha, lt_of_le_of_lt hbudget S.deeper⟩)
      have hf0 : f 0 = 0 := (weightedRawChildJet_zero E _ _ _ word z).trans
        (absent_child_evaluation_jet E _ _ _ 0 habsent word hz0)
      have hsets : S.terms.filter (0 ≤ ·) = S.terms.filter (0 < ·) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hnonneg⟩
          have hne : a ≠ 0 := by rintro rfl; exact hzero ha
          exact ⟨ha, lt_of_le_of_ne hnonneg (Ne.symm hne)⟩
        · exact fun ⟨ha, hpos⟩ => ⟨ha, hpos.le⟩
      rw [hsets, hf0, zero_add]
  have hzero := weightedRawChildJet_zero E t.sign t.band t.prefixValues word z
  change _ = ((E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z -
    ∑ a ∈ S.terms.filter (0 ≤ ·), f a) + ∑ a ∈ S.terms.filter (0 < ·), f a
  rw [hsum]
  rw [← hzero]
  ring

/-- The cleaned family's own formula and jets give the exact endpoint
increment, with every retained positive raw child on the same admitted fringe.
Source: 04-calculus.tex:95–109,141–158,288–313. -/
theorem cleaned_transition_increment_jet {ι : Type}
    (P : PlannedPacketRequest C R) (tests : ControlledPacketTests F b P.working ι)
    (E : ∀ p, PacketEvaluation C (tests.test p))
    (cleanup : CleanedZeroPrefixFamily P tests E) (p : ι)
    (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
    (hzero : t.prefixValues = 0) (hbudget : 0 ≤ t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (tests.test p).admittedRegion cleanup.threshold t.sign t.band .fringe)
    (hz0 : z ∈ (E p).domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    ((E p).raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet word z -
        ((E p).raw t.sign (PacketLabel.child t.band t.prefixValues 0)).jet word z =
      (cleanup.transition p t ht hzero).jet word z +
        ∑ a ∈ (P.truncation t ht).terms.filter (0 < ·),
          weightedRawChildJet (E p) t.sign t.band t.prefixValues a word z := by
  rcases t with ⟨sign, j, α, budget⟩
  change α = 0 at hzero
  subst α
  have hjet := transitionFormula_jet_eq_on (E := E p) ⟨sign, j, 0, budget⟩
    ((P.truncation ⟨sign, j, 0, budget⟩ ht).terms.filter (0 ≤ ·))
    (D := (tests.test p).admittedRegion cleanup.threshold sign j .fringe)
    (fun _ h => h.1) (cleanup.transition p ⟨sign, j, 0, budget⟩ ht rfl) word hz
  rw [hjet]
  exact nonnegative_transition_increment_jet (E p) ⟨sign, j, 0, budget⟩
    (P.truncation ⟨sign, j, 0, budget⟩ ht) hbudget word hz0

end Hilbert16.AnalyticOperations
