import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Synchronization of the floor, actual samples and reference records -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

/-- A selected mode concerns the actual history on the chosen
subsequence, keeping its ordinary dimension and input functions.
Source: `05-elimination.tex:43–48,593–605`. -/
def Endpoint.select (E : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s) :
    Endpoint source :=
  (StageHistory.mk E.history.oldFree (.subsequence E.history.chain s hs)).endpoint

theorem Endpoint.samples_select (E : Endpoint source) (i : Fin (E.d + 1))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    (E.select s hs).samples i = E.samples i ∘ s := rfl

theorem Endpoint.select_index (E : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s) :
    (E.select s hs).index = E.index ∘ s := rfl

/-- Apply the two quantitative arms even when the original
sequence has no uniform mode. One selection is used for both
the floor and the scalar. Source: `05-elimination.tex:593–605,628–649`. -/
theorem quantitative_alternative (X : Endpoint source)
    (assertion : EliminationAssertion source X.n) (i : Fin (X.d + 1)) (δ : NumericalWidth) :
    (FloorNegligible δ (X.samples i) ∧ CoarseOutput X i δ) ∨
    ∃ (s : ℕ → ℕ) (hs : StrictMono s), Visible (alongFloor δ s hs) ((X.select s hs).samples i) ∧
      VisibleOutput (X.select s hs) i := by
  rcases floor_alternative δ (X.samples i) with small | ⟨s,hs,vis⟩
  · exact Or.inl ⟨small, (assertion X rfl i).2.2 δ small⟩
  · exact Or.inr ⟨s, hs, vis, (assertion (X.select s hs) rfl i).2.1 (alongFloor δ s hs) vis⟩

theorem Segment.clock_strict (B : Segment X I V) : StrictMono B.clock := by
  rcases B.initial with ⟨_,_,eq⟩ | ⟨h,_⟩
  · rw [eq]
    exact strictMono_id
  · exact h.1.1

namespace FloorPlan

variable (R : FloorPlan I) (B : Segment X I V) (δ : NumericalWidth)

def logSize (a : ℕ) : ℝ :=
  (match R.remainder with
  | none => 0
  | some (c,v) => c + ∑ j, v j * R.extension.flag.ordinary a j) +
    ∑ i, R.exponent i * R.extension.flag.sequence.scale a i

theorem value_logSize (a : ℕ) : R.value a = Real.exp (-(R.logSize a)) := by
  unfold logSize value unit
  cases R.remainder <;> simp only [zero_add, one_mul, neg_add, Real.exp_add]

/-- Expanding the logarithm at the selected physical input and
the reference records produces a realization of that floor.
Source: `05-elimination.tex:593–605,836–845,985–1016`. -/
theorem realizes_of_expansion
    (expansion : ∀ᶠ a in atTop,
      R.logSize a = -Real.log (δ.value (B.clock (R.extension.subsequence a)))) :
    R.Realizes B δ := by
  have eq : R.value =ᶠ[atTop] (δ.value ∘ B.clock ∘ R.extension.subsequence) := by
    filter_upwards [expansion] with a ha
    rw [R.value_logSize, ha, neg_neg, Real.exp_log (δ.positive _)]
    rfl
  refine ⟨(δ.tends_zero.comp (B.clock_strict.comp R.extension.strictMono).tendsto_atTop).congr'
    eq.symm, 1, 1, one_pos, one_pos, ?_⟩
  filter_upwards [eq] with a ha
  simp only [ha, Function.comp_apply, one_mul, le_refl, and_self]

end FloorPlan

#print axioms quantitative_alternative
#print axioms FloorPlan.realizes_of_expansion

end Hilbert16.CleanRoom
