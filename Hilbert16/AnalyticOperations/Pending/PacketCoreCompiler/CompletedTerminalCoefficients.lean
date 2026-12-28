import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CoefficientRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalFormulaRooms
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalRawCoefficient
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalSources
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal compatibility of completed raw Taylor fibers -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

private theorem completed_sum_eventuallyEq {α X : Type*} {l : Filter X}
    (small large : Finset α) (hsub : small ⊆ large) (f : α → X → ℂ)
    (hzero : ∀ a ∈ large, a ∉ small → f a =ᶠ[l] (fun _ => 0)) :
    (fun x => ∑ a ∈ large, f a x) =ᶠ[l] (fun x => ∑ a ∈ small, f a x) := by
  classical
  have hall : ∀ᶠ x in l, ∀ a ∈ large, a ∉ small → f a x = 0 := by
    apply (eventually_all_finset large).mpr
    intro a ha
    by_cases hs : a ∈ small
    · exact Eventually.of_forall fun _ hn => (hn hs).elim
    · filter_upwards [hzero a ha hs] with x hx _
      exact hx
  filter_upwards [hall] with x hx
  exact (Finset.sum_subset hsub fun a ha hn => hx a ha hn).symm

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- All original formal coefficient words remain in the completed fiber. -/
theorem analyticCoefficientWords_subset_completed (A : PacketTuple C s)
    (sign : Bool) (μ : Space m) :
    analyticCoefficientWords A sign (exponentOfCoordinates m μ) ⊆
      completedPrefixCoefficientWords A sign (Fin.last m) μ :=
  (analyticCoefficientWords_subset_terminal_raw A sign μ).trans
    (rawPrefixCoefficientWords_subset_completed A sign (Fin.last m) μ)

/-- An excluded completed coloring still has an absent original terminal
path, hence a locally zero ordinary coefficient product. -/
theorem completed_excluded_coloring_product_zero (A : PacketTuple C s) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s)
    (hc : color ∉ completedPrefixColorings A sign (Fin.last m) word) :
    (fun x : ComplexSpace n => ∏ q : Fin word.length,
      ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  classical
  have hn : ¬ ∀ q : Fin word.length,
      reachableRawPrefix (zeroCompletedTree (A.core (color q)).tree) sign (le_refl m)
        (exponentCoordinates m (word.get q)) := by
    intro h
    exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨q, hq⟩ := not_forall.mp hn
  apply coefficientProduct_complex_zero A sign word color
  refine ⟨q, coefficient_zero_of_not_reachable (A.core (color q)).tree sign (word.get q) ?_⟩
  exact fun h => hq (zeroCompletedTree_reachable (A.core (color q)).tree sign _ h)

/-- Extra completed words have a zero coefficient factor in every
coloring. No local raw value is discarded by this terminal germ identity. -/
theorem completed_extra_word_product_zero (A : PacketTuple C s) (sign : Bool)
    (μ : Space m) (word : List (Retest.FlagExponent m))
    (hw : word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ)
    (hf : word ∉ analyticCoefficientWords A sign (exponentOfCoordinates m μ))
    (color : Fin word.length → Fin s) :
    (fun x : ComplexSpace n => ∏ q : Fin word.length,
      ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  classical
  have hr := (mem_completedPrefixCoefficientWords A sign (Fin.last m) μ word).mp hw
  have hn : ¬ ∀ ν ∈ word, ν ∈ tupleIncrementSupport A sign := by
    intro h
    exact hf ((mem_analyticCoefficientWords A sign _ word).mpr ⟨h, hr.2⟩)
  push_neg at hn
  obtain ⟨ν, hν, hnot⟩ := hn
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hν
  apply coefficientProduct_complex_zero A sign word color
  refine ⟨q, ?_⟩
  rw [hq]
  by_contra hc
  exact hnot ⟨(hr.1 ν hν).1, color q, hc⟩

/-- Use the completed finite words and original ordinary coefficients,
with the original factorials, ordered derivatives and input colors. -/
def completedTerminalCoefficientValue (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) (x : ComplexSpace n) : ℂ :=
  ∑ word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ,
    ∑ color ∈ completedPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x

private theorem completed_color_sum_eventuallyEq (H : RegularPacketOperation A B)
    (sign : Bool) (word : List (Retest.FlagExponent m)) :
    (fun x => ∑ color ∈ completedPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))]
          (fun x => ∑ color : Fin word.length → Fin s,
            terminalCoefficientTerm H sign word color x) := by
  classical
  symm
  apply completed_sum_eventuallyEq _ Finset.univ (Finset.subset_univ _) _
  intro color _ hc
  filter_upwards [completed_excluded_coloring_product_zero A sign word color hc] with x hx
  simp only [terminalCoefficientTerm, hx, mul_zero]

private theorem completed_extra_word_sum_zero (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) (word : List (Retest.FlagExponent m))
    (hw : word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ)
    (hf : word ∉ analyticCoefficientWords A sign (exponentOfCoordinates m μ)) :
    (fun x => ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x)
      =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  have hall : ∀ᶠ x in 𝓝 (fun j => (b j : ℂ)), ∀ color : Fin word.length → Fin s,
      terminalCoefficientTerm H sign word color x = 0 := by
    apply eventually_all.mpr
    intro color
    filter_upwards [completed_extra_word_product_zero A sign μ word hw hf color] with x hx
    simp only [terminalCoefficientTerm, hx, mul_zero]
  filter_upwards [hall] with x hx
  exact Finset.sum_eq_zero fun color _ => hx color

/-- Completing zero paths preserves the exact finite analytic coefficient
formula on a genuine common complex ordinary neighborhood. -/
theorem completedTerminalCoefficientValue_eventuallyEq (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) :
    completedTerminalCoefficientValue H sign μ =ᶠ[𝓝 (fun j => (b j : ℂ))]
      analyticCoefficientValue H sign (exponentOfCoordinates m μ) := by
  classical
  have hcolors : ∀ᶠ x in 𝓝 (fun j => (b j : ℂ)),
      ∀ word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ,
        (∑ color ∈ completedPrefixColorings A sign (Fin.last m) word,
          terminalCoefficientTerm H sign word color x) =
        ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x :=
    (eventually_all_finset _).mpr fun word _ => completed_color_sum_eventuallyEq H sign word
  have hwords := completed_sum_eventuallyEq
    (analyticCoefficientWords A sign (exponentOfCoordinates m μ))
    (completedPrefixCoefficientWords A sign (Fin.last m) μ)
    (analyticCoefficientWords_subset_completed A sign μ)
    (fun word x => ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x)
    (fun word hw hf => completed_extra_word_sum_zero H sign μ word hw hf)
  filter_upwards [hcolors, hwords] with x hc hw
  change (∑ word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ,
    ∑ color ∈ completedPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x) = _
  calc
    _ = ∑ word ∈ completedPrefixCoefficientWords A sign (Fin.last m) μ,
        ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x :=
      Finset.sum_congr rfl hc
    _ = ∑ word ∈ analyticCoefficientWords A sign (exponentOfCoordinates m μ),
        ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x := hw
    _ = analyticCoefficientValue H sign (exponentOfCoordinates m μ) x := by
      simp only [analyticCoefficientValue, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
      apply Finset.sum_congr rfl
      intro word _
      apply Finset.sum_congr rfl
      intro color _
      rfl

/-- The original normalized terminal source agrees with the completed
raw coefficient formula on one complex ordinary neighborhood. -/
theorem analyticTerminalCoefficient_eventuallyEq_completed (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) :
    (analyticTerminalCoefficient H sign μ).value =ᶠ[𝓝 (fun j => (b j : ℂ))]
      completedTerminalCoefficientValue H sign μ :=
  (analyticTerminalCoefficient_complex_formula H sign μ).trans
    (completedTerminalCoefficientValue_eventuallyEq H sign μ).symm

end Hilbert16.AnalyticOperations
