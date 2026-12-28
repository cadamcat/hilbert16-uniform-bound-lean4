import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CoefficientRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalFormulaRooms
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalSources
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalWordSupports
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The actual terminal raw word sum and the formal analytic coefficient -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

private theorem sum_eventuallyEq_of_subset {α X : Type*} {l : Filter X}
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

/-- The original factorial, ordered operation derivative and ordinary
input coefficient product for one terminal colored word. -/
def terminalCoefficientTerm (H : RegularPacketOperation A B) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s)
    (x : ComplexSpace n) : ℂ :=
  (1 / (word.length.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn color) H.value (packetLimitTuple B x) *
      ∏ q : Fin word.length,
        ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x

/-- The finite terminal raw fiber retains every reachable strict-positive
word, including words whose terminal coefficient germs vanish. -/
def rawTerminalCoefficientValue (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) (x : ComplexSpace n) : ℂ :=
  ∑ word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ,
    ∑ color ∈ rawPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x

private theorem terminal_color_sum_eventuallyEq (H : RegularPacketOperation A B)
    (sign : Bool) (word : List (Retest.FlagExponent m)) :
    (fun x => ∑ color ∈ rawPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))]
          (fun x => ∑ color : Fin word.length → Fin s,
            terminalCoefficientTerm H sign word color x) := by
  classical
  symm
  apply sum_eventuallyEq_of_subset _ Finset.univ (Finset.subset_univ _) _
  intro color _ hc
  filter_upwards [excluded_terminal_coloring_product_zero A sign word color hc] with x hx
  simp only [terminalCoefficientTerm, hx, mul_zero]

private theorem extra_terminal_word_sum_zero (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) (word : List (Retest.FlagExponent m))
    (hw : word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ)
    (hf : word ∉ analyticCoefficientWords A sign (exponentOfCoordinates m μ)) :
    (fun x => ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x)
      =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  have hall : ∀ᶠ x in 𝓝 (fun j => (b j : ℂ)), ∀ color : Fin word.length → Fin s,
      terminalCoefficientTerm H sign word color x = 0 := by
    apply eventually_all.mpr
    intro color
    filter_upwards [extra_terminal_word_product_zero A sign μ word hw hf color] with x hx
    simp only [terminalCoefficientTerm, hx, mul_zero]
  filter_upwards [hall] with x hx
  exact Finset.sum_eq_zero fun color _ => hx color

/-- Extra raw words and excluded colorings contribute zero on a common
complex ordinary neighborhood of the specified base point. The surviving
sum is the exact finite formal coefficient formula. -/
theorem rawTerminalCoefficientValue_eventuallyEq (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) :
    rawTerminalCoefficientValue H sign μ =ᶠ[𝓝 (fun j => (b j : ℂ))]
      analyticCoefficientValue H sign (exponentOfCoordinates m μ) := by
  classical
  have hcolors : ∀ᶠ x in 𝓝 (fun j => (b j : ℂ)),
      ∀ word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ,
        (∑ color ∈ rawPrefixColorings A sign (Fin.last m) word,
          terminalCoefficientTerm H sign word color x) =
        ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x :=
    (eventually_all_finset _).mpr fun word _ => terminal_color_sum_eventuallyEq H sign word
  have hwords := sum_eventuallyEq_of_subset
    (analyticCoefficientWords A sign (exponentOfCoordinates m μ))
    (rawPrefixCoefficientWords A sign (Fin.last m) μ)
    (analyticCoefficientWords_subset_terminal_raw A sign μ)
    (fun word x => ∑ color : Fin word.length → Fin s, terminalCoefficientTerm H sign word color x)
    (fun word hw hf => extra_terminal_word_sum_zero H sign μ word hw hf)
  filter_upwards [hcolors, hwords] with x hc hw
  change (∑ word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ,
    ∑ color ∈ rawPrefixColorings A sign (Fin.last m) word,
      terminalCoefficientTerm H sign word color x) = _
  calc
    _ = ∑ word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ,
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

/-- The SAME normalized output terminal coefficient equals the actual
finite reachable raw coefficient sum near the complex ordinary base. -/
theorem analyticTerminalCoefficient_eventuallyEq_raw (H : RegularPacketOperation A B)
    (sign : Bool) (μ : Space m) :
    (analyticTerminalCoefficient H sign μ).value =ᶠ[𝓝 (fun j => (b j : ℂ))]
      rawTerminalCoefficientValue H sign μ :=
  (analyticTerminalCoefficient_complex_formula H sign μ).trans
    (rawTerminalCoefficientValue_eventuallyEq H sign μ).symm

end Hilbert16.AnalyticOperations
