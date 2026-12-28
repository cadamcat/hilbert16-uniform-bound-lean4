import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OrdinaryCoefficientComplex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
/-! # Terminal Taylor words and locally vanishing coefficient products -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set Filter
open scoped Topology BigOperators

/-- A nonzero terminal coefficient follows every original raw child set. -/
theorem nonzero_coefficient_reachable {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (ν : Retest.FlagExponent m)
    (hν : (T.array sign).coeff ν ≠ 0) :
    reachableRawPrefix T sign (le_refl m) (exponentCoordinates m ν) := by
  intro j
  by_contra hj
  apply hν
  simpa only [exponentOfCoordinates_coordinates] using
    T.absent_leaf sign (exponentCoordinates m ν) j hj

/-- Failure of a full raw path forces the terminal coefficient germ to vanish. -/
theorem coefficient_zero_of_not_reachable {m n : ℕ} {b : Space n}
    (T : PacketTree m n b) (sign : Bool) (ν : Retest.FlagExponent m)
    (hν : ¬ reachableRawPrefix T sign (le_refl m) (exponentCoordinates m ν)) :
    (T.array sign).coeff ν = 0 := by
  by_contra h
  exact hν (nonzero_coefficient_reachable T sign ν h)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-- Membership in the exact formal word fiber records strict-positive
nonzero input support and the prescribed full exponent sum. -/
theorem mem_analyticCoefficientWords (A : PacketTuple C s) (sign : Bool)
    (ν : Retest.FlagExponent m) (word : List (Retest.FlagExponent m)) :
    word ∈ analyticCoefficientWords A sign ν ↔
      (∀ μ ∈ word, μ ∈ tupleIncrementSupport A sign) ∧ word.sum = ν := by
  classical
  exact Set.Finite.mem_toFinset _

/-- Every formal coefficient word belongs to the actual terminal raw
word fiber. The latter may additionally retain zero-germ words. -/
theorem analyticCoefficientWords_subset_terminal_raw (A : PacketTuple C s)
    (sign : Bool) (μ : Space m) :
    analyticCoefficientWords A sign (exponentOfCoordinates m μ) ⊆
      rawPrefixCoefficientWords A sign (Fin.last m) μ := by
  intro word hw
  obtain ⟨hword, hsum⟩ := (mem_analyticCoefficientWords A sign _ word).mp hw
  apply (mem_rawPrefixCoefficientWords A sign (Fin.last m) μ word).mpr
  refine ⟨?_, hsum⟩
  intro ν hν
  obtain ⟨hpos, i, hi⟩ := hword ν hν
  exact ⟨hpos, i, nonzero_coefficient_reachable (A.core i).tree sign ν hi⟩

/-- A zero input coefficient germ vanishes on a genuine complex ordinary
neighborhood, without a claim outside that neighborhood. -/
theorem inputCoefficient_complex_zero (A : PacketTuple C s) (sign : Bool)
    (i : Fin s) (ν : Retest.FlagExponent m)
    (hν : ((A.core i).tree.array sign).coeff ν = 0) :
    ((A.core i).coefficient sign (exponentCoordinates m ν)).value
      =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  apply ordinaryCoefficient_complex_zero_of_germ_zero
  simpa only [exponentOfCoordinates_coordinates] using hν

/-- One zero input germ makes its entire ordered colored product locally
zero on the complex ordinary space. -/
theorem coefficientProduct_complex_zero (A : PacketTuple C s) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s)
    (hzero : ∃ q : Fin word.length,
      ((A.core (color q)).tree.array sign).coeff (word.get q) = 0) :
    (fun x : ComplexSpace n => ∏ q : Fin word.length,
      ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  obtain ⟨q, hq⟩ := hzero
  filter_upwards [inputCoefficient_complex_zero A sign (color q) (word.get q) hq] with x hx
  exact Finset.prod_eq_zero (Finset.mem_univ q) hx

/-- Every extra terminal raw word has a zero input germ in each coloring,
so its actual coefficient product vanishes locally in complex variables. -/
theorem extra_terminal_word_product_zero (A : PacketTuple C s) (sign : Bool)
    (μ : Space m) (word : List (Retest.FlagExponent m))
    (hraw : word ∈ rawPrefixCoefficientWords A sign (Fin.last m) μ)
    (hformal : word ∉ analyticCoefficientWords A sign (exponentOfCoordinates m μ))
    (color : Fin word.length → Fin s) :
    (fun x : ComplexSpace n => ∏ q : Fin word.length,
      ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  classical
  have hr := (mem_rawPrefixCoefficientWords A sign (Fin.last m) μ word).mp hraw
  have hnot : ¬ ∀ ν ∈ word, ν ∈ tupleIncrementSupport A sign := by
    intro h
    exact hformal ((mem_analyticCoefficientWords A sign _ word).mpr ⟨h, hr.2⟩)
  push_neg at hnot
  obtain ⟨ν, hν, hn⟩ := hnot
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp hν
  apply coefficientProduct_complex_zero A sign word color
  refine ⟨q, ?_⟩
  rw [hq]
  by_contra hc
  exact hn ⟨(hr.1 ν hν).1, color q, hc⟩

/-- An excluded coloring contains a factor whose own terminal path is
absent, hence contributes only a locally zero ordinary product. -/
theorem excluded_terminal_coloring_product_zero (A : PacketTuple C s) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s)
    (hc : color ∉ rawPrefixColorings A sign (Fin.last m) word) :
    (fun x : ComplexSpace n => ∏ q : Fin word.length,
      ((A.core (color q)).coefficient sign (exponentCoordinates m (word.get q))).value x)
        =ᶠ[𝓝 (fun j => (b j : ℂ))] (fun _ => 0) := by
  classical
  have hn : ¬ ∀ q : Fin word.length, reachableRawPrefix (A.core (color q)).tree
      sign (le_refl m) (exponentCoordinates m (word.get q)) := by
    intro h
    apply hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  obtain ⟨q, hq⟩ := not_forall.mp hn
  exact coefficientProduct_complex_zero A sign word color
    ⟨q, coefficient_zero_of_not_reachable (A.core (color q)).tree sign (word.get q) hq⟩

end Hilbert16.AnalyticOperations
