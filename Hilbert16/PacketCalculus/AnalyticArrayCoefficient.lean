import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketAnalyticCoefficient
import Hilbert16.Blueprint.FlagCalculus.Analytic.PacketLimitTuple
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
/-! # Analytic substitution on paired coefficient arrays

The finite coefficient rule of a regular analytic operation
(`packetAnalyticCoefficient`) written for an arbitrary finite tuple of paired
arrays and an arbitrary limiting tuple, so that it can be compared on two
charts. -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Filter Hilbert16.Blueprint
open scoped Topology

/-- Union of the nonzero strictly positive exponents of finitely many paired
arrays. Source: `04-calculus.tex:245–277`. -/
def arrayIncrementSupport {m n s : ℕ} {b : Space n} (S : Fin s → PairedArray m n b)
    (sign : Bool) : Set (Retest.FlagExponent m) :=
  {ν | 0 < ν ∧ ∃ i, ((S i) sign).coeff ν ≠ 0}

theorem arrayIncrementSupport_prefix {m n s : ℕ} {b : Space n}
    (S : Fin s → PairedArray m n b) (sign : Bool) :
    Retest.PrefixLeftFinite (arrayIncrementSupport S sign) := by
  have h : Retest.PrefixLeftFinite
      (⋃ i ∈ (Set.univ : Set (Fin s)), Function.support ((S i) sign).coeff) :=
    Retest.PrefixLeftFinite.biUnion Set.finite_univ
      (fun i _ => ((S i) sign).prefixLeftFinite)
  apply h.mono
  intro ν hν
  obtain ⟨i, hi⟩ := hν.2
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Set.mem_univ i, hi⟩⟩

/-- The finite ordered words of strictly positive increments summing to `ν`.
Source: `04-calculus.tex:245–285`. -/
def arrayAnalyticWords {m n s : ℕ} {b : Space n} (S : Fin s → PairedArray m n b)
    (sign : Bool) (ν : Retest.FlagExponent m) : Finset (List (Retest.FlagExponent m)) :=
  (Retest.finite_coefficientWords (arrayIncrementSupport_prefix S sign).isPWO
    (fun _ h => h.1) ν).toFinset

/-- The weight of one ordered word and its input coloring: `1/p!`, the
coordinate derivative of `h` at the limiting tuple `ℓ`, and the colored
coefficients. Source: `04-calculus.tex:280–285,636–647`. -/
def arrayAnalyticWeight {m n s : ℕ} {b : Space n} (h : ComplexSpace s → ℂ)
    (ℓ : Space n → ComplexSpace s) (S : Fin s → PairedArray m n b) (sign : Bool)
    (word : List (Retest.FlagExponent m)) (color : Fin word.length → Fin s) :
    Germ (𝓝 b) ℂ :=
  ((fun t : Space n =>
    (1 / (word.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn color) h (ℓ t)) : Germ (𝓝 b) ℂ) *
    ∏ q : Fin word.length,
      (((S (color q)) sign).coeff (word.get q) : Germ (𝓝 b) ℂ)

/-- Taylor composition of `h` at the limiting tuple `ℓ` in the strictly
positive increments of the arrays `S`, one coefficient at a time.
Source: `04-calculus.tex:245–285,636–647`. -/
def arrayAnalyticCoefficient {m n s : ℕ} {b : Space n} (h : ComplexSpace s → ℂ)
    (ℓ : Space n → ComplexSpace s) (S : Fin s → PairedArray m n b) (sign : Bool)
    (ν : Retest.FlagExponent m) : Germ (𝓝 b) ℂ :=
  ∑ word ∈ arrayAnalyticWords S sign ν,
    ∑ color : Fin word.length → Fin s, arrayAnalyticWeight h ℓ S sign word color

/-- The packet coefficient rule is the array rule at the packet's limiting tuple. -/
theorem packetAnalyticCoefficient_eq_array {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {A : PacketTuple C s}
    {B : ∀ i, PositivePacketEstimates (A.core i)} (H : RegularPacketOperation A B)
    (sign : Bool) (ν : Retest.FlagExponent m) :
    packetAnalyticCoefficient H sign ν =
      arrayAnalyticCoefficient H.value (fun t => packetLimitTuple B (fun j => (t j : ℂ)))
        (fun i => (A.core i).tree.array) sign ν := rfl

end Hilbert16.PacketCalculus
