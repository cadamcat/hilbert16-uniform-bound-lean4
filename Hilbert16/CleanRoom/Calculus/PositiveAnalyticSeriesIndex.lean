import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenter
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSeries
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # Completed Taylor coefficients as coefficients of letter series

A completed colored Taylor word at a prefix is the same as a colored letter sequence of the
same length whose letters lie in the members' finite letter sets and add up to the prefix. A
completed raw Taylor coefficient is therefore the coefficient at the prefix of the finite Taylor
polynomial of the operation at the zero-prefix tuple, applied to the members' letter series.
Source: `04-calculus.tex:243–285,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Finset Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}

/-- Colored letter sequences of any length. -/
abbrev LetterSequence (s : ℕ) (Γ : Type) := Σ p : ℕ, Σ _ : Fin p → Fin s, Fin p → Γ

theorem letterSequence_cast {Γ : Type} {p p' : ℕ} (h : p = p') (col : Fin p' → Fin s)
    (ν : Fin p' → Γ) :
    (⟨p, col ∘ Fin.cast h, ν ∘ Fin.cast h⟩ : LetterSequence s Γ) = ⟨p', col, ν⟩ := by
  subst h
  rfl

theorem completedIndex_ext {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    {p q : CompletedPrefixTaylorIndex A sign d μ} (hword : p.1.val = q.1.val)
    (hcolor : ∀ i, p.2.val i = q.2.val (Fin.cast (congrArg List.length hword) i)) : p = q := by
  rcases p with ⟨⟨w, hw⟩, ⟨color, hc⟩⟩
  rcases q with ⟨⟨v, hv⟩, ⟨color', hc'⟩⟩
  change w = v at hword
  subst v
  have hcolors : color = color' := funext fun i => by simpa using hcolor i
  subst color'
  rfl

theorem sum_get_eq_sum {Γ : Type} [AddCommMonoid Γ] (l : List Γ) :
    ∑ q : Fin l.length, l.get q = l.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

/-- The colored letter sequence of a completed index. -/
def toSequence {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (p : CompletedPrefixTaylorIndex A sign d μ) :
    LetterSequence s (Retest.FlagExponent d.val) :=
  ⟨p.1.val.length, p.2.val, fun q => p.1.val.get q⟩

/-- The completed index of a colored letter sequence in the letter sets with the right total. -/
def ofSequence {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (L : Fin s → Finset (Retest.FlagExponent d.val))
    (hsupp : ∀ i, ∀ ν ∈ L i, ν ∈ completedPositivePrefixSupport A sign d ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign (Nat.le_of_lt_succ d.isLt)
        (exponentCoordinates d.val ν))
    (y : LetterSequence s (Retest.FlagExponent d.val)) (hL : ∀ q, y.2.2 q ∈ L (y.2.1 q))
    (hsum : ∑ q, y.2.2 q = exponentOfCoordinates d.val μ) :
    CompletedPrefixTaylorIndex A sign d μ :=
  ⟨⟨List.ofFn y.2.2, (mem_completedPrefixCoefficientWords A sign d μ _).mpr
      ⟨fun ν hν => by
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hν
        exact (hsupp _ _ (hL q)).1,
        by rw [List.sum_ofFn]; exact hsum⟩⟩,
    ⟨fun q => y.2.1 (Fin.cast List.length_ofFn q), by
      classical
      unfold completedPrefixColorings
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q => ?_⟩
      rw [List.get_ofFn]
      exact (hsupp _ _ (hL _)).2⟩⟩

/-- **Completed indices as colored letter sequences.** When the members' finite letter sets
consist of completed positive letters reachable in their own trees, contain every letter of the
completed words at the prefix with its color, and the words are shorter than `N`, every sum
over the completed index is the sum over colored letter sequences of length below `N` with the
right total.
Source: `04-calculus.tex:243–285,616–652`. -/
theorem sum_completedIndex_eq {sign : Bool} {d : Fin (m + 1)} (μ : Space d.val)
    (L : Fin s → Finset (Retest.FlagExponent d.val)) (N : ℕ)
    (hsupp : ∀ i, ∀ ν ∈ L i, ν ∈ completedPositivePrefixSupport A sign d ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign (Nat.le_of_lt_succ d.isLt)
        (exponentCoordinates d.val ν))
    (hcover : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      p.1.val.get q ∈ L (p.2.val q))
    (hlength : ∀ p : CompletedPrefixTaylorIndex A sign d μ, p.1.val.length < N)
    (Φ : LetterSequence s (Retest.FlagExponent d.val) → ℂ) :
    ∑ p : CompletedPrefixTaylorIndex A sign d μ, Φ (toSequence p) =
      ∑ p ∈ range N, ∑ col : Fin p → Fin s, ∑ ν ∈ Fintype.piFinset (fun q => L (col q)),
        if ∑ q, ν q = exponentOfCoordinates d.val μ then Φ ⟨p, col, ν⟩ else 0 := by
  classical
  let S : Finset (LetterSequence s (Retest.FlagExponent d.val)) :=
    (range N).sigma fun p => (univ : Finset (Fin p → Fin s)).sigma fun col =>
      (Fintype.piFinset fun q => L (col q)).filter fun ν =>
        ∑ q, ν q = exponentOfCoordinates d.val μ
  have hS : ∑ y ∈ S, Φ y =
      ∑ p ∈ range N, ∑ col : Fin p → Fin s, ∑ ν ∈ Fintype.piFinset (fun q => L (col q)),
        if ∑ q, ν q = exponentOfCoordinates d.val μ then Φ ⟨p, col, ν⟩ else 0 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro col _
    rw [Finset.sum_filter]
  rw [← hS]
  have hmemS : ∀ y ∈ S, (∀ q, y.2.2 q ∈ L (y.2.1 q)) ∧
      ∑ q, y.2.2 q = exponentOfCoordinates d.val μ := by
    intro y hy
    obtain ⟨_, hy2⟩ := Finset.mem_sigma.mp hy
    obtain ⟨_, hy3⟩ := Finset.mem_sigma.mp hy2
    obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hy3
    exact ⟨Fintype.mem_piFinset.mp hpi, hsum⟩
  refine Finset.sum_bij' (fun p _ => toSequence p)
    (fun y hy => ofSequence L hsupp y (hmemS y hy).1 (hmemS y hy).2) ?_ ?_ ?_ ?_ ?_
  · intro p _
    have hp := (mem_completedPrefixCoefficientWords A sign d μ p.1.val).mp p.1.property
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (hlength p),
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩⟩
    · exact Fintype.mem_piFinset.mpr fun q => hcover p q
    · change ∑ q : Fin p.1.val.length, p.1.val.get q = _
      rw [sum_get_eq_sum]
      exact hp.2
  · intro y _
    exact Finset.mem_univ _
  · intro p _
    apply completedIndex_ext (List.ofFn_get p.1.val)
    intro i
    rfl
  · intro y hy
    obtain ⟨p, col, ν⟩ := y
    change (⟨(List.ofFn ν).length, fun q => col (Fin.cast List.length_ofFn q),
      fun q => (List.ofFn ν).get q⟩ : LetterSequence s (Retest.FlagExponent d.val)) = ⟨p, col, ν⟩
    have hget : (fun q => (List.ofFn ν).get q) = ν ∘ Fin.cast List.length_ofFn :=
      funext fun q => List.get_ofFn ν q
    rw [hget]
    exact letterSequence_cast List.length_ofFn col ν
  · intro p _
    rfl

/-- The finite Taylor term of a colored letter sequence. -/
def sequenceTerm {Γ : Type} (f : ComplexSpace s → ℂ) (y : ComplexSpace s) (v : Fin s → Γ → ℂ)
    (t : LetterSequence s Γ) : ℂ :=
  (1 / (t.1.factorial : ℂ)) * analyticCoordinateJet (List.ofFn t.2.1) f y *
    ∏ q, v (t.2.1 q) (t.2.2 q)

/-- **A completed raw Taylor coefficient as a coefficient of letter series.** At a point where
every factor of the completed coefficient has the value `v` of its color at its letter, the
completed coefficient is the coefficient at the prefix of the finite Taylor polynomial of the
operation at the zero-prefix tuple, applied to the members' letter series.
Source: `04-calculus.tex:243–285,616–652`. -/
theorem completed_value_eq_coeff {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
    (R : CompletedRawTaylorRepresentative A sign d μ) (f : ComplexSpace s → ℂ)
    (x : ComplexSpace (n + k)) (L : Fin s → Finset (Retest.FlagExponent d.val)) (N : ℕ)
    (hsupp : ∀ i, ∀ ν ∈ L i, ν ∈ completedPositivePrefixSupport A sign d ∧
      reachableRawPrefix (zeroCompletedTree (A.core i).tree) sign (Nat.le_of_lt_succ d.isLt)
        (exponentCoordinates d.val ν))
    (hcover : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      p.1.val.get q ∈ L (p.2.val q))
    (hlength : ∀ p : CompletedPrefixTaylorIndex A sign d μ, p.1.val.length < N)
    (v : Fin s → Retest.FlagExponent d.val → ℂ)
    (hv : ∀ (p : CompletedPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
      ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x =
          v (p.2.val q) (p.1.val.get q)) :
    R.value f x = (polyAlg N f (R.base.tuple x) (fun i => letterSeries (L i) (v i))).coeff
      (exponentOfCoordinates d.val μ) := by
  classical
  have hval : R.value f x = ∑ p : CompletedPrefixTaylorIndex A sign d μ,
      sequenceTerm f (R.base.tuple x) v (toSequence p) := by
    unfold CompletedRawTaylorRepresentative.value
    apply Finset.sum_congr rfl
    intro p _
    unfold sequenceTerm toSequence
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    exact hv p q
  rw [hval, sum_completedIndex_eq μ L N hsupp hcover hlength, polyAlg_letterSeries_coeff]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  unfold sequenceTerm
  split_ifs <;> ring

#print axioms sum_completedIndex_eq
#print axioms completed_value_eq_coeff

end Hilbert16.CleanRoom.PositiveAnalytic
