import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixCollision
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRun
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Finite lists of projected exponents in the formal solution

Give each depth an independent finite set of old exponents. A raw
coefficient is available once its projection has been listed at every
positive depth. For a solution coefficient each of these finite sets
can be chosen from its own prefix alone.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Filter

variable {m q : ℕ} {R : Type*} [CommRing R]

abbrev PrefixBudget (m : ℕ) := ℕ → Finset (FlagExponent m)

namespace PrefixBudget

def atDepth (m p : ℕ) : Filter (PrefixBudget m) :=
  if p = 0 then 𝓟 univ else comap (fun i => i p) atTop

def Admits (i : PrefixBudget m) (ν : FlagExponent m) : Prop :=
  ∀ p : ℕ, 0 < p → cut p ν ∈ i p

theorem finite (i : PrefixBudget m) (hm : 0 < m) : {ν | i.Admits ν}.Finite := by
  refine (i m).finite_toSet.subset fun ν h => ?_
  have eq : cut m ν = ν := coordinates_ext fun j => by rw [cut_coordinates, ite_eq_left j.isLt]
  have taken := (show i.Admits ν from h) m hm
  rwa [eq] at taken

theorem includes (p : ℕ) (γ : FlagExponent m) :
    {i : PrefixBudget m | 0 < p → γ ∈ i p} ∈ atDepth m p := by
  by_cases zero : p = 0
  · simp [zero]
  · rw [atDepth, ite_eq_right zero]
    refine mem_comap.mpr ⟨Ici {γ}, Ici_mem_atTop _, fun i hi _ => ?_⟩
    exact (show ({γ} : Finset (FlagExponent m)) ⊆ i p from hi) (Finset.mem_singleton_self _)

theorem realize {E : ℕ → FlagExponent m → Set (PrefixBudget m)}
    (large : ∀ p γ, E p γ ∈ atDepth m p) :
    ∃ items : ℕ → FlagExponent m → Finset (FlagExponent m),
      ∀ ν p, (fun r => items r (cut r ν)) ∈ E p (cut p ν) := by
  have above (p : ℕ) (γ : FlagExponent m) : ∃ T : Finset (FlagExponent m),
      ∀ i : PrefixBudget m, T ⊆ i p → i ∈ E p γ := by
    have active := large p γ
    unfold atDepth at active
    split_ifs at active
    · exact ⟨∅, fun i _ => (mem_principal.mp active) (mem_univ i)⟩
    · obtain ⟨U, hU, sub⟩ := mem_comap.mp active
      obtain ⟨T, bound⟩ := mem_atTop_sets.mp hU
      exact ⟨T, fun i le => sub (show i p ∈ U from bound _ le)⟩
  choose items use using above
  exact ⟨items, fun ν p => use p _ _ Finset.Subset.rfl⟩

theorem run {ρ : ArrayRules m q R} {v : R} {X : CoefficientArray m R} {D : PrefixBudget m → Subring R}
    (input : PrefixInputs ρ v 0 (atDepth m) D) (x : X ∈ prefixRing m (atDepth m) D)
    (d : ℕ) (fits : d ≤ m) :
    ∃ items : ℕ → FlagExponent m → Finset (FlagExponent m),
      ∀ ν, ((ρ.solve v).run (exponentCoordinates m ν) 0 d X).coeff 0 ∈ D (fun r => items r (cut r ν)) := by
  have previously (p : ℕ) (small : p ≤ 0) : ∃ U, atDepth m p = 𝓟 U :=
    ⟨univ, ite_eq_left (Nat.eq_zero_of_le_zero small)⟩
  obtain ⟨E, hE, x⟩ := x
  obtain ⟨F, large, paid⟩ := input.run previously ⟨E, hE, fun ν _ => x ν⟩ d (by omega)
  obtain ⟨items, use⟩ := realize large
  exact ⟨items, fun ν => paid ν _ (use ν)⟩

#print axioms finite
#print axioms realize
#print axioms run

end PrefixBudget

end Hilbert16.CleanRoom.Series
