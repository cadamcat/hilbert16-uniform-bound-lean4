import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Supports admitted by left-finite child sets

If every coordinate of every point of a set of exponent tuples is an admitted
child of its own prefix, and the child sets are left-finite, then the set of
recursive exponents is left-finite at every successive prefix.
-/

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

private theorem takePrefix_succ {m : ℕ} (ν : Space (m + 1)) (j : Fin m) :
    PacketLabel.takePrefix ν j.succ = Fin.cons (ν 0) (PacketLabel.takePrefix (Fin.tail ν) j) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [PacketLabel.takePrefix]
  · intro k
    simp only [PacketLabel.takePrefix, Fin.cons_succ, Fin.tail]
    rfl

/-- Successive-prefix left finiteness from left-finite child sets.
Sketch: induction on `m`, generalizing `children` and `S`. The head support of
the image is `{ν 0 | ν ∈ S} ⊆ children 0 _` (all prefixes of length zero are
equal), hence finite below each ceiling. For a first coordinate `a`, the tail
support is the image under `exponentOfCoordinates m` of
`{Fin.tail ν | ν ∈ S, ν 0 = a}` (use `exponentCoordinates_ofCoordinates` for
injectivity), and these satisfy the hypothesis for the shifted child sets
`fun j β => children j.succ (Fin.cons a β)`, since
`PacketLabel.takePrefix ν j.succ = Fin.cons (ν 0) (PacketLabel.takePrefix (Fin.tail ν) j)`. -/
theorem prefixLeftFinite_of_children {m : ℕ} (children : (j : Fin m) → Space j.val → Set ℝ)
    (hchildren : ∀ j α M, (children j α ∩ Set.Iic M).Finite) (S : Set (Space m))
    (hS : ∀ ν ∈ S, ∀ j, ν j ∈ children j (PacketLabel.takePrefix ν j)) :
    Retest.PrefixLeftFinite (exponentOfCoordinates m '' S) := by
  revert children hchildren S hS
  induction m with
  | zero =>
    intro children hchildren S hS
    trivial
  | succ m ih =>
    intro children hchildren S hS
    refine ⟨?_, ?_⟩
    · intro M
      refine (hchildren 0 (fun i => Fin.elim0 i) M).subset ?_
      rintro r ⟨⟨x, ⟨ν, hν, rfl⟩, rfl⟩, hr⟩
      refine ⟨?_, hr⟩
      have hpref : PacketLabel.takePrefix ν 0 = (fun i => Fin.elim0 i) :=
        funext (fun i => Fin.elim0 i)
      have h0 := hS ν hν 0
      rw [hpref] at h0
      exact h0
    · intro a
      let children' : (j : Fin m) → Space j.val → Set ℝ :=
        fun j β => children j.succ (Fin.cons a β)
      let S_a : Set (Space m) := {μ | ∃ ν ∈ S, ν 0 = a ∧ Fin.tail ν = μ}
      have hrec : Retest.PrefixLeftFinite (exponentOfCoordinates m '' S_a) := by
        refine ih children' (fun j β M => hchildren j.succ (Fin.cons a β) M) S_a ?_
        rintro μ ⟨ν, hν, rfl, rfl⟩ j
        dsimp [children']
        rw [← takePrefix_succ ν j]
        exact hS ν hν j.succ
      refine Retest.PrefixLeftFinite.mono hrec ?_
      rintro x ⟨ν, hν, hx⟩
      have h_eq : (ν 0, exponentOfCoordinates m (Fin.tail ν)) = (a, x) :=
        congrArg ofLex hx
      have h0 : ν 0 = a := congrArg Prod.fst h_eq
      have hx' : exponentOfCoordinates m (Fin.tail ν) = x := congrArg Prod.snd h_eq
      exact ⟨Fin.tail ν, ⟨ν, hν, h0, rfl⟩, hx'⟩

end Hilbert16.ExponentialMonomial
