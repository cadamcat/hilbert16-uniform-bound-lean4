import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # A stored formula and its lift on the selected coordinates

A formula of the center chart is replayed on the lifted chart by
re-indexing its slots by the slot correspondence and its ordinary and
free inputs by the common coordinates. Read through the selection of
the common coordinates, the center value is the original formula with
leaves read through that selection. So the comparison of the two stored
values is the comparison of one formula on two families of leaves, with
costs fixed by the formula. Source: `05-elimination.tex:241–245,254–262,
264–293,319–332`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' n n' m k k' : ℕ}

/-- Re-indexing slots and inputs keeps the monomials. -/
theorem monomials_map (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k') :
    ∀ f : PacketFormula count n m k, (f.map τ σ τF id).Monomials = f.Monomials
  | .base _ => rfl
  | .ordinary _ => rfl
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => by
      simp only [map, Monomials]
      rw [monomials_map τ σ τF f, monomials_map τ σ τF g]
  | .mul f g => by
      simp only [map, Monomials]
      rw [monomials_map τ σ τF f, monomials_map τ σ τF g]
  | .deriv _ f => by
      simp only [map, Monomials]
      exact monomials_map τ σ τF f
  | .freeDeriv _ f => by
      simp only [map, Monomials]
      exact monomials_map τ σ τF f
  | .analytic _ _ _ args => by
      simp only [map, Monomials]
      exact iUnion_congr fun i => monomials_map τ σ τF (args i)

end PacketFormula

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

end Hilbert16.CleanRoom
