import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.Statements
/-!
# Restricting simultaneously prepared families

A definable subdomain retains the same prepared representation. Its
parameter base is a definable subset of the original base, so all base
functions retain their definability, analyticity and uniform zero behavior.
-/

namespace Hilbert16.Preparation

open Set

/-- A prepared family restricts to every definable subset of its domain. -/
def PreparedFamily.restrict
    {n N : ℕ} {C S : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (hS : GloballySubanalytic S)
    (hSC : S ⊆ C) : PreparedFamily S f := by
  have hbase : GloballySubanalytic (parameterBase S) :=
    GloballySubanalytic.projection hS
  have hbaseSub : parameterBase S ⊆ parameterBase C := by
    rintro p ⟨t, ht⟩
    exact ⟨t, hSC ht⟩
  exact
    { center := P.center
      centerDefinable := P.centerDefinable.mono hbase hbaseSub
      centerAnalytic := P.centerAnalytic.mono hbaseSub
      side := P.side
      sideSign := P.sideSign
      centerSign := fun z hz => P.centerSign z (hSC hz)
      centerClose := by
        rcases P.centerClose with hzero | ⟨ε, hε0, hε1, hclose⟩
        · exact Or.inl (fun p hp => hzero p (hbaseSub hp))
        · exact Or.inr ⟨ε, hε0, hε1, fun z hz => hclose z (hSC hz)⟩
      coefficient := P.coefficient
      coefficientDefinable := fun i => (P.coefficientDefinable i).mono hbase hbaseSub
      coefficientAnalytic := fun i => (P.coefficientAnalytic i).mono hbaseSub
      coefficientZero := by
        intro i
        rcases P.coefficientZero i with hzero | hne
        · exact Or.inl (fun p hp => hzero p (hbaseSub hp))
        · exact Or.inr (fun p hp => hne p (hbaseSub hp))
      exponent := P.exponent
      argumentCount := P.argumentCount
      argumentCoefficient := P.argumentCoefficient
      argumentDefinable := fun j => (P.argumentDefinable j).mono hbase hbaseSub
      argumentAnalytic := fun j => (P.argumentAnalytic j).mono hbaseSub
      argumentExponent := P.argumentExponent
      unit := P.unit
      unitNeighborhood := P.unitNeighborhood
      boundedArguments := fun z hz => P.boundedArguments z (hSC hz)
      representation := fun i z hz => P.representation i z (hSC hz) }

end Hilbert16.Preparation
