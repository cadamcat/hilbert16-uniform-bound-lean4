import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesMembershipBelow
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal occurrences in positive exponential truncations -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

namespace MembersEqBelow

private theorem expSubOne_forward {N M1 M2 : ℝ} {X Y : TaylorSeries m d}
    (h : MembersEqBelow N X Y) (h1 : N ≤ M1) (h2 : N ≤ M2)
    (hX : Positive X) (hY : Positive Y)
    (p : ℝ × TaylorTerm m d) (hp : p.1 < N) (hmem : p ∈ TaylorSeries.expSubOne M1 X) :
    p ∈ TaylorSeries.expSubOne M2 Y := by
  obtain ⟨n, hn, hmem⟩ := List.mem_flatMap.mp hmem
  have hpower := (h.powTrunc h1 h2 hX.lowerBound hY.lowerBound (n + 1)).smul
    ((Nat.factorial (n + 1) : ℂ)⁻¹)
  have htarget := (hpower p hp).mp hmem
  have hnY : n < taylorDegree M2 Y := by
    by_contra hnot
    have hdegree : taylorDegree M2 Y ≤ n + 1 := by omega
    rw [powTrunc_eq_nil_of_degree_le M2 Y hY (n + 1) hdegree] at htarget
    simpa only [TaylorSeries.smul, List.map_nil, List.not_mem_nil] using htarget
  exact List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hnY, htarget⟩

/-- Every retained occurrence is preserved despite the different finite
Taylor degrees: a power absent from the target degree range is already empty. -/
theorem expSubOne {N M1 M2 : ℝ} {X Y : TaylorSeries m d}
    (h : MembersEqBelow N X Y) (h1 : N ≤ M1) (h2 : N ≤ M2)
    (hX : Positive X) (hY : Positive Y) :
    MembersEqBelow N (TaylorSeries.expSubOne M1 X) (TaylorSeries.expSubOne M2 Y) := by
  intro p hp
  exact ⟨expSubOne_forward h h1 h2 hX hY p hp,
    expSubOne_forward h.symm h2 h1 hY hX p hp⟩

theorem expTrunc {N M1 M2 : ℝ} {X Y : TaylorSeries m d}
    (h : MembersEqBelow N X Y) (h1 : N ≤ M1) (h2 : N ≤ M2)
    (hX : Positive X) (hY : Positive Y) :
    MembersEqBelow N (TaylorSeries.expTrunc M1 X) (TaylorSeries.expTrunc M2 Y) :=
  (refl N one).append (h.expSubOne h1 h2 hX hY)

end MembersEqBelow

end Hilbert16.ExponentialMonomial.TaylorSeries
