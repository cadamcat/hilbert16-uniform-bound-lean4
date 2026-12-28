import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Complex.Basic
/-!
# Regrouping finitely many cut double series by their second index
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Put `g ν l (i : ℕ × ι) := if i.1 ≤ M then f ν l i.1 i.2 else 0`, summable by `hs`. Swap the factors
(`Equiv.prodComm`, `Summable.comp_injective`/`(Equiv.summable_iff _)`) to view `g ν l` on `ι × ℕ`; for each `T` the
slice `m ↦ g ν l (m, T)` vanishes for `m > M`, so it is summable with sum `∑ m ∈ Finset.range (M + 1), f ν l m T`
(`summable_of_ne_finset_zero`, `tsum_eq_sum`). Then `Summable.tsum_prod'` (or `HasSum.prod_fiberwise`) gives
`∑' i, g ν l i = ∑' T, ∑ m ∈ range (M+1), f ν l m T` and the summability of `T ↦ ∑ m ∈ range (M+1), f ν l m T`
(`Summable.prod_factor`/`HasSum.prod_fiberwise` gives the fiberwise sums as a summable family). Finite sums of summable
families are summable (`summable_sum`) and commute with `tsum` (`tsum_sum`, `Finset.sum_comm` to put `m` before `l`). -/
/-- For a summable family on `ℕ × ι` cut at first index `M`, the finite sections
`T ↦ ∑_{m ≤ M} f m T` are summable over `ι`, and the total of the cut family equals the total of the sections. -/
private theorem summable_and_tsum_cut_single {ι : Type*} (M : ℕ) (f : ℕ → ι → ℂ)
    (hs : Summable (fun i : ℕ × ι => if i.1 ≤ M then f i.1 i.2 else 0)) :
    Summable (fun T : ι => ∑ m ∈ Finset.range (M + 1), f m T) ∧
      ∑' i : ℕ × ι, (if i.1 ≤ M then f i.1 i.2 else 0) =
        ∑' T : ι, ∑ m ∈ Finset.range (M + 1), f m T := by
  -- The same family with the factors swapped, indexed by `ι × ℕ`.
  have hG : Summable (fun p : ι × ℕ => if p.2 ≤ M then f p.2 p.1 else 0) := by
    have h := (Equiv.summable_iff
      (f := fun i : ℕ × ι => if i.1 ≤ M then f i.1 i.2 else 0) (Equiv.prodComm ι ℕ)).mpr hs
    exact h
  -- Each section over `m` vanishes for `m > M`, so it has the finite sum over `m ≤ M`.
  have hfib : ∀ T : ι, HasSum (fun m : ℕ => if m ≤ M then f m T else 0)
      (∑ m ∈ Finset.range (M + 1), f m T) := by
    intro T
    have hcut : ∑ m ∈ Finset.range (M + 1), f m T =
        ∑ m ∈ Finset.range (M + 1), (if m ≤ M then f m T else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [hm']
    rw [hcut]
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    have hm' : ¬ m ≤ M := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hm']
  have hsum := HasSum.prod_fiberwise hG.hasSum hfib
  refine ⟨hsum.summable, ?_⟩
  calc ∑' i : ℕ × ι, (if i.1 ≤ M then f i.1 i.2 else 0)
      = ∑' p : ι × ℕ, (if p.2 ≤ M then f p.2 p.1 else 0) :=
        (Equiv.tsum_eq (Equiv.prodComm ι ℕ)
          (fun i : ℕ × ι => if i.1 ≤ M then f i.1 i.2 else 0)).symm
    _ = ∑' T : ι, ∑ m ∈ Finset.range (M + 1), f m T := hsum.tsum_eq.symm

/-- Finitely many double series over `ℕ × ι`, each cut at `m ≤ M`, sum to the series over `ι` of their finite
`m`-sections. -/
theorem summable_and_sum_tsum_cut_eq {κ ι : Type*} (F : Finset κ) (n : κ → ℕ) (M : ℕ) (f : κ → ℕ → ℕ → ι → ℂ)
    (hs : ∀ ν ∈ F, ∀ l ∈ Finset.range (n ν),
      Summable (fun i : ℕ × ι => if i.1 ≤ M then f ν l i.1 i.2 else 0)) :
    Summable (fun T : ι => ∑ ν ∈ F, ∑ m ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (n ν), f ν l m T) ∧
      ∑ ν ∈ F, ∑ l ∈ Finset.range (n ν), (∑' i : ℕ × ι, if i.1 ≤ M then f ν l i.1 i.2 else 0) =
        ∑' T : ι, ∑ ν ∈ F, ∑ m ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (n ν), f ν l m T := by
  have hcut : ∀ ν ∈ F, ∀ l ∈ Finset.range (n ν),
      Summable (fun T : ι => ∑ m ∈ Finset.range (M + 1), f ν l m T) ∧
        ∑' i : ℕ × ι, (if i.1 ≤ M then f ν l i.1 i.2 else 0) =
          ∑' T : ι, ∑ m ∈ Finset.range (M + 1), f ν l m T :=
    fun ν hν l hl => summable_and_tsum_cut_single M (f ν l) (hs ν hν l hl)
  -- Exchange the finite sums over `m` and `l` pointwise in `T`.
  have hswapFin : ∀ T : ι, ∑ ν ∈ F, ∑ m ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (n ν), f ν l m T =
      ∑ ν ∈ F, ∑ l ∈ Finset.range (n ν), ∑ m ∈ Finset.range (M + 1), f ν l m T :=
    fun T => Finset.sum_congr rfl fun ν _ => Finset.sum_comm
  have hνsum : ∀ ν ∈ F, Summable
      (fun T : ι => ∑ l ∈ Finset.range (n ν), ∑ m ∈ Finset.range (M + 1), f ν l m T) :=
    fun ν hν => summable_sum fun l hl => (hcut ν hν l hl).1
  have hsum : Summable
      (fun T : ι => ∑ ν ∈ F, ∑ l ∈ Finset.range (n ν), ∑ m ∈ Finset.range (M + 1), f ν l m T) :=
    summable_sum hνsum
  simp only [hswapFin]
  refine ⟨hsum, ?_⟩
  calc ∑ ν ∈ F, ∑ l ∈ Finset.range (n ν), ∑' i : ℕ × ι, (if i.1 ≤ M then f ν l i.1 i.2 else 0)
      = ∑ ν ∈ F, ∑' T : ι, ∑ l ∈ Finset.range (n ν), ∑ m ∈ Finset.range (M + 1), f ν l m T :=
        Finset.sum_congr rfl fun ν hν =>
          (Finset.sum_congr rfl fun l hl => (hcut ν hν l hl).2).trans
            (Summable.tsum_finsetSum fun l hl => (hcut ν hν l hl).1).symm
    _ = ∑' T : ι, ∑ ν ∈ F, ∑ l ∈ Finset.range (n ν), ∑ m ∈ Finset.range (M + 1), f ν l m T :=
        (Summable.tsum_finsetSum hνsum).symm

end Hilbert16.MixedLayers
