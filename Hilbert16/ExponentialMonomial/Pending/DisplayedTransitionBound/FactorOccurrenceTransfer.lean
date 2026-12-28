import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal factor occurrences at the original child cutoff -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- A finite product occurrence below its total lower-bound allowance uses
only children below that allowance. Its literal term survives a change of
child lists that retains those children. -/
theorem BandExpansion.factorProduct_transfer_below
    (K K' : BandChildren m d) (L : Fin m → Space d → ℝ)
    (hL : ∀ l α, L l α ≤ 0)
    (hbound : ∀ l α, ∀ a ∈ K.kids l α, L l α ≤ a)
    (T : ℝ) (hmove : ∀ l α, ∀ a ∈ K.kids l α, a < T → a ∈ K'.kids l α)
    (τ : TaylorTerm m d) (p : ℝ × TaylorTerm m (d + 1))
    (hp : p ∈ factorProduct K τ)
    (hT : p.1 - (τ.factors.map fun f => L f.1 f.2).sum < T) :
    p ∈ factorProduct K' τ := by
  have hfold : ∀ fs : List (Fin m × Space d), ∀ p ∈ fs.foldr
      (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc) TaylorSeries.one,
      p.1 - (fs.map fun f => L f.1 f.2).sum < T →
      p ∈ fs.foldr (fun f acc => TaylorSeries.mul (factorSeries K' f.1 f.2) acc) TaylorSeries.one := by
    intro fs
    induction fs with
    | nil => intro p hp _; exact hp
    | cons f fs ih =>
        intro p hp hpT
        obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        have haK := Finset.mem_toList.mp ha
        have har := hbound f.1 f.2 a haK
        have hrL := factors_lowerBound K L hbound fs r hr
        have hLf := hL f.1 f.2
        simp only [List.map_cons, List.sum_cons] at hpT
        have haT : a < T := by linarith
        have hrT : r.1 - (fs.map fun f => L f.1 f.2).sum < T := by linarith
        apply List.mem_flatMap.mpr
        refine ⟨(a, TaylorTerm.factor f.1 (Fin.snoc f.2 a)), ?_, List.mem_map.mpr ?_⟩
        · exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (hmove f.1 f.2 a haK haT), rfl⟩
        · exact ⟨r, ih r hr hrT, rfl⟩
  exact hfold τ.factors p hp hT

end Hilbert16.ExponentialMonomial
