import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.InnerLevels
/-!
Geometry of the level-`q` good-contour domain: its closure and frontier past a
left column, and the band piece containing a point of its closure.
Source: 03-separation.tex:270–294, 462–468.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/- Proof sketch. `innerGoodDomain geom q ∩ {a < re}` is
`{z | a < z.re ∧ z.im < good_q^true z.re ∧ -z.im < good_q^false z.re}` (using
`commonStart < a`, `signedHeight`, `lateralSign`). The `good` functions are
continuous (`continuous_good`), so the closure lies in the closed version
(`closure_lt_subset_le`, `isClosed_le`) and the frontier is contained in the
closure minus the interior, i.e. one of the three strict inequalities is an
equality. -/
/-- Closure and frontier of the good-contour domain past a left column. -/
theorem innerGoodDomain_slab_closure {P : FreePath F} (geom : AngularGeometry P) (q : Fin m)
    {a : ℝ} (ha : geom.commonStart < a) :
    (∀ z ∈ closure (innerGoodDomain geom q ∩ {w | a < w.re}),
      a ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) ∧
    (∀ z ∈ frontier (innerGoodDomain geom q ∩ {w | a < w.re}),
      z.re = a ∨ ∃ sign, signedHeight sign z = (geom.room sign q).good z.re) := by
  classical
  let cut := innerGoodDomain geom q ∩ {w : ℂ | a < w.re}
  have hcut : cut = {z : ℂ | a < z.re} ∩
      ⋂ sign : Bool, {z | signedHeight sign z < (geom.room sign q).good z.re} := by
    ext z
    simp only [cut, innerGoodDomain, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨⟨_, hgood⟩, hreal⟩
      exact ⟨hreal, hgood⟩
    · rintro ⟨hreal, hgood⟩
      exact ⟨⟨ha.trans hreal, hgood⟩, hreal⟩
  have hopen : IsOpen cut := by
    rw [hcut]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun sign : Bool =>
        isOpen_lt (continuous_const.mul Complex.continuous_im)
          ((geom.room sign q).continuous_good.comp Complex.continuous_re))
  have hleft {z : ℂ} (hz : z ∈ closure cut) : a ≤ z.re := by
    exact closure_lt_subset_le continuous_const Complex.continuous_re
      (closure_mono inter_subset_right hz)
  have hgood {z : ℂ} (hz : z ∈ closure cut) (sign : Bool) :
      signedHeight sign z ≤ (geom.room sign q).good z.re := by
    have hsubset : cut ⊆ {w : ℂ |
        signedHeight sign w < (geom.room sign q).good w.re} := by
      intro w hw
      have hw' : w ∈ {z : ℂ | a < z.re} ∩
          ⋂ s : Bool, {z | signedHeight s z < (geom.room s q).good z.re} := by
        rw [← hcut]
        exact hw
      exact Set.mem_iInter.mp hw'.2 sign
    exact closure_lt_subset_le
      (continuous_const.mul Complex.continuous_im)
      ((geom.room sign q).continuous_good.comp Complex.continuous_re)
      (closure_mono hsubset hz)
  refine ⟨?_, ?_⟩
  · intro z hz
    exact ⟨hleft hz, fun sign => hgood hz sign⟩
  · intro z hz
    have hzcl : z ∈ closure cut := frontier_subset_closure hz
    have hnot : z ∉ cut := by
      rw [hopen.frontier_eq] at hz
      exact hz.2
    by_cases hre : z.re = a
    · exact Or.inl hre
    · right
      have hreal : a < z.re := lt_of_le_of_ne (hleft hzcl) (Ne.symm hre)
      have hnotGood : ¬ ∀ sign,
          signedHeight sign z < (geom.room sign q).good z.re := by
        intro hstrict
        apply hnot
        rw [hcut]
        exact ⟨hreal, Set.mem_iInter.mpr hstrict⟩
      push Not at hnotGood
      rcases hnotGood with ⟨sign, hreverse⟩
      exact ⟨sign, le_antisymm (hgood hzcl sign) hreverse⟩

end Hilbert16.Separation
