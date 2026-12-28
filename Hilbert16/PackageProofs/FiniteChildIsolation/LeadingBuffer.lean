import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
/-!
# A common side weight for the finite leading pairs

The side weight is chosen from the signature before the later state and
meets every positive leading-buffer inequality.
Source: 03-separation.tex:91–112; 02-flags.tex:636–697.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m k : ℕ}

/-- A dependent node and the first index at which its coefficient is positive. -/
def leadingPair (F : FlagSignature m k) (r child : Fin m) : Prop :=
  r ∉ Set.range F.freeNode ∧ r < child ∧ 0 < F.coefficient r child ∧
    ∀ l, l < child → F.coefficient r l = 0

noncomputable instance leadingPair.decidable (F : FlagSignature m k) (r child : Fin m) :
    Decidable (leadingPair F r child) :=
  Classical.propDecidable _

/-- The side weight that makes the leading-buffer inequality an equality. -/
noncomputable def leadingBufferRatio (F : FlagSignature m k) (r child : Fin m) : ℝ :=
  2 * (1 + ∑ l, |F.coefficient r l|) / F.coefficient r child

/-- One side weight large enough for every leading pair of this signature.
The empty maximum is two, which is the side weight already required of a
geometry. -/
noncomputable def leadingSideWeight (F : FlagSignature m k) : ℝ :=
  max 2 <|
    ((Finset.univ : Finset (Fin m × Fin m)).image fun p =>
      if leadingPair F p.1 p.2 then leadingBufferRatio F p.1 p.2 else 0).sum
      (fun x => x)

theorem leadingSideWeight_two_le (F : FlagSignature m k) : 2 ≤ leadingSideWeight F :=
  le_max_left _ _

/-- A side weight at least `leadingSideWeight` satisfies the leading-buffer
inequality at every leading pair. -/
theorem leading_buffer_of_sideWeight (F : FlagSignature m k) {P : FreePath F}
    (G : AngularGeometry P) (hW : leadingSideWeight F ≤ G.sideWeight)
    (r child : Fin m) (hfree : r ∉ Set.range F.freeNode) (hlt : r < child)
    (hpos : 0 < F.coefficient r child)
    (hzero : ∀ l, l < child → F.coefficient r l = 0) :
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      G.sideWeight * F.coefficient r child := by
  let ratios := ((Finset.univ : Finset (Fin m × Fin m)).image fun p =>
    if leadingPair F p.1 p.2 then leadingBufferRatio F p.1 p.2 else 0)
  have hpair : leadingPair F r child := ⟨hfree, hlt, hpos, hzero⟩
  have hmem : leadingBufferRatio F r child ∈ ratios := by
    have hraw :
        (if leadingPair F r child then leadingBufferRatio F r child else 0) ∈ ratios :=
      Finset.mem_image.mpr ⟨(r, child), Finset.mem_univ _, rfl⟩
    simpa [hpair] using hraw
  have hnn : ∀ x ∈ ratios, 0 ≤ x := by
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    rw [← hp]
    by_cases hpair' : leadingPair F p.1 p.2
    · simp only [hpair', ite_true]
      exact div_nonneg
        (mul_nonneg (by norm_num)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
        hpair'.2.2.1.le
    · simp only [hpair', ite_false]
      exact le_rfl
  have hsingle : leadingBufferRatio F r child ≤ ratios.sum (fun x => x) :=
    Finset.single_le_sum hnn hmem
  have hle : leadingBufferRatio F r child ≤ leadingSideWeight F :=
    hsingle.trans (le_max_right _ _)
  rw [leadingBufferRatio, div_le_iff₀ hpos] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hW hpos.le)

end Hilbert16.PackageProofs.FiniteChildIsolation
