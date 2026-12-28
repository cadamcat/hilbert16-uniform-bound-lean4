import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Images of finite definable tuples on their actual domains -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalytic_definable_image {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Space n → Space m)
    (hf : ∀ j, GloballySubanalyticOn B (fun x => f x j)) : GloballySubanalytic (f '' B) := by
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.natAdd m i))
  simp only [MvPolynomial.eval_X] at hbase
  have hgraph (j : Fin m) : GloballySubanalytic {q : Space (m + n) |
      (fun i => q (Fin.natAdd m i)) ∈ B ∧
        q (Fin.castAdd n j) = f (fun i => q (Fin.natAdd m i)) j} := by
    have h := (hf j).polynomialPreimage
      (Fin.snoc (fun i => MvPolynomial.X (Fin.natAdd m i))
        (MvPolynomial.X (Fin.castAdd n j)))
    simpa only [Fin.init_def, MvPolynomial.eval_X, Fin.snoc_last, Fin.snoc_castSucc,
      mem_setOf_eq, Fin.init_snoc] using h
  have h := globallySubanalytic_exists_tuple
    (hbase.inter (globallySubanalytic_forall_fin _ hgraph))
  convert h using 1
  ext y
  simp only [mem_image, mem_setOf_eq, mem_inter_iff, Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun _ => ⟨hx, rfl⟩⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext (fun j => (hxy j).2.symm)⟩

#print axioms globallySubanalytic_definable_image

end Hilbert16.ScalarSubdivision
