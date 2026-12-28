import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.InsertLogarithm.ConvertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.CoordinatePullback
import Hilbert16.PackageProofs.InsertLogarithm.InsertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.ScalarElimination
/-! # The hierarchy after inserting a separated residual -/

noncomputable section

namespace Hilbert16.PackageProofs.InsertLogarithm

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Insertion at the selected cut preserves positivity, divergence and all
ordered ratios. Source: 02-flags.tex:120–130. -/
theorem insert_scale_hierarchy {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (R : ℕ → ℝ) (p : Fin (m + 1))
    (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
    (hbefore : ∀ i : Fin m, i.val < p.val →
      Tendsto (fun q => R q / A.scale q i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, p.val ≤ i.val →
      Tendsto (fun q => A.scale q i / R q) atTop (𝓝 0)) :
    (∀ q i, 0 < p.insertNth (α := fun _ => ℝ) (R q) (A.scale q) i) ∧
    (∀ i, Tendsto (fun q => p.insertNth (α := fun _ => ℝ) (R q) (A.scale q) i) atTop atTop) ∧
    (∀ i j, i < j → Tendsto
      (fun q => p.insertNth (α := fun _ => ℝ) (R q) (A.scale q) j / p.insertNth (α := fun _ => ℝ) (R q) (A.scale q) i)
      atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa using hp q
    · simpa using A.positive q j
  · intro i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa using hd
    · simpa using A.diverges j
  · intro i j hij
    cases i using Fin.succAboveCases p with
    | x =>
      cases j using Fin.succAboveCases p with
      | x => exact (lt_irrefl _ hij).elim
      | p j =>
        simpa using hafter j ((Fin.lt_succAbove_iff_le_castSucc p j).mp hij)
    | p i =>
      cases j using Fin.succAboveCases p with
      | x =>
        simpa using hbefore i ((Fin.succAbove_lt_iff_castSucc_lt p i).mp hij)
      | p j =>
        simpa using A.hierarchy i j ((Fin.succAboveOrderEmb p).lt_iff_lt.mp hij)

end Hilbert16.PackageProofs.InsertLogarithm
