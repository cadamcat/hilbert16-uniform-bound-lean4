import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-! # Common rate floors for the auxiliary contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

/-- One threshold on the original family comparisons supplies the rate and
gap bounds for selecting the auxiliary contour before constructing the
interpolants. Source `02-flags.tex:581–619,735–760`, `03-separation.tex:91–112`. -/
theorem initialSideSelectionThreshold_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ threshold : RateThreshold m, familyGate A threshold ∧
      ∀ a u, threshold.Ready (A.test a).path u →
        (∀ j, 4 ≤ (A.test a).path.rate j u) ∧
        ∀ i j, i < j → 10 ≤ (A.test a).path.rate i u - (A.test a).path.rate j u := by
  let speeds : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map fun j => (.speed j, 4)
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  let gap (p : Fin m × Fin m) : RateExpression m :=
    .add (.speed p.1) (.mul (.constant (-1)) (.speed p.2))
  let gaps : List (RateExpression m × ℝ) := pairs.toList.map fun p => (gap p, 10)
  let threshold : RateThreshold m := ⟨speeds ++ gaps⟩
  refine ⟨threshold, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hspeed | hgap
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hspeed
      obtain ⟨entry, includes, shape⟩ := A.speed_comparisons j
      exact ⟨entry, includes, shape.symm⟩
    · obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp hgap
      have order : i < j := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      obtain ⟨entry, includes, shape⟩ := A.speed_gap_comparisons i j order
      exact ⟨entry, includes, shape.symm⟩
  · intro a u ready
    constructor
    · intro j
      have includes : (RateExpression.speed j, (4 : ℝ)) ∈ speeds :=
        List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      exact ready _ (List.mem_append_left _ includes)
    · intro i j order
      have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, order⟩
      have includes : (gap (i, j), (10 : ℝ)) ∈ gaps :=
        List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr hp, rfl⟩
      have value := ready _ (List.mem_append_right _ includes)
      simpa only [gap, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using value

#print axioms initialSideSelectionThreshold_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
