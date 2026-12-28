import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Canonical source responses retaining the original evaluations -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Bounds on the original source family give a complete response with
unchanged functions, domains and every original determination. The strict
backstep condition and root-ray geometry give full forward coverage.
Source: 03-separation.tex:91–112; 04-calculus.tex:101–127. -/
def sourceResponseOfBounds (B : DifferentiatedPacketBounds A E) : PacketResponse A E where
  family := A
  evaluation := E
  bounds := B
  same_inputs := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  domain_subset := fun _ _ _ => Subset.rfl
  side_weight := fun _ => rfl
  side_power := fun _ => rfl
  epsilon := fun _ _ => ⟨le_rfl, fun _ => rfl⟩
  contours := fun _ _ _ _ _ _ => ⟨⟨le_rfl, fun _ => rfl⟩, rfl⟩
  side_defining := fun _ _ _ _ _ => rfl
  cutoff_overlap := fun _ _ _ _ _ _ => rfl
  threshold := B.threshold
  threshold_expressions := B.threshold_expressions
  seed_coverage := B.coverage
  retained_threshold_expressions := fun e he => ⟨e, he, rfl⟩
  family_threshold_expressions := fun e he => ⟨e, he, rfl⟩
  family_ready := fun _ _ h => h
  family_logarithm := fun _ _ _ _ _ => rfl
  full_forward_ray := by
    intro i u hu _ sign
    exact (A.test i).root_ray_of_cut_lt C.firstBand C.firstBand_zero sign hu
  lifts := fun _ _ _ => rfl

/-- The source response retains terminal as well as inner raw-label lifts;
this is stronger than the generic response's inner-band lift field. -/
theorem sourceResponseOfBounds_raw_lift (B : DifferentiatedPacketBounds A E)
    (i : ι) (sign : Bool) (α : PacketLabel m) :
    (((sourceResponseOfBounds B).evaluation i).raw sign α).lift = ((E i).raw sign α).lift := rfl

/-- Every original independent jet and its entire actual source domain are
retained by the canonical response. -/
theorem sourceResponseOfBounds_original (B : DifferentiatedPacketBounds A E) (i : ι) :
    (sourceResponseOfBounds B).evaluation i = E i ∧
    (sourceResponseOfBounds B).family.test i = A.test i := ⟨rfl, rfl⟩

#print axioms sourceResponseOfBounds
#print axioms sourceResponseOfBounds_raw_lift
#print axioms sourceResponseOfBounds_original

end Hilbert16.Blueprint
