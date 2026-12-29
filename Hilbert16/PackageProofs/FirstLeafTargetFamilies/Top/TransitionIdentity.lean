import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
/-!
# Scalar identities for finite normalized transitions

The original local representatives identify each transition's zeroth jet
with its literal finite scalar remainder. Extracting the current rate
leaves every later rate in the same current background.
Source: 03-separation.tex:132–147,237–244,1300–1326.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- A local path evaluation supplies an ambient representative with the
same lift and all independent jets at the original input. -/
theorem leaf_sample_representative {Tag : Type} {s : ℕ} {g : LiftedFunction Tag s}
    {domain : Set ℂ} {input : ℂ → ComplexSpace s} (E : LiftedEvaluation g domain input)
    {z : ℂ} (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g E.lift (input z),
      ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := E.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
