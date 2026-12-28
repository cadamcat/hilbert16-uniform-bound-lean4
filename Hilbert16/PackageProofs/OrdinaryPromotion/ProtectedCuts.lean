import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.PackageProofs.FiniteSaturation.HeightBounds
import Hilbert16.PackageProofs.FiniteSaturation.ProcessedBlocks
noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

open Hilbert16.Blueprint Hilbert16.PackageProofs.FiniteSaturation Set Filter
open scoped Topology

/-- Specified free coordinates already satisfy every old dependent cut in
their respective height blocks. Source: 02-flags.tex:165–177. -/
def ProtectedFreeCut {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (kept : Finset (Fin m)) : Prop :=
  ∀ j ∈ kept, j ∈ Set.range F.freeNode ∧
    ∀ i, i ∉ Set.range F.freeNode → SameHeight A i j →
      SmallLog (fun q => A.scale q j) (fun q => A.scale q i)

/-- Saturated old flags protect all their free coordinates. -/
theorem saturated_protects_free {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) :
    ProtectedFreeCut A (Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)) := by
  classical
  intro j hj
  have hfree := (Finset.mem_filter.mp hj).2
  exact ⟨hfree, fun i hi hclass => (hA.2 i j hi hfree hclass).2⟩


/-- An exact extension with no new dependent node inherits the protected
cut for every old free node. Source: 02-flags.tex:159–183. -/
theorem free_extension_protects_cut {m k M K : ℕ}
    {F : FlagSignature m k} {G : FlagSignature M K}
    (A : FlagSequence F) (B : FlagSequence G) (hA : Saturated A)
    (e : Fin m ↪o Fin M) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (heq : ∀ q i, B.scale q (e i) = A.scale (σ q) i)
    (hfree : ∀ j, j ∈ Set.range F.freeNode → e j ∈ Set.range G.freeNode)
    (hdependent : ∀ i, i ∉ Set.range G.freeNode →
      ∃ a, a ∉ Set.range F.freeNode ∧ e a = i) :
    ProtectedFreeCut B
      ((Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).map e.toEmbedding) := by
  classical
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
  have hafree := (Finset.mem_filter.mp ha).2
  refine ⟨hfree a hafree, ?_⟩
  intro i hi hclass
  change SameHeight B i (e a) at hclass
  change SmallLog (fun q => B.scale q (e a)) (fun q => B.scale q i)
  obtain ⟨b, hb, rfl⟩ := hdependent i hi
  have hsame := (retained_selected_height_iff A B e σ hσ heq hA.1 b a).mp hclass
  have hsmall := (hA.2 b a hb hafree hsame).2
  simpa only [SmallLog, heq, Function.comp_def] using hsmall.comp hσ.tendsto_atTop

end Hilbert16.PackageProofs.OrdinaryPromotion
