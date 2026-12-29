import Hilbert16.FlagSequences.ProtectedSaturation
/-!
# Saturating free extensions of an old saturated flag

An initial scalar insertion adds a free residual or an ordinary residual,
while retaining the old dependent relations. The old free scales satisfy
the protected cut and remain free throughout subsequent saturation.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An extension that creates no dependent node and retains every old free
node inherits the old protected logarithmic cuts.
Source: 02-flags.tex:159–183. -/
theorem protected_cut_of_free_extension {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (hA : Saturated A.sequence) (E : FlagExtension A)
    (hfree : ∀ j, j ∈ Set.range F.freeNode → E.oldNode j ∈ Set.range E.signature.freeNode)
    (hdependent : ∀ i, i ∉ Set.range E.signature.freeNode →
      ∃ a, a ∉ Set.range F.freeNode ∧ E.oldNode a = i) :
    ProtectedFreeCut E.flag.sequence
      ((Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).map E.oldNode.toEmbedding) := by
  classical
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
  have hafree := (Finset.mem_filter.mp ha).2
  refine ⟨hfree a hafree, ?_⟩
  intro i hi hclass
  change SameHeight E.flag.sequence i (E.oldNode a) at hclass
  change SmallLog (fun q => E.flag.sequence.scale q (E.oldNode a))
    (fun q => E.flag.sequence.scale q i)
  obtain ⟨b, hb, rfl⟩ := hdependent i hi
  have hsame := (extension_sameHeight_old_iff E hA.1 b a).mp hclass
  have hsmall := (hA.2 b a hb hafree hsame).2
  simpa only [SmallLog, E.old_scale, Function.comp_def] using
    hsmall.comp E.strictMono.tendsto_atTop

end Hilbert16.FlagSequences
