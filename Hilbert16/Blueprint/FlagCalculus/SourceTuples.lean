import Hilbert16.Blueprint.FlagCalculus.SourceTuplesOverlay
/-! # Tuples with jointly prepared original evaluations: base-bounds overlays and coherence -/

noncomputable section

namespace Hilbert16.Blueprint

open scoped Topology in
theorem RepresentativeAt.same_germ_SourceTuples {Tag : Type} {d : ℕ}
    {f : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r r' : RepresentativeAt f lift x) :
    f.value r.representative =ᶠ[𝓝 x] f.value r'.representative :=
  Filter.eventuallyEq_of_mem
    (((f.domain_open r.representative).inter (f.domain_open r'.representative)).mem_nhds
      ⟨r.contains, r'.contains⟩)
    (f.overlap r.representative r'.representative (r.same_lift.trans r'.same_lift.symm))

/-- Any packet core whose `primitiveLift` map is injective satisfies
`PacketCoherence` at every jet order `order` and for every request plan `plan`. -/
theorem PacketCoherence.ofPrimitiveLiftInjective
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (order : ℕ)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (hinj : Function.Injective C.primitiveLift) :
    PacketCoherence C order plan := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' _ _ => ?_,
    fun R R' ι ι' Atests Atests' E E' _ _ => ?_⟩
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ_SourceTuples r r'
  -- The flag atoms: the same argument.
  refine ⟨⟨[]⟩, ⟨[]⟩, (fun _ h => by cases h), (fun _ h => by cases h),
    fun i i' z a _ _ _ _ hjet hlift _ _ _ _ r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hinj hlift
  have hinput : (Atests.test i).input z = (Atests'.test i').input z := by
    simp only [PacketTest.input, hjet.1, hjet.2.1]
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ_SourceTuples r r'

end Hilbert16.Blueprint
