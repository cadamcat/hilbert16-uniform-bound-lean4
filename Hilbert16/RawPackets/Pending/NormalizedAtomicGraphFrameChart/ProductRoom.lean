import Mathlib.Topology.Compactness.Compact
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LocalRecovery
/-! # Product rooms for finitely many strict independent conditions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- A finite collection of strict conditions holding uniformly on one
compact ordinary room at a tail of free anchors extends to an open free
room. The compact ordinary room is fixed for the entire tail.
Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
theorem finite_strict_product_room {m n k : ℕ} {ι : Type} [Fintype ι] {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (O : Set (Space n)) (hO : IsCompact O)
    (hinside : O ⊆ C.ordinaryDomain) (f : ι → Space (n + k) → ℝ) (lower : ι → ℝ)
    (hcontinuous : ∀ i, ContinuousOn (f i) C.domain)
    (hmargin : ∀ᶠ q in atTop, ∀ t ∈ O, ∀ i, lower i < f i (realFlagFixedFreePoint C q t)) :
    ∃ U : Set (Space k), IsOpen U ∧ U ⊆ C.freeDomain ∧
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ U) ∧
      ∀ t ∈ O, ∀ S ∈ U, ∀ i, lower i < f i (Fin.append t S) := by
  classical
  let T : Set (Space (n + k)) := C.domain ∩ {x | ∀ i, lower i < f i x}
  have hT : IsOpen T := by
    have heq : T = C.domain ∩ ⋂ i : ι, (C.domain ∩ (f i) ⁻¹' Ioi (lower i)) := by
      ext x
      simp only [T, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨hx, hf⟩
        exact ⟨hx, fun i => ⟨hx, hf i⟩⟩
      · rintro ⟨hx, hf⟩
        exact ⟨hx, fun i => (hf i).2⟩
    rw [heq]
    exact (realFlagCoordinates_domain_open C).inter (isOpen_iInter_of_finite (fun i =>
      (hcontinuous i).isOpen_inter_preimage (realFlagCoordinates_domain_open C) isOpen_Ioi))
  let append : Space n × Space k → Space (n + k) := fun x => Fin.append x.1 x.2
  have happend : Continuous append := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [append, Fin.append_left]
      exact (continuous_apply j : Continuous (fun t : Space n => t j)).comp continuous_fst
    · simp only [append, Fin.append_right]
      exact (continuous_apply j : Continuous (fun t : Space k => t j)).comp continuous_snd
  let W := append ⁻¹' T
  have hW : IsOpen W := hT.preimage happend
  let U : Set (Space k) := C.freeDomain ∩
    ⋃ (V : Set (Space k)) (_ : IsOpen V) (_ : O ×ˢ V ⊆ W), V
  refine ⟨U, C.free_open.inter (isOpen_iUnion (fun V => isOpen_iUnion (fun hV =>
    isOpen_iUnion (fun _ => hV)))), inter_subset_left, ?_, ?_⟩
  · filter_upwards [hmargin] with q hq
    let S : Space k := fun j => C.reference q (Fin.natAdd n j)
    have hproduct : O ×ˢ ({S} : Set (Space k)) ⊆ W := by
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      have hz' : z = S := mem_singleton_iff.mp hz
      subst z
      exact ⟨realFlagFixedFreePoint_mem C q t (hinside ht), hq t ht⟩
    obtain ⟨u, v, _, hv, hOu, hSv, huv⟩ :=
      generalized_tube_lemma hO isCompact_singleton hW hproduct
    have hgood : O ×ˢ v ⊆ W := fun x hx => huv ⟨hOu hx.1, hx.2⟩
    exact ⟨C.reference_free q, mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv,
      mem_iUnion.mpr ⟨hgood, hSv (mem_singleton S)⟩⟩⟩⟩
  · intro t ht S hS i
    obtain ⟨V, hV⟩ := mem_iUnion.mp hS.2
    obtain ⟨_, hV⟩ := mem_iUnion.mp hV
    obtain ⟨hgood, hS⟩ := mem_iUnion.mp hV
    exact (hgood (show (t, S) ∈ O ×ˢ V from ⟨ht, hS⟩)).2 i

end Hilbert16.RawPackets
