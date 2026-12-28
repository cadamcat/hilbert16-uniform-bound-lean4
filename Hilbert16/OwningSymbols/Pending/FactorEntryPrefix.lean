import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Entering prefixes of the factors of listed product labels

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem prodFiber_restrict (V₁ V₂ : PacketAtlas Tag F n b) (sign : Bool)
    {d : Fin (m + 1)} {μ : Space d.val} {q : Space d.val × Space d.val}
    (mem : q ∈ prodFiber V₁ V₂ sign d μ) {e : ℕ} (depth : e ≤ d.val) :
    let restrict (ν : Space d.val) (i : Fin e) := ν (Fin.castLE depth i)
    (restrict q.1, restrict q.2) ∈
      prodFiber V₁ V₂ sign ⟨e, depth.trans_lt d.isLt⟩ (restrict μ) := by
  intro restrict
  have atDepth : q ∈ rawPrefixProductFiber V₁.tree V₂.tree sign
      (Nat.le_of_lt_succ d.isLt) μ :=
    (finite_rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt_succ d.isLt) μ).mem_toFinset.mp mem
  change _ ∈ (finite_rawPrefixProductFiber V₁.tree V₂.tree sign
    (depth.trans (Nat.le_of_lt_succ d.isLt)) (restrict μ)).toFinset
  rw [Set.Finite.mem_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · intro step
    exact atDepth.1 (Fin.castLE depth step)
  · intro step
    exact atDepth.2.1 (Fin.castLE depth step)
  · funext i
    exact congrFun atDepth.2.2 (Fin.castLE depth i)

/-- A factor of a listed product label reads the same factor prefix from
any request which already lists the clipped product label. -/
theorem factorListedLabels_mem_of_prefix (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    {q : Space α.1.val × Space α.1.val} (fiber : q ∈ prodFiber V₁ V₂ sign α.1 α.2)
    {e : ℕ} (depth : e ≤ α.1.val) (listed : (sign, labelAtDepth α e depth) ∈ R.labels) :
    (sign, labelAtDepth ⟨α.1, if left then q.1 else q.2⟩ e depth) ∈
      (factorRequest V₁ V₂ left R).labels := by
  classical
  simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨(sign, labelAtDepth α e depth), listed,
    (fun i => q.1 (Fin.castLE depth i), fun i => q.2 (Fin.castLE depth i)),
    prodFiber_restrict V₁ V₂ sign fiber depth, ?_⟩
  cases left <;> rfl

/-- The factor label list preserves the announced entering prefixes of
new product labels. -/
theorem factorListedLabels_keepsEntryPrefixes (V₁ V₂ : PacketAtlas Tag F n b) (left : Bool)
    {L R : PacketRequest m n k b} (announced : HeldMainEntryPrefixes L R)
    (j : Fin m) (joined : j ∈ L.retainedJoins)
    (l : Bool × PacketLabel m) (mem : l ∈ (factorRequest V₁ V₂ left R).labels)
    (new : l ∉ (factorRequest V₁ V₂ left L).labels) (deeper : j.val + 1 < l.2.1.val) :
    (l.1, enteringPrefix j l.2 deeper) ∈ (factorRequest V₁ V₂ left L).labels := by
  classical
  simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image] at mem
  obtain ⟨x, selected, q, fiber, rfl⟩ := mem
  have fresh : x ∉ L.labels := by
    intro prior
    apply new
    simp only [factorRequest, factorListedLabels, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨x, prior, q, fiber, rfl⟩
  exact factorListedLabels_mem_of_prefix V₁ V₂ left fiber deeper.le
    ((announced j joined).1 x selected fresh deeper)

#print axioms factorListedLabels_mem_of_prefix
#print axioms factorListedLabels_keepsEntryPrefixes

end Hilbert16.OwningSymbols
