import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

/-- Exact finite prefixes characterize the original raw sources.
Source: 04-calculus.tex:245–268,280–313.
Induct on p, generalizing the prefix. Constant/input use singleton
membership; add uses union membership. At mul, use mem_biUnion and the
induction hypotheses, identifying a fiber member with RawProductIndex
by its membership proof. All requirements are at the same depth. -/
theorem polyRawSourceCoverage_iff_prefixes
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (p : PacketPolynomial s) (sign : Bool)
    (d : Fin (m + 1)) (α : Space d.val) (lift : Tag) (x : ComplexSpace (n + k)) :
    polyRawSourceCoverage A sign lift x p ⟨d, α⟩ ↔
      ∀ β ∈ polyRawSourcePrefixes A sign p d α, ∀ i,
        Nonempty (RepresentativeAt ((A.core i).raw sign ⟨d, β⟩) lift x) := by
  induction p generalizing α with
  | constant c =>
    simp only [polyRawSourceCoverage, polyRawSourcePrefixes, Finset.mem_singleton, forall_eq]
  | input e =>
    simp only [polyRawSourceCoverage, polyRawSourcePrefixes, Finset.mem_singleton, forall_eq]
  | add f g ihf ihg =>
    simp only [polyRawSourceCoverage, polyRawSourcePrefixes, Finset.mem_union]
    rw [ihf, ihg]
    constructor
    · rintro ⟨hf, hg⟩ β (hβ | hβ)
      · exact hf β hβ
      · exact hg β hβ
    · intro h
      exact ⟨fun β hβ => h β (Or.inl hβ), fun β hβ => h β (Or.inr hβ)⟩
  | mul f g ihf ihg =>
    simp only [polyRawSourceCoverage, polyRawSourcePrefixes]
    constructor
    · intro h β hβ
      obtain ⟨q, hq, hβ'⟩ := Finset.mem_biUnion.mp hβ
      let idx : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign d α := ⟨q, hq⟩
      have hq_cov := h idx
      rw [ihf, ihg] at hq_cov
      rcases Finset.mem_union.mp hβ' with hβf | hβg
      · exact hq_cov.1 β hβf
      · exact hq_cov.2 β hβg
    · intro h idx
      rw [ihf, ihg]
      constructor
      · intro β hβ
        apply h β
        apply Finset.mem_biUnion.mpr
        refine ⟨idx.val, idx.property, ?_⟩
        exact Finset.mem_union_left _ hβ
      · intro β hβ
        apply h β
        apply Finset.mem_biUnion.mpr
        refine ⟨idx.val, idx.property, ?_⟩
        exact Finset.mem_union_right _ hβ


end Hilbert16.PacketCalculus

