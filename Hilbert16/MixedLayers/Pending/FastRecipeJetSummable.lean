import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Summability from finite monomial envelopes -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem fastRecipeJet_quotientFiber_finite (N q : ℕ) (hN : 0 < N) :
    {p : ℕ | p / N = q}.Finite := by
  have hbound : {p : ℕ | p / N = q} ⊆ Set.Iio (N * (q + 1)) := by
    intro p hp
    have hmod : p % N < N := Nat.mod_lt p hN
    have hdiv : p % N + N * q = p := by
      rw [← hp]
      exact Nat.mod_add_div p N
    rw [Set.mem_Iio]
    calc
      p = p % N + N * q := hdiv.symm
      _ < N + N * q := Nat.add_lt_add_right hmod (N * q)
      _ = N * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  exact (Set.finite_Iio (N * (q + 1))).subset hbound

/-- Finite derivative envelopes preserve formal family summability.
Source: `08-mixed.tex:1368–1379`. -/
theorem fastRecipeJet_summable_of_envelopes (C : MixedCertificate K S) (delta : ℝ)
    (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a))
    (hf : ∀ lcut ≤ word.length, ∀ wcut ≤ word.length,
      FlagFamilySummable (fastFormalFamily delta A lcut wcut))
    (he : ∀ sign p nu, (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p).coeff nu ≠ 0 →
      ∃ lcut ≤ word.length, ∃ wcut ≤ word.length,
        (fastFormalFamily delta A lcut wcut (p / 11 ^ word.length)).coeff nu ≠ 0) :
    ∀ sign, FlagFamilySummable (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign) := by
  classical
  let N : ℕ := 11 ^ word.length
  have hN : 0 < N := by
    dsimp [N]
    positivity
  intro sign
  constructor
  · have hEnvelopePrefix :
        Hilbert16.Retest.PrefixLeftFinite
          (⋃ lcut ∈ Set.Iic word.length, ⋃ wcut ∈ Set.Iic word.length,
            ⋃ q, Function.support (fastFormalFamily delta A lcut wcut q).coeff) := by
      apply Hilbert16.Retest.PrefixLeftFinite.biUnion (Set.finite_Iic word.length)
      intro lcut hlcut
      apply Hilbert16.Retest.PrefixLeftFinite.biUnion (Set.finite_Iic word.length)
      intro wcut hwcut
      exact (hf lcut (Set.mem_Iic.mp hlcut) wcut (Set.mem_Iic.mp hwcut)).1
    apply hEnvelopePrefix.mono
    intro nu hnu
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hnu
    change (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p).coeff nu ≠ 0 at hp
    obtain ⟨lcut, hlcut, wcut, hwcut, hcoeff⟩ := he sign p nu hp
    refine Set.mem_iUnion.mpr ⟨lcut, Set.mem_iUnion.mpr ⟨hlcut, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨wcut, Set.mem_iUnion.mpr ⟨hwcut, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨p / N, ?_⟩
    change (fastFormalFamily delta A lcut wcut (p / 11 ^ word.length)).coeff nu ≠ 0
    simpa [N] using hcoeff
  · intro nu
    have hfinite :
        (⋃ lcut ∈ Set.Iic word.length, ⋃ wcut ∈ Set.Iic word.length,
          ⋃ q ∈ {q : ℕ | (fastFormalFamily delta A lcut wcut q).coeff nu ≠ 0},
            {p : ℕ | p / N = q}).Finite := by
      apply (Set.finite_Iic word.length).biUnion
      intro lcut hlcut
      apply (Set.finite_Iic word.length).biUnion
      intro wcut hwcut
      exact ((hf lcut (Set.mem_Iic.mp hlcut) wcut (Set.mem_Iic.mp hwcut)).2 nu).biUnion
        (fun q _ => fastRecipeJet_quotientFiber_finite N q hN)
    apply hfinite.subset
    intro p hp
    obtain ⟨lcut, hlcut, wcut, hwcut, hcoeff⟩ := he sign p nu hp
    refine Set.mem_iUnion.mpr ⟨lcut, Set.mem_iUnion.mpr ⟨hlcut, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨wcut, Set.mem_iUnion.mpr ⟨hwcut, ?_⟩⟩
    refine Set.mem_iUnion.mpr ⟨p / N, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · change (fastFormalFamily delta A lcut wcut (p / 11 ^ word.length)).coeff nu ≠ 0
      simpa [N] using hcoeff
    · change p / N = p / N
      rfl

end Hilbert16.MixedLayers
