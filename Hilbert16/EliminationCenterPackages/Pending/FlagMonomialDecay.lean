import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Retest.PrefixSupport
/-!
# Decay of a positive exponential monomial along a flag sequence

For a lexicographically positive exponent the first nonzero coordinate is
positive; the hierarchy makes its scale dominate every later one, so the
exponent's linear form in the scales diverges and the monomial tends to zero.
Source: `02-flags.tex:17–49`; `03-separation.tex:228–235`.
-/

noncomputable section

namespace Hilbert16.EliminationCenterPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/- Proof sketch. Induct on `m` along the recursive lexicographic structure
`FlagExponent (m + 1) = ℝ ×ₗ FlagExponent m` (or extract directly: there is
`i₀` with `exponentCoordinates m ν j = 0` for `j < i₀` and `0 < exponentCoordinates m ν i₀`,
using `Prod.Lex.lt_iff` and `exponentCoordinates` = `Fin.cons`). Write the sum as
`A.scale q i₀ * (ν i₀ + ∑_{j > i₀} ν j * (A.scale q j / A.scale q i₀))`; the bracket tends to
`ν i₀ > 0` by `A.hierarchy i₀ j`, and `A.scale q i₀ → ∞` by `A.diverges`, so the sum tends to
`atTop` (`Tendsto.atTop_mul`), and `Real.tendsto_exp_neg_atTop_nhds_zero` composed finishes. -/

private theorem exists_first_positive_of_exponent_pos :
    ∀ {m : ℕ} {ν : Retest.FlagExponent m}, 0 < ν →
      ∃ i₀ : Fin m, 0 < exponentCoordinates m ν i₀ ∧
        ∀ j : Fin m, j < i₀ → exponentCoordinates m ν j = 0
  | 0, ν, hν => False.elim (lt_irrefl _ hν)
  | m + 1, ν, hν => by
    have hlex : (0 : ℝ ×ₗ Retest.FlagExponent m) < ν := hν
    rcases Prod.Lex.lt_iff.mp hlex with h1 | ⟨h1, h2⟩
    · refine ⟨0, ?_, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
      simpa [exponentCoordinates] using h1
    · obtain ⟨i₀, hi₀, hzero⟩ := exists_first_positive_of_exponent_pos h2
      refine ⟨i₀.succ, ?_, ?_⟩
      · simpa [exponentCoordinates] using hi₀
      · refine Fin.cases ?_ ?_
        · intro _
          simpa [exponentCoordinates] using h1.symm
        · intro j' hj
          have hj' : j' < i₀ := Fin.succ_lt_succ_iff.mp hj
          simpa [exponentCoordinates] using hzero j' hj'

private theorem exponent_sum_tendsto_atTop {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) {ν : Retest.FlagExponent m} (hν : 0 < ν) :
    Tendsto (fun q => ∑ i, exponentCoordinates m ν i * A.scale q i) atTop atTop := by
  obtain ⟨i₀, hi₀, hbefore⟩ := exists_first_positive_of_exponent_pos hν
  let g : ℕ → ℝ := fun q =>
    ∑ i : Fin m, exponentCoordinates m ν i * (A.scale q i / A.scale q i₀)
  have hterm : ∀ i : Fin m,
      Tendsto (fun q => exponentCoordinates m ν i * (A.scale q i / A.scale q i₀))
        atTop (𝓝 (if i = i₀ then exponentCoordinates m ν i₀ else 0)) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | rfl | hgt
    · rw [if_neg hlt.ne]
      simp [hbefore i hlt]
    · rw [if_pos rfl]
      have hdiv :
          (fun q => exponentCoordinates m ν i * (A.scale q i / A.scale q i)) =
            fun _ => exponentCoordinates m ν i := by
        ext q
        rw [div_self (A.positive q i).ne', mul_one]
      rw [hdiv]
      exact tendsto_const_nhds
    · rw [if_neg hgt.ne']
      simpa using (A.hierarchy i₀ i hgt).const_mul (exponentCoordinates m ν i)
  have hg : Tendsto g atTop (𝓝 (exponentCoordinates m ν i₀)) := by
    simpa [g] using tendsto_finset_sum Finset.univ (fun i _ => hterm i)
  have hmul : Tendsto (fun q => A.scale q i₀ * g q) atTop atTop :=
    (A.diverges i₀).atTop_mul_pos hi₀ hg
  refine hmul.congr fun q => ?_
  dsimp [g]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : A.scale q i₀ ≠ 0 := (A.positive q i₀).ne'
  calc
    A.scale q i₀ * (exponentCoordinates m ν i * (A.scale q i / A.scale q i₀))
        = exponentCoordinates m ν i *
            (A.scale q i₀ * (A.scale q i / A.scale q i₀)) := by ring
    _ = exponentCoordinates m ν i * A.scale q i := by
      rw [mul_div_cancel₀ _ hne]

theorem flag_monomial_tendsto_zero {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (ν : Retest.FlagExponent m) (hν : 0 < ν) :
    Tendsto (fun q => Real.exp (-(∑ j, exponentCoordinates m ν j * A.scale q j)))
      atTop (𝓝 0) := by
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (exponent_sum_tendsto_atTop A hν)

end Hilbert16.EliminationCenterPackages
