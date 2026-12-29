import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.EliminationNumerics.MonomialAnchors
/-! # The scales used by a two-sided moderate generator

The first nonzero coefficient controls the logarithm of the monomial.
Every scale from that position onwards is bounded by a constant times
one plus the absolute logarithm of the reference width. The flag used
here is the actual flag of the selected endpoint.
Source: `05-elimination.tex:69–82,118–131,156–173,508–526`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

namespace Factors

variable {m : ℕ} {u : ℕ → Space m} {γ : Space m} {w : ℕ → ℝ}

theorem moderate.log_sum (h : moderate γ u w) (pos : ∀ᶠ i in atTop, 0 < w i) :
    ∃ N : ℕ, ∀ᶠ i in atTop, |∑ j, γ j * u i j| ≤ N * |Real.log (w i)| := by
  obtain ⟨N, bound⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [bound, pos] with i hi hp
  have lo := Real.log_le_log (pow_pos hp N) hi.1
  have up := Real.log_le_log (pow_pos hp N) hi.2
  rw [Real.log_pow, Real.log_exp] at lo
  rw [Real.log_pow, Real.log_inv, Real.log_exp, neg_neg] at up
  have lower := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log (w i))) (Nat.cast_nonneg N)
  rw [mul_neg] at lower
  exact abs_le.mpr ⟨lower.trans up, by linarith⟩

end Factors

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

end Hilbert16.CleanRoom
