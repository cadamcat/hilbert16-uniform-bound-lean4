import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.CoarseFloorSize
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The negligible monomial on all regimes of the realized chart

Remove the bounded unit at the selected inputs. The resulting
power upper bound compares two exponent vectors in the same flag
order. It therefore holds along every regime on this chart.
Source: `02-flags.tex:17–49`, `05-elimination.tex:593–605,700–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {J : Endpoint source}
  {i : Fin (J.d + 1)} {w : StageWidth J}

theorem Factors.exponential_upper_transfer (A B : FlagSequence F) (ν γ : Space m) (N : ℕ)
    (bound : ∀ᶠ j in atTop, exponential γ (A.scale j) ≤ exponential ν (A.scale j) ^ N) :
    ∀ᶠ j in atTop, exponential γ (B.scale j) ≤ exponential ν (B.scale j) ^ N := by
  have inv : ∀ᶠ j in atTop, exponential (-ν) (A.scale j) ^ N ≤ exponential (-γ) (A.scale j) := by
    filter_upwards [bound] with j hj
    rw [exponential_neg, exponential_neg, inv_pow]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (exponential_pos _ _) hj
  filter_upwards [exponential_power_transfer A B inv] with j hj
  rw [exponential_neg, exponential_neg, inv_pow] at hj
  by_contra! h
  exact hj.not_gt (by
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (pow_pos (exponential_pos _ _) _) h)

theorem Endpoint.monomial_at_flag (J : Endpoint source) (B : PacketRegimeWitness J.field.core)
    (ν : Retest.FlagExponent J.m) (q : ℕ) :
    J.field.monomial ν (B.point q) =
      Factors.exponential (exponentCoordinates J.m ν) (B.flag.scale q) := by
  have eq : J.field.scale (B.point q) = B.flag.scale q := by
    funext j
    rw [RealPacketField.scale, dite_eq_left (B.admissible q)]
    exact (B.flag_scale q j).symm
  rw [RealPacketField.monomial, eq]
  rfl

theorem Width.Regular.square_le_monomial (reg : w.Regular J) :
    ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ 2 ≤
      J.field.monomial (exponentOfCoordinates J.m w.exponent) (J.anchors.point a) := by
  obtain ⟨c, _, lim⟩ := reg.2.2
  have small := reg.vanishes.2.mul lim
  rw [zero_mul] at small
  filter_upwards [small.eventually (ge_mem_nhds one_pos)] with a ha
  rw [pow_two]
  conv_lhs => rhs; rw [Width.current_product]
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ha

theorem Endpoint.negligible_monomial (reg : w.Regular J)
    (nz : ¬ (J.slots i).core.tree.array.IsZero)
    (bound : ∀ M : ℕ, ∀ᶠ a in atTop,
      |J.leadingSize i nz a| ≤ w.current J (J.anchors.point a) ^ M)
    (B : PacketRegimeWitness J.field.core) (M : ℕ) :
    ∀ᶠ a in atTop, J.field.monomial (J.firstExponent i nz) (B.point a) ≤
      J.field.monomial (exponentOfCoordinates J.m w.exponent) (B.point a) ^ M := by
  simp only [J.monomial_at_flag, exponentCoordinates_ofCoordinates]
  apply Factors.exponential_upper_transfer J.anchors.flag
  filter_upwards [bound (2 * M), reg.square_le_monomial] with a ha lower
  rw [pow_mul] at ha
  have old := (le_abs_self _).trans (ha.trans (pow_le_pow_left₀ (sq_nonneg _) lower M))
  simpa only [leadingSize, Function.comp_apply, J.monomial_at_flag J.anchors,
    exponentCoordinates_ofCoordinates] using old

#print axioms Factors.exponential_upper_transfer
#print axioms Width.Regular.square_le_monomial
#print axioms Endpoint.negligible_monomial

end Hilbert16.CleanRoom
