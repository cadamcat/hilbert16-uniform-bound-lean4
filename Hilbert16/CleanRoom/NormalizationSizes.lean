import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Visibility and negligibility under leading normalization -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A nonnegative-order monomial is bounded by one on a tail.
The order-zero case is identically one.
Source: `02-flags.tex:17–49`, `05-elimination.tex:687–705`. -/
theorem monomial_eventually_le (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    {ν : Retest.FlagExponent m} (hn : 0 ≤ ν) :
    ∀ᶠ a in atTop, |P.monomial ν (A.point a)| ≤ 1 := by
  rcases hn.eq_or_lt with he | hp
  · have eq : exponentCoordinates m ν = 0 := by
      rw [← he, ← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
    exact Eventually.of_forall fun a => by simp [RealPacketField.monomial, eq]
  · have decay := Hilbert16.EliminationCenterPackages.flag_monomial_tendsto_zero A.flag ν hp
    filter_upwards [decay.eventually (gt_mem_nhds zero_lt_one)] with a ha
    have eq : P.scale (A.point a) = A.flag.scale a := by
      funext i
      rw [RealPacketField.scale, dite_eq_left (A.admissible a)]
      exact (A.flag_scale a i).symm
    rw [RealPacketField.monomial, eq, abs_of_pos (Real.exp_pos _)]
    exact le_of_lt ha

/-- A fixed visible divisor consumes only its floor exponent.
Source: `05-elimination.tex:593–605,687–705`. -/
theorem floor_product (δ : NumericalWidth) {f a g : ℕ → ℝ}
    (fact : ∀ᶠ j in atTop, f j = a j * g j) (small : ∀ᶠ j in atTop, |a j| ≤ 1)
    (visible : Visible δ a) :
    (Visible δ f ↔ Visible δ g) ∧ (FloorNegligible δ f ↔ FloorNegligible δ g) := by
  obtain ⟨K,hK,lower⟩ := visible
  have cmp : ∀ᶠ j in atTop, δ.value j ^ K * |g j| ≤ |f j| ∧ |f j| ≤ |g j| := by
    filter_upwards [fact, small, lower] with j he hs hl
    rw [he, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg _),
      mul_le_of_le_one_left (abs_nonneg _) hs⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨N,hN,bound⟩
    exact ⟨N,hN,(bound.and cmp).mono fun _ h => h.1.trans h.2.2⟩
  · rintro ⟨N,hN,bound⟩
    refine ⟨K+N, by omega, ?_⟩
    filter_upwards [bound, cmp] with j hb h
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left hb (pow_pos (δ.positive j) K).le).trans h.1
  · intro h N
    filter_upwards [h (K+N), cmp] with j hb hc
    rw [Real.norm_eq_abs, pow_add] at hb
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left (hc.1.trans hb) (pow_pos (δ.positive j) K)
  · intro h N
    filter_upwards [h N, cmp] with j hb hc
    simpa only [Real.norm_eq_abs] using hc.2.trans (show |g j| ≤ _ by
      simpa only [Real.norm_eq_abs] using hb)

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)

def leadingSize : ℕ → ℝ := X.field.monomial (X.firstExponent i h) ∘ X.anchors.point

/-- The selected quotient retains the two floor alternatives when
its current leading monomial is visible.
Source: `05-elimination.tex:687–705`. -/
theorem normalization_floor (δ : NumericalWidth) (visible : Visible δ (X.leadingSize i h))
    {R : RealPacketField X.Tag X.F X.n X.b}
    (ok : X.history.packet (X.division i h) = some R) :
    (Visible δ (X.samples i) ↔ Visible δ (R.value ∘ X.anchors.point)) ∧
    (FloorNegligible δ (X.samples i) ↔ FloorNegligible δ (R.value ∘ X.anchors.point)) := by
  have valid := X.history.packet_result _ ok
  have actual := (X.normalized i h ok).2.2
  exact floor_product δ ((PacketFormula.result_tail X.slots X.anchors valid).mono
    fun a ha => actual _ ha) (monomial_eventually_le X.field X.anchors (X.first_nonnegative i h)) visible

#print axioms normalization_floor

end Endpoint
end Hilbert16.CleanRoom
