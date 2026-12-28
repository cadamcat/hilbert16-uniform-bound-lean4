import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The surviving lower terms of the normalized center polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d : ℕ} {T : Type} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Read the numerical normalized values of the original slot
at the exact selected inputs of a unit chart.
Source: `05-elimination.tex:627–635,687–705,750–755`. -/
theorem Endpoint.unit_quotient (X : Endpoint source) (i : Fin (X.d + 1))
    (h : X.UnitAt i) (nz : ¬ (X.slots i).core.tree.array.IsZero) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto
      (fun a => ((X.samples i a / X.field.monomial (X.firstExponent i nz)
        (X.anchors.point a) : ℝ) : ℂ)) atTop (𝓝 c) := by
  obtain ⟨hz, ok, _, lim⟩ := h
  obtain ⟨ne, tends⟩ := lim true
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have actual := (X.normalized i nz (Option.some_get ok).symm).2.2
  refine ⟨_, ne, tends.congr' ?_⟩
  filter_upwards [PacketFormula.result_tail X.slots X.anchors res] with a ha
  change _ = (((X.slots i).value (X.anchors.point a) / _ : ℝ) : ℂ)
  have mon : X.field.monomial (X.firstExponent i nz) (X.anchors.point a) ≠ 0 :=
    Real.exp_ne_zero _
  rw [actual _ ha, mul_div_cancel_left₀ _ mon]

namespace PacketFormula

variable (f : PacketFormula d n m k) (z : Fin n) {p l : ℕ}
  (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)

/-- The even powers all have the same weight after scaling.
Source: `05-elimination.tex:733–743,750–766`. -/
theorem center_quotient (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (x : Space (n + k)) (s : ℝ) :
    (f.centerSum z p l (p - 1)).eval base scale x / s ^ (2 * l) =
      ∑ i ∈ Finset.range (p - 1),
        (ambientJet (List.replicate i (Fin.castAdd k z)) (f.eval base scale) x /
          s ^ (p - i)) ^ (2 * (l / (p - i))) := by
  rw [eval_centerSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_iterate_deriv, div_pow, ← pow_mul, Nat.mul_comm (p - i),
    degree_identity p l multiple i (Finset.mem_range.mp hi)]

/-- A nonzero limit of the actual center quotient forces a nonzero
lower coefficient of the limiting polynomial. The quotient limits
are taken on the same inputs for every derivative.
Source: `05-elimination.tex:777–796`. -/
theorem surviving_coefficient (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (pos : 0 < l)
    (x : ℕ → Space (n + k)) (s γ : ℕ → ℝ)
    (limits : ∀ i < p - 1,
      Tendsto (fun a => ambientJet (List.replicate i (Fin.castAdd k z)) (f.eval base scale) (x a) /
        s a ^ (p - i)) atTop (𝓝 (γ i)))
    {c : ℂ} (nz : c ≠ 0)
    (unit : Tendsto (fun a =>
      (((f.centerSum z p l (p - 1)).eval base scale (x a) / s a ^ (2 * l) : ℝ) : ℂ))
        atTop (𝓝 c)) : ∃ i < p - 1, γ i ≠ 0 := by
  by_contra all
  have vanish (i : ℕ) (hi : i < p - 1) : γ i = 0 :=
    of_not_not fun h => all ⟨i,hi,h⟩
  have zero : Tendsto (fun a => (f.centerSum z p l (p - 1)).eval base scale (x a) /
      s a ^ (2 * l)) atTop (𝓝 0) := by
    simp_rw [center_quotient f z base scale multiple]
    rw [← Finset.sum_const_zero (s := Finset.range (p - 1)) (M := ℝ)]
    apply tendsto_finsetSum
    intro i hi
    have lt := Finset.mem_range.mp hi
    have e : 2 * (l / (p - i)) ≠ 0 := by
      intro hz
      have degree := degree_identity p l multiple i lt
      rw [hz, zero_mul] at degree
      omega
    simpa only [vanish i lt, zero_pow e] using (limits i lt).pow (2 * (l / (p - i)))
  have zero' := Complex.continuous_ofReal.continuousAt.tendsto.comp zero
  rw [Complex.ofReal_zero] at zero'
  exact nz (tendsto_nhds_unique unit zero')

#print axioms surviving_coefficient

end PacketFormula
end Hilbert16.CleanRoom
