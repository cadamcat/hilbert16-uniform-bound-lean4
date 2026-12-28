import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.Retest.PrefixSupport
/-! # Nonnegative-order monomials are bounded near the base

A monomial of positive order tends to zero along every regime of the
chart, so by the box lemma it is below one on an ordinary ball about the
base with the free inputs of the anchors. A monomial of order zero is
the constant one. Such a monomial is therefore a bounded formula leaf.
Source: `05-elimination.tex:283–293`, `04-calculus.tex:197–205`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

theorem exponentOfCoordinates_eq_zero_iff (γ : Space m) :
    exponentOfCoordinates m γ = 0 ↔ γ = 0 := by
  constructor
  · intro h
    apply (exponentCoordinateEquiv m).injective
    change exponentOfCoordinates m γ = exponentOfCoordinates m 0
    rw [h, exponentOfCoordinates_zero]
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- A nonnegative-order monomial is bounded near the base, with the free
inputs of the anchors. -/
theorem monomial_boundedNear (P : RealPacketField T F n b) (A : PacketRegimeWitness P.core)
    (γ : Space m) (h : 0 ≤ exponentOfCoordinates m γ) :
    PacketFormula.BoundedNear A.point b (fun x => Real.exp (-(∑ i, γ i * P.scale x i))) := by
  rcases h.lt_or_eq with hs | hz
  · obtain ⟨r, hr, box⟩ := ordinary_free_box A
      (fun z => P.monomial (exponentOfCoordinates m γ) z < 1)
      (fun B => (strict_monomial_decay P B hs).eventually (gt_mem_nhds one_pos)) 0
    obtain ⟨r₂, hr₂, sub⟩ := Metric.isOpen_iff.mp P.core.ordinaryDomain_open b
      P.core.ordinary_contains
    refine ⟨min r r₂, 1, lt_min hr hr₂, one_pos, ?_⟩
    filter_upwards [box] with q hq t ht
    let z : Space (n + k) := Fin.append t (fun j => A.point q (Fin.natAdd n j))
    have inside : z ∈ P.core.realDomain := by
      rw [P.core.real_domain_product]
      have hf := ((P.core.real_domain_product _).mp (A.admissible q)).2
      refine ⟨?_, ?_⟩
      · have e : (fun j => z (Fin.castAdd k j)) = t := funext fun j => by simp [z]
        rw [e]
        exact sub (Metric.ball_subset_ball (min_le_right r r₂) ht)
      · convert hf using 1
        funext j
        simp [z]
    have near : ∀ j, dist (z (Fin.castAdd k j)) (b j) < r := by
      intro j
      have e : z (Fin.castAdd k j) = t j := by simp [z]
      rw [e]
      exact lt_of_le_of_lt (dist_le_pi_dist t b j)
        (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left r r₂))
    have free : ∀ i, |z (Fin.natAdd n i) - A.point q (Fin.natAdd n i)| ≤ 0 := by
      intro i
      simp [z]
    have lt := hq z inside near free
    have eq : P.monomial (exponentOfCoordinates m γ) z = Real.exp (-(∑ i, γ i * P.scale z i)) := by
      simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates]
    rw [eq] at lt
    rw [abs_of_pos (Real.exp_pos _)]
    exact lt.le
  · have h0 : γ = 0 := (exponentOfCoordinates_eq_zero_iff γ).mp hz.symm
    refine ⟨1, 1, one_pos, one_pos, Filter.Eventually.of_forall fun q t _ => ?_⟩
    simp [h0]

#print axioms exponentOfCoordinates_eq_zero_iff
#print axioms monomial_boundedNear

end Hilbert16.CleanRoom
