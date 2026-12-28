import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Rate translations before independent differentiation

The exact rate-difference equations hold on common original ambient rooms.
Their independent jets and the later monomial correction are therefore
identities before substituting an angular path or taking a truncation.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign sign' : Bool} {band band' : Fin m}

namespace CurrentRoom

def translationExponent (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (i : Fin m) (x : ComplexSpace (n + k)) : ℂ :=
  (∑ l ∈ Finset.univ.filter (i < ·),
    (F.coefficient i l : ℂ) * (room.scaleValue l x - outer.scaleValue l x)) +
      (C.background sign band i).value (room.background i) x -
        (C.background sign' band' i).value (outer.background i) x

/-- The actual independent-coordinate logarithm difference is exactly
the triangular exponent, including the original background difference. -/
theorem logarithm_difference (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain ∩ outer.domain) :
    (C.logarithm sign band i).value (room.logarithm i) x -
      (C.logarithm sign' band' i).value (outer.logarithm i) x =
        room.translationExponent outer i x := by
  rw [(room.flag_equations x hx.1).2 i hi, (outer.flag_equations x hx.2).2 i hi]
  simp only [translationExponent, scaleValue, mul_sub, Finset.sum_sub_distrib]
  rw [triangular_sum i (fun l => Complex.exp ((C.logarithm sign band l).value (room.logarithm l) x)),
    triangular_sum i (fun l => Complex.exp ((C.logarithm sign' band' l).value (outer.logarithm l) x))]
  ring

/-- The numerical dependent-rate equation is already an identity of
the actual ambient functions. Source: 04-calculus.tex:317–329. -/
theorem rate_difference (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain ∩ outer.domain) :
    room.scaleValue i x - outer.scaleValue i x =
      outer.scaleValue i x * (Complex.exp (room.translationExponent outer i x) - 1) := by
  rw [← room.logarithm_difference outer i hi x hx]
  simp only [scaleValue, Complex.exp_sub]
  field_simp

/-- Free scales are literally the same independent coordinate in both
rooms, so their rate difference vanishes there. -/
theorem free_rate_difference (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (l : Fin k)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain ∩ outer.domain) :
    room.scaleValue (F.freeNode l) x - outer.scaleValue (F.freeNode l) x = 0 := by
  rw [room.free_scale l x hx.1, outer.free_scale l x hx.2, sub_self]

/-- The dependent-rate identity retains every ambient independent
derivative word, without differentiation along the path. -/
theorem rate_difference_jets (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k))
    (hx : x ∈ room.domain ∩ outer.domain) :
    complexIndependentJet word (fun y => room.scaleValue i y - outer.scaleValue i y) x =
      complexIndependentJet word (fun y => outer.scaleValue i y *
        (Complex.exp (room.translationExponent outer i y) - 1)) x := by
  apply (complexIndependentJet_eventuallyEq _ word).self_of_nhds
  filter_upwards [(room.domain_open.inter outer.domain_open).mem_nhds hx] with y hy
  exact room.rate_difference outer i hi y hy

/-- A dependent scale power has only strictly later shift exponents
and the actual analytic background factor. Source: 04-calculus.tex:330–336. -/
theorem dependent_scale_power (room : CurrentRoom C sign band)
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) (p : ℕ)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    (room.scaleValue i x) ^ p =
      Complex.exp ((p : ℂ) * (C.background sign band i).value (room.background i) x) *
        ∏ l ∈ Finset.univ.filter (i < ·),
          Complex.exp (((p : ℂ) * (F.coefficient i l : ℂ)) * room.scaleValue l x) := by
  classical
  rw [scaleValue, ← Complex.exp_nat_mul, (room.flag_equations x hx).2 i hi]
  change Complex.exp ((p : ℂ) * ((∑ l, (F.coefficient i l : ℂ) * room.scaleValue l x) + _)) = _
  rw [triangular_sum i (fun l => room.scaleValue l x), mul_add, Complex.exp_add,
    Finset.mul_sum, Complex.exp_sum]
  simp only [mul_assoc]
  exact mul_comm _ _

def laterMonomialValue (room : CurrentRoom C sign band) (j : Fin m) (γ : Space m)
    (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (-∑ i : LaterRate j, (γ i.val : ℂ) * room.scaleValue i.val x)

def laterMonomialDifferenceExponent (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (j : Fin m) (γ : Space m)
    (x : ComplexSpace (n + k)) : ℂ :=
  -∑ i : LaterRate j, (γ i.val : ℂ) * (room.scaleValue i.val x - outer.scaleValue i.val x)

/-- The same rate differences give the exact later exponential correction
before any Taylor expansion. Source: 04-calculus.tex:337–350. -/
theorem later_monomial_translation (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (j : Fin m) (γ : Space m)
    (x : ComplexSpace (n + k)) :
    room.laterMonomialValue j γ x = outer.laterMonomialValue j γ x *
      Complex.exp (room.laterMonomialDifferenceExponent outer j γ x) := by
  unfold laterMonomialValue laterMonomialDifferenceExponent
  rw [← Complex.exp_add]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem later_monomial_translation_jets (room : CurrentRoom C sign band)
    (outer : CurrentRoom C sign' band') (j : Fin m) (γ : Space m)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word (room.laterMonomialValue j γ) x =
      complexIndependentJet word (fun y => outer.laterMonomialValue j γ y *
        Complex.exp (room.laterMonomialDifferenceExponent outer j γ y)) x := by
  have hf : room.laterMonomialValue j γ = fun y => outer.laterMonomialValue j γ y *
      Complex.exp (room.laterMonomialDifferenceExponent outer j γ y) :=
    funext (room.later_monomial_translation outer j γ)
  rw [hf]

end CurrentRoom

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.CurrentRoom.logarithm_difference
#print axioms Hilbert16.PacketCalculus.CurrentRoom.rate_difference
#print axioms Hilbert16.PacketCalculus.CurrentRoom.free_rate_difference
#print axioms Hilbert16.PacketCalculus.CurrentRoom.rate_difference_jets
#print axioms Hilbert16.PacketCalculus.CurrentRoom.dependent_scale_power
#print axioms Hilbert16.PacketCalculus.CurrentRoom.later_monomial_translation
#print axioms Hilbert16.PacketCalculus.CurrentRoom.later_monomial_translation_jets
