import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.FormalRateTranslation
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

end CurrentRoom

end Hilbert16.PacketCalculus
