import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
/-!
# The frame charge unit clears the denominators of the state powers
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint

/- Proof sketch. `q.2.den ∣ ∏_{x ∈ F.profilePowers} x.2.den` (`Finset.dvd_prod_of_mem`), so
`frameUnit F = q.2.den * m`; then `(q.2.den * m : ℚ) * q.2 = m * q.2.num` is an integer
(`Rat.mul_den_eq_num`), whose denominator is `1` (`Rat.intCast_den` / `Rat.den_intCast`). -/
/-- `frameUnit F · b` is an integer for every state power `b` of the frame. -/
theorem frameUnit_den (F : TerminalAnalyticFrame) {q : ℚ × ℚ} (hq : q ∈ F.profilePowers) :
    (((frameUnit F : ℕ) : ℚ) * q.2).den = 1 := by
  have hdvd : q.2.den ∣ frameUnit F := Finset.dvd_prod_of_mem (fun x => x.2.den) hq
  obtain ⟨m, hm⟩ := hdvd
  have hcast : (((frameUnit F : ℕ) : ℚ) * q.2) = (m : ℚ) * (q.2.num : ℚ) := by
    rw [hm]
    push_cast
    calc
      (q.2.den : ℚ) * (m : ℚ) * q.2 = (m : ℚ) * ((q.2.den : ℚ) * q.2) := by ring
      _ = (m : ℚ) * (q.2.num : ℚ) := by rw [Rat.den_mul_eq_num]
  have hint : (((m : ℤ) * q.2.num : ℤ) : ℚ) = (m : ℚ) * (q.2.num : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast]
  rw [hcast, ← hint]
  exact Rat.den_intCast ((m : ℤ) * q.2.num)

end Hilbert16.PowerAnnuli
