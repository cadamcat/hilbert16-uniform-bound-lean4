import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.UnitAtSamples
import Hilbert16.CleanRoom.Tools.UnitWitness
import Hilbert16.CleanRoom.UnitOrders
import Hilbert16.Retest.PrefixSupport
/-! # Divisors of the prescribed opening unit

Ordinary exponentials and their fixed powers have no negative
exponents. In contrast, cancellation of the value across an analytic
call can leave a nonmoderate divisor in the prescribed expression.
Source: `05-elimination.tex:49–58,69–82,283–294,405–423,593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.OpeningCharge

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

theorem constant_admitted (ps : List Instruction) (scale : ℕ → Space m) (width : ℕ → ℝ) :
    (PacketFormula.const 1 : PacketFormula d n m k).moderateDivisors ps scale width :=
  PacketFormula.moderateDivisors_of_zero ps (PacketFormula.zero_const_orders ps 1) scale width

theorem log_admitted (ps : List Instruction) (scale : ℕ → Space m) (width : ℕ → ℝ)
    (c : ℝ) (u : Space n) :
    (PacketFormula.logUnit c u : PacketFormula d n m k).moderateDivisors ps scale width :=
  PacketFormula.moderateDivisors_of_zero ps (PacketFormula.zero_log_orders ps c u) scale width

theorem log_power_admitted (ps : List Instruction) (scale : ℕ → Space m) (width : ℕ → ℝ)
    (c : ℝ) (u : Space n) (p : ℕ) :
    ((PacketFormula.logUnit c u : PacketFormula d n m k).pow p).moderateDivisors ps scale width :=
  PacketFormula.moderateDivisors_of_zero ps (PacketFormula.zero_log_power_orders ps c u p) scale width

theorem identity_quotient_rejected (ps : List Instruction) :
    ¬ trial.unit.moderateDivisors ps (atScale ∘ sample) (trial.formula.eval 0 atScale ∘ sample) := by
  intro allowed
  have term := unit_term (d := 1) (n := 1) (k := 1) ps
  have pay := allowed (-δ) term.1 term.2
  rw [neg_neg] at pay
  exact trial_not_moderate pay

#print axioms constant_admitted
#print axioms log_admitted
#print axioms log_power_admitted
#print axioms identity_quotient_rejected

end Hilbert16.CleanRoom.OpeningCharge
