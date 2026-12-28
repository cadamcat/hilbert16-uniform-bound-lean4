import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedKeep
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Inputs, rates and readiness carried to a certified test

Tests on the same packet path have the same inputs and rates, so a terminal isolation whose next test runs on the path
of a certified test has the inputs and rates of the certified test, and through its clauses those of the member. A
response has the inputs of its seed family. Points ready at the levels `q` are eventually ready at every threshold of
rate and gap expressions, as the certified families ask of their points.
Source: `02-flags.tex:288–336`; `03-separation.tex:78–112,1335–1354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Tests on the same packet path have the same inputs. -/
theorem input_eq_of_samePacketPath {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (h : SamePacketPath T T') (z : ℂ) : T.input z = T'.input z := by
  unfold PacketTest.input
  rw [h.1, h.2.2.2.2.2]

/-- Tests with the same inputs have the same inputs at every point. -/
theorem input_eq_of_sameInputs {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (h : T.SameInputs T') (z : ℂ) : T.input z = T'.input z :=
  input_eq_of_samePacketPath h z

/-- Tests with the same inputs have the same rates. -/
theorem rate_eq_of_sameInputs {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (h : T.SameInputs T') (i : Fin m) (u : ℝ) : T.path.rate i u = T'.path.rate i u :=
  rate_eq_of_samePacketPath h i u

/-- Points ready at the levels `q` are eventually ready at every threshold of rate and gap expressions. -/
theorem eventually_ready_of_levels {P : ℕ → FreePath F} {u : ℕ → ℝ}
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (P q) (u q)) (H : RateThreshold m)
    (rateGap : ∀ e ∈ H.comparisons, RateGapExpression e.1) : ∀ᶠ q in atTop, H.Ready (P q) (u q) := by
  obtain ⟨q₀, hq₀⟩ := exists_level_ready (F := F) rateGap
  filter_upwards [eventually_ge_atTop ⌈q₀⌉₊] with q hq
  exact hq₀ q ((Nat.le_ceil q₀).trans (by exact_mod_cast hq)) (P q) (u q) (ready q)

#print axioms input_eq_of_samePacketPath
#print axioms input_eq_of_sameInputs
#print axioms rate_eq_of_sameInputs
#print axioms eventually_ready_of_levels

end Hilbert16.CleanRoom
