import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SourceRetention
/-! # Source retention under a product loss

Source: 03-separation.tex:174–205; 04-calculus.tex:403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Retain the same original index through a product whose precision is scaled
by at least one half. Proof sketch: unpack the input index and reuse it. Rewrite
mechanism, cost, precision and costLower using the four identities. For each
factor, multiply the original bound by `1/2`, then use positivity and the lower
bound on `lambda`. Activity follows from threshold implication and the fact
that a nonzero product requires a nonzero original factor.
Source: 03-separation.tex:174–205; 04-calculus.tex:403–489. -/
theorem productSource_factor_retained {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    (B : DifferentiatedPacketBounds A E) {a : ι} {sign : Bool} {j : Fin m}
    {H Hs : RateThreshold m} (s : PacketSource (E a) sign j Hs)
    (t : PacketSource (E a) sign j H)
    (hready : ∀ u, H.Ready (A.test a).path u → Hs.Ready (A.test a).path u)
    (lambda theta : ℝ) (hlambda : (1 / 2 : ℝ) ≤ lambda)
    (hmechanism : t.mechanism = s.mechanism) (hcost : t.cost = s.cost)
    (hprecision : t.precision = lambda * s.precision)
    (hcostLower : t.costLower = s.costLower)
    (hvalue : ∀ z, t.value z ≠ 0 → s.value z ≠ 0)
    (hs : SourceFactorRetained B s theta) :
    SourceFactorRetained B t (theta / 2) := by
  rcases hs with ⟨base, hmember, hsign, hband, hmech, hcost_eq, hprec_le, hcostLower_le, hactive⟩
  refine ⟨base, hmember, hsign, hband, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmechanism]
    exact hmech
  · exact hcost.trans hcost_eq
  · have h1 : (theta / 2) * base.term.precision = (1 / 2) * (theta * base.term.precision) := by ring
    have h2 : (1 / 2 : ℝ) * (theta * base.term.precision) ≤ (1 / 2) * s.precision :=
      mul_le_mul_of_nonneg_left hprec_le (by norm_num)
    have h3 : (1 / 2 : ℝ) * s.precision ≤ lambda * s.precision :=
      mul_le_mul_of_nonneg_right hlambda (le_of_lt s.precision_positive)
    rw [hprecision]
    linarith
  · rw [hcostLower]
    by_cases htheta : theta < 0
    · have hneg : (theta / 2) * base.term.costLower ≤ 0 := by
        have hhalf : theta / 2 ≤ 0 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hhalf (le_of_lt base.term.costLower_positive)
        rw [zero_mul] at hmul
        exact hmul
      have hpos : 0 ≤ s.costLower := le_of_lt s.costLower_positive
      linarith
    · have hhalf : theta / 2 ≤ theta := by linarith
      have hle : (theta / 2) * base.term.costLower ≤ theta * base.term.costLower :=
        mul_le_mul_of_nonneg_right hhalf (le_of_lt base.term.costLower_positive)
      linarith
  · intro z hz hready_z htval
    exact hactive z hz (hready z.re hready_z) (hvalue z htval)

end Hilbert16.IndependentDerivatives
