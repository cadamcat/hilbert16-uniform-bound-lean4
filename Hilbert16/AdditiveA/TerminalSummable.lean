import Hilbert16.AdditiveA.GeneratorPositive
import Hilbert16.AdditiveA.Pending.ChargeFamilySummable
import Hilbert16.AdditiveA.Pending.ChargeSupport
import Hilbert16.AdditiveA.Pending.LateMul
import Hilbert16.AdditiveA.Pending.LeadOrder
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalDescent
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Summability of the additive terminal families

All formal factors other than the charge shift involve only nodes after the
leading node of the outer clock, at which the exact charge shift has a positive
exponent; the small arguments are strictly positive and at each charge only
finitely many prefactors occur. Hence the coefficient-weighted terminal families
are summable. Source: `06-additive.tex:1253–1269,1394–1434`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/-- The germ of the zero function is zero. -/
theorem ordinaryGermAt_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

/-- For a large inner clock the coefficient-weighted terminal family of
admissible data is summable. Source: `06-additive.tex:1253–1269,1394–1434`. -/
theorem additiveA_large_summable {X : AdditiveATerminalData a} (hX : X.Admissible C)
    (G : PrimitiveFlagMap (.additiveA S C) D) {r : Fin G.primaryCount}
    (hr : G.clockExpression 0 = .primary r) (word : List (Fin a)) (sign : Bool) :
    ArraySummable fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p := by
  obtain ⟨r1, h1⟩ := additiveA_outer_primary G
  have hord := additiveA_lead_order G hr h1
  have hl0 := Classical.choose_spec (G.primary r).positive_leading
  change 0 < (G.primary r).coefficient (primaryLead (G.primary r)) ∧
    ∀ j, j < primaryLead (G.primary r) → (G.primary r).coefficient j = 0 at hl0
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hq : ∀ α, ArrayLate (primaryLead (G.primary r1)) (formalClockPower D α (G.clockExpression 0)) :=
    fun α => by rw [hr]; exact (formalClockPower_late α r).mono hord.le
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1)) (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlq : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 0)) := by
    rw [hr]; exact (formalClockLog_late r).mono hord.le
  have hlQ : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]; exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (X.largeGenerator G g) := by
    intro g
    fin_cases g
    · exact (hq _).mul (hQ _)
    · exact hQ _
    · exact hq _
    · exact ((hq _).mul (hQ _)).mul (hlQ.sub hlq)
    · exact (hQ _).mul hlQ
    · exact (hQ _).mul hlq
    · exact (hq _).mul hlq
  have hz := formalCharge_support G h1
  rw [hr] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1))
    ((G.primary r1).coefficient - (G.primary r).coefficient)
    (fun j hj => by simp [hl1.2 j hj, hl0.2 j (hj.trans hord)])
    (by simp [hl0.2 _ hord, hl1.1]) (formalCharge G) hz
    (fun π : ℤ × ℤ × ℕ × ℕ => X.innerPower G π.1 * X.outerPower G π.2.1 *
      formalClockLog D (G.clockExpression 0) ^ π.2.2.1 *
      formalClockLog D (G.clockExpression 1) ^ π.2.2.2)
    (fun π => (((hq _).mul (hQ _)).mul (hlq.pow _)).mul (hlQ.pow _))
    (X.largeGenerator G) (additiveA_largeGenerator_positive X G hr h1) hgl
    (X.largeGerm G word sign)
    (fun N => (hX.large_prefactors word sign N).subset fun π ⟨κ, hκ⟩ => ⟨κ, fun h0 => hκ (by
      simp only [AdditiveATerminalData.largeGerm, h0, Pi.zero_apply]
      exact ordinaryGermAt_zero)⟩)
  have e : (fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p) = fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      (formalCharge G ^ p.1 * (X.innerPower G p.2.1.1 * X.outerPower G p.2.1.2.1 *
        formalClockLog D (G.clockExpression 0) ^ p.2.1.2.2.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2.2.2) *
        ∏ g, X.largeGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.largeMonomial]
    ring
  rw [e]
  exact h

/-- For a bounded inner clock the coefficient-weighted terminal family of
admissible data is summable. Source: `06-additive.tex:1253–1269,1394–1434`. -/
theorem additiveA_bounded_summable {X : AdditiveATerminalData a} (hX : X.Admissible C)
    (G : PrimitiveFlagMap (.additiveA S C) D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) :
    ArraySummable fun p => CoefficientArray.constantHom m _ (X.boundedGerm G v word sign p) *
      X.boundedMonomial G p := by
  obtain ⟨r1, h1⟩ := additiveA_outer_primary G
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1)) (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlQ : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]; exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (X.boundedGenerator G g) := by
    intro g
    fin_cases g
    · exact hQ _
    · exact (hQ _).mul hlQ
  have hz := formalCharge_support G h1
  rw [hv, sub_zero] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1)) (G.primary r1).coefficient
    (fun j hj => hl1.2 j hj) hl1.1 (formalCharge G) hz
    (fun π : ℤ × ℕ => X.outerPower G π.1 * formalClockLog D (G.clockExpression 1) ^ π.2)
    (fun π => (hQ _).mul (hlQ.pow _))
    (X.boundedGenerator G) (additiveA_boundedGenerator_positive X G h1) hgl
    (X.boundedGerm G v word sign)
    (fun N => (hX.bounded_prefactors word sign N).subset fun π ⟨κ, hκ⟩ => ⟨κ, fun h0 => hκ (by
      simp only [AdditiveATerminalData.boundedGerm, h0, Pi.zero_apply]
      exact ordinaryGermAt_zero)⟩)
  have e : (fun p => CoefficientArray.constantHom m _ (X.boundedGerm G v word sign p) *
      X.boundedMonomial G p) = fun p => CoefficientArray.constantHom m _ (X.boundedGerm G v word sign p) *
      (formalCharge G ^ p.1 * (X.outerPower G p.2.1.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2) *
        ∏ g, X.boundedGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.boundedMonomial]
    ring
  rw [e]
  exact h

end Hilbert16.AdditiveA
