import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.GermSumSubring
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Coefficient subrings of terminal arrays -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Arrays whose coefficients all lie in a fixed subring of the ordinary germs. -/
private def coeffSubring {m n : ℕ} {b : Space n} (S : Subring (ComplexOrdinaryGerm b)) :
    Subring (FlagArray m n b) where
  carrier := {x | ∀ ν, x.coeff ν ∈ S}
  zero_mem' := fun ν => by
    rw [Hilbert16.Retest.CoefficientArray.coeff_zero]
    exact S.zero_mem
  one_mem' := fun ν => by
    rw [Hilbert16.Retest.CoefficientArray.coeff_one]
    split_ifs with h
    · exact S.one_mem
    · exact S.zero_mem
  add_mem' := fun hx hy ν => by
    rw [Hilbert16.Retest.CoefficientArray.coeff_add]
    exact S.add_mem (hx ν) (hy ν)
  neg_mem' := fun hx ν => by
    rw [Hilbert16.Retest.CoefficientArray.coeff_neg]
    exact S.neg_mem (hx ν)
  mul_mem' := fun hx hy ν => by
    rw [Hilbert16.Retest.CoefficientArray.coeff_mul]
    exact S.sum_mem fun p _ => S.mul_mem (hx p.1) (hy p.2)

/-- An infinite `finsum` vanishes, and a finite one is a finite sum of members. -/
private theorem finsum_mem_subring {ι : Type*} {b : Space n}
    (S : Subring (ComplexOrdinaryGerm b)) (f : ι → ComplexOrdinaryGerm b)
    (hf : ∀ i, f i ∈ S) : (∑ᶠ i, f i) ∈ S :=
  finsum_induction (fun x => x ∈ S) S.zero_mem (fun _ _ hx hy => S.add_mem hx hy) hf

/-- The coefficients of `arrayOfCoeff` are the prescribed values in the supported case
and zero in the discarded case. -/
private theorem coeff_arrayOfCoeff_mem {m n : ℕ} {b : Space n}
    (S : Subring (ComplexOrdinaryGerm b))
    {f : Hilbert16.Retest.FlagExponent m → ComplexOrdinaryGerm b} (hf : ∀ ν, f ν ∈ S) :
    ∀ ν, (arrayOfCoeff f).coeff ν ∈ S := by
  intro ν
  unfold arrayOfCoeff
  split_ifs with h
  · exact hf ν
  · simp

/-- The coefficientwise germ sum of a family with coefficients in `S` has all its
coefficients in `S`. -/
private theorem germSum_coeff_mem {m n : ℕ} {b : Space n} {ι : Type*}
    (S : Subring (ComplexOrdinaryGerm b)) (c : ι → ComplexOrdinaryGerm b)
    (M : ι → FlagArray m n b) (hc : ∀ i, c i ∈ S) (hM : ∀ i ν, (M i).coeff ν ∈ S) :
    ∀ ν, (germSum c M).coeff ν ∈ S := by
  intro ν
  refine coeff_arrayOfCoeff_mem S (f := fun ν => ∑ᶠ i, c i * (M i).coeff ν) (fun ν => ?_) ν
  exact finsum_mem_subring S _ fun i => S.mul_mem (hc i) (hM i ν)

/-- Use `coefficientArray_subring` to turn the coefficient hypotheses into
array membership. Expand the two monomials; powers, products, differences
and the finite generator vectors preserve membership. Split on the inner
clock expression: the primary case uses both clock powers and logarithms,
whereas the ordinary case uses only the outer ones. Apply
`germSum_coeff_mem_subring` to the resulting family. No convergence or
support argument is needed beyond those two coefficient closure lemmas.
Source: `06-additive.tex:1253–1434,1713–1748`; `07-regular.tex:433–447`. -/
theorem terminalArray_coeff_mem_subring (X : AdditiveATerminalData a)
    (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (S : Subring (ComplexOrdinaryGerm b))
    (hcharge : ∀ ν, (formalCharge G).coeff ν ∈ S)
    (houterPower : ∀ q : ℤ, ∀ ν, (X.outerPower G q).coeff ν ∈ S)
    (houterLog : ∀ ν, (formalClockLog D (G.clockExpression 1)).coeff ν ∈ S)
    (hinnerPower : ∀ r, G.clockExpression 0 = .primary r →
      ∀ q : ℤ, ∀ ν, (X.innerPower G q).coeff ν ∈ S)
    (hinnerLog : ∀ r, G.clockExpression 0 = .primary r →
      ∀ ν, (formalClockLog D (G.clockExpression 0)).coeff ν ∈ S)
    (hlarge : ∀ sign p, X.largeGerm G word sign p ∈ S)
    (hbounded : ∀ v, G.clockExpression 0 = .ordinary v →
      ∀ sign p, X.boundedGerm G v word sign p ∈ S) :
    ∀ sign ν, (additiveATerminalArray X G word sign).coeff ν ∈ S := by
  classical
  let T : Subring (FlagArray m n b) := coeffSubring S
  have hT : ∀ x : FlagArray m n b, x ∈ T ↔ ∀ ν, x.coeff ν ∈ S := fun x => Iff.rfl
  have hchargeT : formalCharge G ∈ T := (hT _).2 hcharge
  have houterPowT : ∀ q : ℤ, X.outerPower G q ∈ T := fun q => (hT _).2 (houterPower q)
  have houterLogT : formalClockLog D (G.clockExpression 1) ∈ T := (hT _).2 houterLog
  intro sign ν
  unfold additiveATerminalArray
  cases h0 : G.clockExpression 0 with
  | primary r =>
      have hinnerPowT : ∀ q : ℤ, X.innerPower G q ∈ T := fun q => (hT _).2 (hinnerPower r h0 q)
      have hinnerLogT : formalClockLog D (G.clockExpression 0) ∈ T := (hT _).2 (hinnerLog r h0)
      have hgenT : ∀ g : Fin 7, X.largeGenerator G g ∈ T := by
        intro g
        fin_cases g <;> dsimp only [AdditiveATerminalData.largeGenerator]
        · exact T.mul_mem (hinnerPowT 1) (houterPowT (-1))
        · exact houterPowT (-1)
        · exact hinnerPowT (-1)
        · exact T.mul_mem (T.mul_mem (hinnerPowT 1) (houterPowT (-1)))
            (T.sub_mem houterLogT hinnerLogT)
        · exact T.mul_mem (houterPowT (-1)) houterLogT
        · exact T.mul_mem (houterPowT (-1)) hinnerLogT
        · exact T.mul_mem (hinnerPowT (-1)) hinnerLogT
      refine germSum_coeff_mem S _ _ (hlarge sign) (fun p ν' => (hT _).1 ?_ ν') ν
      rw [AdditiveATerminalData.largeMonomial]
      exact T.mul_mem
        (T.mul_mem
          (T.mul_mem
            (T.mul_mem
              (T.mul_mem (T.pow_mem hchargeT p.1) (hinnerPowT p.2.1.1))
              (houterPowT p.2.1.2.1))
            (T.pow_mem hinnerLogT _))
          (T.pow_mem houterLogT _))
        (T.prod_mem fun g _ => T.pow_mem (hgenT g) _)
  | ordinary v =>
      have hgenT : ∀ g : Fin 2, X.boundedGenerator G g ∈ T := by
        intro g
        fin_cases g
        · dsimp [AdditiveATerminalData.boundedGenerator]
          exact houterPowT (-1)
        · dsimp [AdditiveATerminalData.boundedGenerator]
          exact T.mul_mem (houterPowT (-1)) houterLogT
      refine germSum_coeff_mem S _ _ (hbounded v h0 sign) (fun p ν' => (hT _).1 ?_ ν') ν
      rw [AdditiveATerminalData.boundedMonomial]
      exact T.mul_mem
        (T.mul_mem
          (T.mul_mem (T.pow_mem hchargeT p.1) (houterPowT p.2.1.1))
          (T.pow_mem houterLogT _))
        (T.prod_mem fun g _ => T.pow_mem (hgenT g) _)

end Hilbert16.AdditiveA
