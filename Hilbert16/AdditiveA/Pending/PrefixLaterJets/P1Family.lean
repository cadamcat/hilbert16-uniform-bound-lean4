import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The transition before the finite-anchor retirement for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bin series with complex coefficients is the finite sum over its bin window. -/
private lemma p1_finsum_binBump_mul (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- A bin series is linear in its summand over a finite family of coefficients. -/
private lemma p1_finsum_binBump_sub (u : ℝ) (s : Finset ℝ) (w : ℝ → ℂ)
    (A : ℤ → ℂ) (B : ℝ → ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * A p) -
        ∑ c ∈ s, w c * ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * B c p =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * (A p - ∑ c ∈ s, w c * B c p) := by
  simp only [p1_finsum_binBump_mul]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_)
  ring

/-- The sums over the large prefactor terms, as a sum over their index set. -/
private lemma p1_sum_largeTermIndex {M : Type*} [AddCommMonoid M]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (f : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → M) :
    ∑ e ∈ largeTermIndex X word sign n', f e =
      ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), f ⟨π, (γ, δ)⟩ := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- The charge of a prefix does not change when a last entry is appended beyond the outer lead node. -/
private lemma p1_additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (h : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  unfold additiveCharge
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt h
  rw [dif_pos h', dif_pos h]
  have hval : (Fin.snoc α c : Space (j + 1)) ⟨(additiveOuterLeadNode hmodel G).val, h'⟩ =
      α ⟨(additiveOuterLeadNode hmodel G).val, h⟩ := by
    show (Fin.snoc α c : Space (j + 1)) (Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, h⟩) =
      α ⟨(additiveOuterLeadNode hmodel G).val, h⟩
    exact Fin.snoc_castSucc (α := fun _ => ℝ) c α _
  rw [hval]

/-- The single-bin branch of a primary prefix value at a band `j ≤ min l r`, as the single bin series of the
sums over the large prefactor terms with the finite-anchor kernels. -/
private lemma p1_additivePrefixValue_primary_single (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α)
    (hjs : j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e ∈ largeTermIndex X word sign n',
          largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_largeFringeKernel hmodel X G word sign n' e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
                (chartClock0Val G) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) x) := by
  subst hn
  simp only [additivePrefixValue, hc, if_pos hjs]
  apply finsum_congr
  intro p
  congr 1
  rw [p1_sum_largeTermIndex]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => ?_
  unfold additivePrefix_largeFringeKernel
  ring

/-- For a primary inner clock at a band `j` after the outer leading node with `j + 1 ≤ min l r` (both bands on the
finite-anchor branch), at an input whose band-`j` and band-`(j+1)` points lie in the wide room, the transition
function is the outer bin series of the family transitions of the large prefactor terms of the charge of the label,
with the inner clock in the parameter slot.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); unfold the parent and children
`additivePrefixValue` (`PrefixShifts.lean:2705`) at the primary branch (`rw hc`), `j ≤ min l r` and `j + 1 ≤ min l r`;
the kernel is `additivePrefix_largeFringeKernel … p` (`P1Defs.lean`, `rfl`; band-independent) with parameter
`chartClock0Val G`. The bins of parent and children are the same function of `x` (`outerLeadLog`); expand each `∑ᶠ`
as the finite sum over the four bins near `16 Re outerLeadLog x` (`finsum_binBump_mul`, `PrefixShifts.lean:223`),
exchange with the sums over the terms and the children (`Finset.mul_sum`, `Finset.sum_comm`) and refold. Children have
the parent's charge (`additiveCharge`, `Fin.snoc_castSucc`, as `additiveCharge_snoc_prefix`, `P5Family.lean`); the sums
over `π, γ, δ` are the sum over `largeTermIndex` (`P5Family.lean`, `Finset.sum_sigma`); reassociate
(`mul_left_comm`). As `additiveTransitionFun_P2_family` (`P2Family.lean`, proved). Source: `06-additive.tex:1209–1300,1366–1384`. -/
theorem additiveTransitionFun_P1_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band.val + 1 ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        (((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
                  (chartClock0Val G) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
                  (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) := by
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hparent : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    le_trans (Nat.le_succ _) hj
  have hpar := p1_additivePrefixValue_primary_single hmodel X G word t.sign r0 hc t.band.val
    (le_of_lt t.band.isLt) t.prefixValues (additiveCharge hmodel G t.prefixValues) rfl hparent x
  have hchild := fun c : ℝ => p1_additivePrefixValue_primary_single hmodel X G word t.sign r0 hc
    (t.band.val + 1) (le_of_lt hlast) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
    (additiveCharge hmodel G t.prefixValues)
    (p1_additiveCharge_snoc hmodel G t.prefixValues c hlead).symm hj x
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x, hpar]
  simp only [hchild]
  exact p1_finsum_binBump_sub _ _ _ _ _

end Hilbert16.AdditiveA
