import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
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
/-! # The transition before the outer first index for an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Appending a last coordinate does not change the charge when the outer lead node lies below the old length. -/
private lemma o1_additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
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

/-- The ordinary finite-anchor branch of the prefix value, as a bin series of the finite sum over the fringe
prefactor terms with the band-independent kernel. -/
private lemma o1_additivePrefixValue_fringe (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (j : ℕ) (hj : j ≤ m) (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e ∈ fringeTermIndex X word sign n',
          boundedPrefactorOrd hmodel X G n' e.1.2.1 e.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) j (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_boundedFringeKernel hmodel X G word sign n' e.1 (logChoiceUnitCount e.2) p)
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' e.1.2.1 e.2)) x) := by
  subst hn
  simp only [additivePrefixValue, hc, if_pos hjs]
  apply finsum_congr
  intro p
  congr 1
  unfold fringeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
  try dsimp only
  unfold additivePrefix_boundedFringeKernel
  ring

/-- A bin series of a difference: the bin series of a finite combination of bin series. -/
private lemma o1_finsum_binBump_sub (u : ℝ) (s : Finset ℝ) (w : ℝ → ℂ) (A : ℤ → ℂ) (B : ℝ → ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * A p) -
        ∑ c ∈ s, w c * ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * B c p =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * (A p - ∑ c ∈ s, w c * B c p) := by
  have hfin : ∀ f : ℤ → ℂ, (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
    intro f
    have h := finsum_binBump_mul u f
    simpa only [Complex.real_smul] using h
  simp only [hfin]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- For an ordinary inner clock at a band `j` after the outer leading node with `j + 1 ≤ σ(i)` (both bands on the
finite-anchor branch), at an input whose band-`j` and band-`(j+1)` points lie in the wide room, the transition
function is the outer bin series of the family transitions of the fringe prefactor terms of the charge of the label.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); unfold the parent and children
`additivePrefixValue` (`PrefixShifts.lean:2705`) at the ordinary branch (`rw hc`), `j ≤ s` and `j + 1 ≤ s`; the kernel is
`additivePrefix_boundedFringeKernel … p` (`O1Defs.lean`, `rfl`; it does not depend on the band). The bins of parent and
children are the same function of `x` (`outerLeadLog`); expand each `∑ᶠ` as the finite sum over the four bins near
`16 Re outerLeadLog x` (`finsum_binBump_mul`, `PrefixShifts.lean:223`), exchange with the sums over the terms and the
children (`Finset.mul_sum`, `Finset.sum_comm`) and refold. Children have the parent's charge (`additiveCharge`,
`Fin.snoc_castSucc`, as `additiveCharge_snoc_prefix` in `P5Family.lean`); the sums over `π, δ` are the sum over
`fringeTermIndex` (`O1Defs.lean`, `Finset.sum_sigma`); reassociate `flagShiftFrom · ord · paramExtract`
(`mul_left_comm`). Source: `06-additive.tex:1209–1300,1366–1384`. -/
theorem additiveTransitionFun_O1_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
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
        ((((∑ e ∈ fringeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_boundedFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2) p)
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ fringeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_boundedFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2) p)
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2)) x))))) := by
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by omega
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    o1_additivePrefixValue_fringe hmodel X G word t.sign hc t.band.val (le_of_lt t.band.isLt) hjs
      t.prefixValues (additiveCharge hmodel G t.prefixValues) rfl x,
    ← o1_finsum_binBump_sub]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [o1_additivePrefixValue_fringe hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast) hj
    (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (additiveCharge hmodel G t.prefixValues)
    (o1_additiveCharge_snoc hmodel G t.prefixValues c hlead).symm x]

end Hilbert16.AdditiveA
