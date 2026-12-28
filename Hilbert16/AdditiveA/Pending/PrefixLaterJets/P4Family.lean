import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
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
/-! # The transition before the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Matching bounds are monotone in the order index. -/
private theorem matchesBoundAux_le_of_le' {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hp : 0 < P.count) {u v : ℕ} (huv : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v := by
  induction huv with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (matchesBoundAux_mono P j hj α hp _)

/-- On the branch where the primary inner first index lies at or after the band `j`, the value of the
prefix function is the bin series in the inner leading logarithm of the large prefactor terms, with
the inner-binned formal kernels truncated at the order `matchesBoundAux … j + 1`. -/
private theorem additivePrefixValue_primary_apply (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m)
    (hA : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (hB : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (hC : ¬ j ≤ (primaryLead (G.primary r0)).val)
    (hD : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (α : Space j) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
                (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1) p')
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [if_neg hA, if_neg hB, if_neg hC, if_pos hD]
  rfl

/-- A finite sum of binned terms: the infinite sum over the bins is a sum over the four bins near
`u`. -/
private theorem finsum_binBump_mul_complex (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- Rearranging a difference of two bin sums, termwise. -/
private theorem finite_bin_identity {I : Finset ℤ} {T : Finset ℝ} (b : ℤ → ℂ) (e : ℝ → ℂ)
    (P S : ℤ → ℂ) (C Q : ℤ → ℝ → ℂ) (hP : ∀ p, P p = S p) (hC : ∀ c p, C p c = Q p c) :
    (∑ p ∈ I, b p * P p) - ∑ c ∈ T, e c * ∑ p ∈ I, b p * C p c =
      ∑ p ∈ I, b p * (S p - ∑ c ∈ T, e c * Q p c) := by
  simp only [hP, hC, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => by ring

/-- Extending a label beyond the outer leading coordinate does not change its charge. -/
private theorem additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  unfold additiveCharge
  rw [dif_pos (by omega), dif_pos hi]
  have h : (⟨(additiveOuterLeadNode hmodel G).val, by omega⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  rw [h, Fin.snoc_castSucc]

/-- The truncation of the outer order of the inner-binned kernel at a child band is the parent's order. -/
private theorem child_kernel_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r0 : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (hj1 : j + 1 ≤ m)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (α : Space j) (ν : Space m) (c : ℝ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
            ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) + 1) p)
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
            (α - restrictSpacePrefix j hj ν) j + 1) p)
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hγ : (Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν =
      (Fin.snoc (α - restrictSpacePrefix j hj ν) (c - ν ⟨j, by omega⟩) : Space (j + 1)) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [restrictSpacePrefix]
    · simp [restrictSpacePrefix, Fin.snoc_castSucc]
  refine paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word sign n' π r0
    uExp vExp p (j + 1) hj1 (by omega) _ _ _ ?_ ?_ (fun _ => 0) x hroom
  · exact le_trans (matchesBoundAux_le_of_le' _ (j + 1) hj1 _ hp (by omega)) (Nat.le_succ _)
  · rw [hγ, matchesBoundAux_snoc _ j hj1 _ _ _ (by omega)]
    exact le_trans (matchesBoundAux_le_of_le' _ j hj _ hp (by omega)) (Nat.le_succ _)

/-- For a primary inner clock after `σ(i)` and `l`, at a band `j` with `j + 1 ≤ σ(l)`, at an input of the ordinary
ball whose band-`j` and band-`(j+1)` points lie in the wide room, the transition function is the inner bin series of
the family transitions of the large prefactor terms of the charge of the label, with the inner-binned formal kernels
truncated in the outer order at the parent's order at both bands.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); unfold the parent and children
`additivePrefixValue` (`PrefixShifts.lean:2705`) at the `j ≤ sl` branch of the primary case (`rw hc`; `¬ j ≤ min l r` as
`l < j`, `¬ (l < j ∧ j ≤ s)` as `s < j`, `¬ j ≤ l`, `j ≤ sl`; the same at `j + 1`, using `j + 1 ≤ sl`); the kernel is
`additivePrefix_innerFormalKernel … p'` (`Pending/PrefixWeightedScale.lean:1200`, `rfl`). The bins of parent and
children are the same function of `x` (`innerLeadLog G r0 x`); expand each `∑ᶠ` as the finite sum over the four bins
near `16 Re innerLeadLog x` (`finsum_binBump_mul`, `PrefixShifts.lean:223`), exchange with the sums over the terms and the
children (`Finset.mul_sum`, `Finset.sum_comm`) and refold (`finsum_binBump_mul` backwards). Children have the parent's
charge (`additiveCharge`, `Fin.snoc_castSucc`); replace the child outer order by the parent's
(`paramExtract_additivePrefix_innerFormalKernel_truncation`, `P4Truncation.lean`; `matchesBoundAux_snoc`,
`matchesBoundAux_mono`, `s + 1 ≤ j`); the sums over `π, γ, δ` are the sum over `largeTermIndex` (`P5Family.lean`,
`Finset.sum_sigma`). Source: `06-additive.tex:1400–1434`. -/
theorem additiveTransitionFun_P4_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hsl : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) p)
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1) p)
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hlj : (primaryLead (G.primary r0)).val < t.band.val := hl
  have hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val := hs
  have hA0 : ¬ t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    intro h
    have := le_trans h (min_le_left _ _)
    omega
  have hB0 : ¬ ((primaryLead (G.primary r0)).val < t.band.val ∧
      t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by
    intro h
    have := h.2
    omega
  have hC0 : ¬ t.band.val ≤ (primaryLead (G.primary r0)).val := by omega
  have hD0 : t.band.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by omega
  have hA1 : ¬ t.band.val + 1 ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    intro h
    have := le_trans h (min_le_left _ _)
    omega
  have hB1 : ¬ ((primaryLead (G.primary r0)).val < t.band.val + 1 ∧
      t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by
    intro h
    have := h.2
    omega
  have hC1 : ¬ t.band.val + 1 ≤ (primaryLead (G.primary r0)).val := by omega
  have hD1 : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := hsl
  have hcharge : ∀ c : ℝ, additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) =
      additiveCharge hmodel G t.prefixValues := fun c =>
    additiveCharge_snoc hmodel G t.prefixValues c (by omega)
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    additivePrefixValue_primary_apply hmodel X G word t.sign hc t.band.val (le_of_lt t.band.isLt)
      hA0 hB0 hC0 hD0 t.prefixValues x]
  simp only [additivePrefixValue_primary_apply hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast)
    hA1 hB1 hC1 hD1, hcharge]
  simp only [finsum_binBump_mul_complex]
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine finite_bin_identity _ _ _ _ _ _ ?_ ?_
  · intro p
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    ring
  · intro c p
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [child_kernel_truncation hmodel X G word t.sign _ _ r0 _ _ _ t.band.val (le_of_lt t.band.isLt)
      (le_of_lt hlast) hsj _ _ _ x hroom₁]
    ring

end Hilbert16.AdditiveA
