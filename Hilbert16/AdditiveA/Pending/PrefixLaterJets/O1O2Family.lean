import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Truncation
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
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
/-! # The transition at the outer retirement of an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem o1o2_additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The bounds of `matchesBoundAux` are monotone in the order index. -/
private theorem o1o2_matchesBoundAux_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- The ordinary finite-anchor branch of the prefix value, as a bin series of the finite sum over the fringe
prefactor terms with the band-independent kernel (the case `j ≤ s`). -/
private lemma o1o2_additivePrefixValue_fringe (hmodel : IsAdditiveModel model)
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

/-- The ordinary branch after `σ(i)` (the case `s < j`), as the bounded formal sum. -/
private theorem o1o2_additivePrefixValue_of_lt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (j : ℕ) (hj : j ≤ m)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (α : Space j) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G α), ∑ δ : Fin π.2 → Option (Fin m),
        flagShiftFrom (additiveChartExtension G) j
            (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.1 δ) x *
          boundedPrefactorOrd hmodel X G (additiveCharge hmodel G α) π.1 δ (complexOrdinaryPart x) *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additiveBoundedInner hmodel X G word sign (additiveCharge hmodel G α) π
              (logChoiceUnitCount δ)
              (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G
                  (additiveCharge hmodel G α) π.1 δ)) j + 1))
            (fun _ => 0) j hj
            (α - restrictSpacePrefix j hj
              (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.1 δ)) x := by
  unfold additivePrefixValue
  simp only [hc, if_neg (not_le.mpr hsj)]
  rfl

/-- A bin series of a family shifted by a constant: the constant leaves the bins, since the bins sum to one. -/
private lemma o1o2_finsum_binBump_sub_const (u : ℝ) (A : ℤ → ℂ) (C : ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * A p) - C =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * (A p - C) := by
  have hfin : ∀ f : ℤ → ℂ, (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
    intro f
    have h := finsum_binBump_mul u f
    simpa only [Complex.real_smul] using h
  have hR : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h]
    exact finsum_binBump_eq_one u
  have hC : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
    exact_mod_cast hR
  rw [hfin, hfin]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul _ _ C, hC, one_mul]

/-- For an ordinary inner clock at the band `j = s = σ(i)` (`j + 1 ≤ m`), at points whose band-`(j+1)` point lies in the wide
room: the transition of the prefix values is, in the outer bins, the fringe family at band `j` minus the children's bounded formal
family at band `j + 1`, the latter truncated at a common order `Nc` above the matched bounds at `s + 1`.

Proof sketch: unfold `additivePrefixTransitionFun` (`LastValues.lean:93`). The parent is the ordinary `j ≤ s` branch of
`additivePrefixValue` (`PrefixShifts.lean:190`), rewritten into bins of the fringe family as in `additiveTransitionFun_O1_family`
(`O1Family.lean`: the private `o1_additivePrefixValue_fringe`, `Finset.sum_sigma` over `fringeTermIndex`). The children are the
`s < j + 1` branch at `j + 1` with the charge of the parent (as in `additivePrefixTransitionFun_O2_family`, `O2Last.lean`), kernel
`additiveBoundedInner … B'` with `B' = matchesBoundAux … (j + 1) … (j + 1) + 1`, replaced by `Nc` with
`paramExtract_additiveBoundedInner_truncation` (`O2Truncation.lean`; `hroom₁`; `B' ≥` the bound at `s + 1` by `matchesBoundAux_mono`,
`Nc` by `hNch`). Insert the bins into the children: `Σᶠ p, ψ_p = 1` (`finsum_binBump_eq_one`, `finsum_binBump_mul`) and `mul_sub`.
Source: `06-additive.tex:1385–1400`. -/
theorem additivePrefixTransitionFun_O1O2_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hlast : t.band.val + 1 ≤ m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (Nc : ℕ)
    (hNch : ∀ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) hlast
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) hlast (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nc)
    (x : ComplexSpace (n + k))
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additivePrefixTransitionFun hmodel X G word t hlast terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ((∑ e ∈ fringeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_boundedFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 (logChoiceUnitCount e.2) p)
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.2.1 e.2)) x)) -
          ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
            ∑ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
              boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2 (complexOrdinaryPart x) *
                (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) x *
                  paramExtract (additiveGeomPresentation hmodel X G)
                    (additiveBoundedInner hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 (logChoiceUnitCount e.2) Nc)
                    (fun _ => 0) (t.band.val + 1) hlast
                    ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                      restrictSpacePrefix (t.band.val + 1) hlast (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2)) x)) := by
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := hj.le
  have hsj1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hchild : ∀ c ∈ terms, additivePrefixValue hmodel X G word t.sign (t.band.val + 1) hlast
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
        boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
              (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveBoundedInner hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                (logChoiceUnitCount e.2) Nc)
              (fun _ => 0) (t.band.val + 1) hlast
              ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                restrictSpacePrefix (t.band.val + 1) hlast
                  (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2)) x) := by
    intro c hcm
    rw [o1o2_additivePrefixValue_of_lt hmodel X G word t.sign hc (t.band.val + 1) hlast hsj1
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x,
      o1o2_additiveCharge_snoc hmodel G t.prefixValues c hlead]
    simp only [boundedTermIndex, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun δ _ => ?_
    have h₁ := hNch ⟨π, δ⟩ (Finset.mem_sigma.mpr ⟨hπ, Finset.mem_univ δ⟩) c hcm
    have h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) hlast
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) - restrictSpacePrefix (t.band.val + 1) hlast
          (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) π.1 δ))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
        matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) hlast
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) - restrictSpacePrefix (t.band.val + 1) hlast
            (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) π.1 δ))
          (t.band.val + 1) + 1 :=
      le_trans (o1o2_matchesBoundAux_le (additiveGeomPresentation hmodel X G) hp (t.band.val + 1) hlast
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) - restrictSpacePrefix (t.band.val + 1) hlast
          (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) π.1 δ))
        (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ t.band.val + 1 by omega))
        (Nat.le_succ _)
    rw [paramExtract_additiveBoundedInner_truncation hmodel X G hc word t.sign
      (additiveCharge hmodel G t.prefixValues) π (logChoiceUnitCount δ) (t.band.val + 1) hlast hsj1
      ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) - restrictSpacePrefix (t.band.val + 1) hlast
        (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) π.1 δ))
      Nc _ h₁ h₂ (fun _ => 0) x hroom₁]
    ring
  have hsum : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) hlast
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        ∑ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additiveBoundedInner hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                  (logChoiceUnitCount e.2) Nc)
                (fun _ => 0) (t.band.val + 1) hlast
                ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                  restrictSpacePrefix (t.band.val + 1) hlast
                    (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2)) x) :=
    Finset.sum_congr rfl fun c hc => by rw [hchild c hc]
  unfold additivePrefixTransitionFun
  rw [o1o2_additivePrefixValue_fringe hmodel X G word t.sign hc t.band.val (le_of_lt t.band.isLt) hjs
    t.prefixValues (additiveCharge hmodel G t.prefixValues) rfl x, hsum]
  exact o1o2_finsum_binBump_sub_const _ _ _

end Hilbert16.AdditiveA
