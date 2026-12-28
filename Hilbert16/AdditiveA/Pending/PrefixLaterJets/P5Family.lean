import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Truncation
import Hilbert16.AdditiveA.PrefixBallDefs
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
/-! # The transition after both first indices for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The index set of the large prefactor terms at charge `n'`. -/
def largeTermIndex (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    Finset (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) :=
  (X.prefactors word sign n').sigma fun _ => Finset.univ

/-- The bounds of the matched multi-indices are monotone in the order index. -/
private theorem matchesBoundAux_le_of_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- Appending a coordinate to a label leaves the matching bounds up to the old length unchanged.

Proof sketch: induction on the order index, using the definition of `matchesBoundAux` at the
successor; the appended label has the same coordinates below the old length, and the exponents
do not change. -/
private theorem matchesBoundAux_snoc_prefix {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j + 1 ≤ m) (α : Space j) (a : ℝ) (u : ℕ) (hu : u ≤ j) :
    matchesBoundAux P (j + 1) hj (Fin.snoc α a : Space (j + 1)) u =
      matchesBoundAux P j (Nat.le_of_succ_le hj) α u := by
  induction u with
  | zero => simp [matchesBoundAux]
  | succ u ih =>
    have hu' : u < j := by omega
    have hlt : u < j + 1 := by omega
    have hcoord : (Fin.snoc α a : Space (j + 1)) ⟨u, hlt⟩ = α ⟨u, hu'⟩ := by
      simp [Fin.snoc, hu']
    simp only [matchesBoundAux, dif_pos hlt, dif_pos hu', ih (by omega), hcoord]

/-- Subtracting a restricted shift from an appended label appends the last coordinate of the shift. -/
private theorem snoc_sub_restrict_prefix {j : ℕ} (hj1 : j + 1 ≤ m) (α : Space j) (c : ℝ)
    (ν : Space m) :
    (Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν =
      Fin.snoc (α - restrictSpacePrefix j (Nat.le_of_succ_le hj1) ν)
        (c - ν ⟨j, Nat.lt_of_succ_le hj1⟩) := by
  funext u
  induction u using Fin.lastCases with
  | last => simp [restrictSpacePrefix]
  | cast i => simp [restrictSpacePrefix]

/-- Appending a coordinate does not change the ordinary charge when the outer lead lies below the
old length. -/
private theorem additiveCharge_snoc_prefix (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hv : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  unfold additiveCharge
  rw [dif_pos (show (additiveOuterLeadNode hmodel G).val < j + 1 by omega), dif_pos hv]
  congr 1
  simp [Fin.snoc, hv]

/-- The last branch of the prefix value of a primary inner clock, as a finite sum over the
prefactor terms. -/
private theorem additivePrefixValue_primaryLast_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hslj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j) :
    additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  have h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => (not_le.mpr hlj) (h.trans (min_le_left _ _))
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => (not_le.mpr hsj) h.2
  have h3 : ¬ j ≤ (primaryLead (G.primary r0)).val := not_le.mpr hlj
  have h4 : ¬ j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    not_le.mpr hslj
  unfold additivePrefixValue
  dsimp only
  rw [hc]
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rfl

/-- The child truncation: at band `j + 1` the order `matchesBoundAux … (j + 1) + 1` of the child
prefix value and the order `matchesBoundAux … j (j + 1)` of the parent give the same extraction.

Proof sketch: `paramExtract_additiveFormalInner_truncation` at band `j + 1`; the restricted label
is the appended label `snoc (α - restrict ν) (c - ν_j)` (`snoc_sub_restrict_prefix`), so the bound at
the first indices equals the parent's (`matchesBoundAux_snoc_prefix`), and the parent's bound is
monotone (`matchesBoundAux_le_of_le`). -/
private theorem paramExtract_child_trunc (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (j : ℕ) (hj : j ≤ m) (hj1 : j + 1 ≤ m)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j)
    (α : Space j) (c : ℝ) (ν : Space m) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
            ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) + 1))
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
            (α - restrictSpacePrefix j hj ν) j + 1))
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x := by
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hmono1 := fun {u v : ℕ} (h : u ≤ v) =>
    matchesBoundAux_le_of_le (additiveGeomPresentation hmodel X G) hpos (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) h
  have hmono0 := fun {u v : ℕ} (h : u ≤ v) =>
    matchesBoundAux_le_of_le (additiveGeomPresentation hmodel X G) hpos j hj
      (α - restrictSpacePrefix j hj ν) h
  have hkey : ∀ u, u ≤ j →
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
          ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) u =
        matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
          (α - restrictSpacePrefix j hj ν) u := by
    intro u hu
    rw [snoc_sub_restrict_prefix hj1 α c ν]
    exact matchesBoundAux_snoc_prefix _ j hj1 _ _ u hu
  have hA : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν)
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) :=
    hmono1 (by omega)
  have hB : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν)
      (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) :=
    hmono1 (by omega)
  have hC0 : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν)
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν) j :=
    hmono0 (by omega)
  have hD0 : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν)
      (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν) j :=
    hmono0 (by omega)
  have hC : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν)
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν) j + 1 :=
    ((hkey _ (by omega)).le.trans hC0).trans (Nat.le_succ _)
  have hD : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν)
      (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj ν) j + 1 :=
    ((hkey _ (by omega)).le.trans hD0).trans (Nat.le_succ _)
  refine paramExtract_additiveFormalInner_truncation hmodel X G hc word sign n' π uExp vExp
    (j + 1) hj1 (Nat.lt_succ_of_lt hs) (Nat.lt_succ_of_lt hsl) _ _ _ ?_ ?_ (fun _ => 0) x hroom
  · exact ⟨le_trans hA (Nat.le_succ _), le_trans hB (Nat.le_succ _)⟩
  · exact ⟨hC, hD⟩

/-- For a primary inner clock after `σ(i)`, `σ(l)` and `l` (and before the last band), at an input of the
ordinary ball whose band-`j` and band-`(j+1)` points lie in the wide room, the transition function is the
family transition of the large prefactor terms of the charge of the label with the double formal kernels,
truncated at the parent's order at both bands.

Proof sketch: as `additiveTransitionFun_O2_family` (`O2Family.lean`, the bounded case): `additiveTransitionFun_later_eq`
(`LaterValues.lean`); unfold the parent and the children `additivePrefixValue` (`PrefixShifts.lean:2705`) at the
last branch of the primary case (`rw hc`; `¬ j ≤ min l r` as `l < j`, `¬ (l < j ∧ j ≤ s)`, `¬ j ≤ l`, `¬ j ≤ sl`, and
the same at `j + 1`); the kernel is `additiveFormalInner` (`PrefixBallDefs.lean:76`, `rfl`); the sums over `π, γ, δ`
are the sum over `largeTermIndex` (`Finset.sum_sigma`, `Fintype.sum_prod_type`); reassociate
(`mul_assoc`, `mul_comm`). Children have the charge of the parent (`additiveCharge`, `Fin.snoc_castSucc`); replace the
child truncation by the parent's by `paramExtract_additiveFormalInner_truncation` (`P5Truncation.lean`, at `j + 1`)
with `matchesBoundAux_snoc` (`MatchSum.lean`) and `matchesBoundAux_mono` (both `s + 1, σ(l) + 1 ≤ j`).
Source: `06-additive.tex:1400–1434`. -/
theorem additiveTransitionFun_P5_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val)
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additiveTransitionFun hmodel X G word t terms x =
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                    (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                    t.band.val + 1))
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
                      t.band.val + 1))
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
  have hm0 : t.band.val ≤ m := t.band.isLt.le
  have hm1 : t.band.val + 1 ≤ m := Nat.le_of_lt hlast
  have hv : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hlt : (primaryLead (G.primary r0)).val < t.band.val + 1 := by omega
  have hs1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 :=
    Nat.lt_succ_of_lt hs
  have hsl1 : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val + 1 :=
    Nat.lt_succ_of_lt hsl
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    congrFun (additivePrefixValue_primaryLast_eq hmodel X G hc word t.sign t.band.val hm0
      t.prefixValues hl hs hsl) x]
  congr 1
  · unfold largeTermIndex
    rw [Finset.sum_sigma]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun δ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [congrFun (additivePrefixValue_primaryLast_eq hmodel X G hc word t.sign (t.band.val + 1) hm1
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) hlt hs1 hsl1) x,
      additiveCharge_snoc_prefix hmodel G t.prefixValues c hv]
    congr 1
    unfold largeTermIndex
    rw [Finset.sum_sigma]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun δ _ => ?_
    rw [paramExtract_child_trunc hmodel X G hc word t.sign (additiveCharge hmodel G t.prefixValues)
      π (logChoiceUnitCount γ) (logChoiceUnitCount δ) t.band.val hm0 hm1 hs hsl t.prefixValues c _ x
      hroom₁]
    ring

end Hilbert16.AdditiveA
