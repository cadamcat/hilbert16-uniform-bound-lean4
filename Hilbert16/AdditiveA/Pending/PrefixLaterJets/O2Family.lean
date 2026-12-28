import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Truncation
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
/-! # The transition after the outer order for an ordinary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The index set of the prefactor terms of a bounded inner clock at charge `n'`. -/
def boundedTermIndex (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    Finset (Σ π : ℤ × ℕ, Fin π.2 → Option (Fin m)) :=
  (X.boundedPrefactors word sign n').sigma fun _ => Finset.univ

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem additiveCharge_snoc_of_lt (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- Restriction of a snoc: the last coordinate of the shift is the shift at index `j`. -/
private theorem snoc_sub_restrictSpacePrefix {j : ℕ} (hj : j + 1 ≤ m) (α : Space j) (c : ℝ)
    (ν : Space m) :
    (Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj ν =
      (Fin.snoc (α - restrictSpacePrefix j (Nat.le_of_succ_le hj) ν)
        (c - ν ⟨j, Nat.lt_of_succ_le hj⟩) : Space (j + 1)) := by
  funext u
  cases u using Fin.lastCases with
  | last => simp [restrictSpacePrefix]
  | cast u' => simp [restrictSpacePrefix]

/-- The bounds of `matchesBoundAux` are monotone in the order index. -/
private theorem matchesBoundAux_le_of_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- On the ordinary branch after `σ(i)`, the prefix value is the bounded formal sum. -/
private theorem additivePrefixValue_of_lt (hmodel : IsAdditiveModel model)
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

/-- The truncation of the child order: after the parent's order is substituted, the child's
parametrized extraction is unchanged. -/
private theorem paramExtract_child_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (vExp : ℕ)
    (j : ℕ) (hj : j ≤ m) (hj1 : j + 1 ≤ m)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (α : Space j) (c : ℝ) (ν : Space m) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
            ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) + 1))
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveBoundedInner hmodel X G word sign n' π vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
            (α - restrictSpacePrefix j hj ν) j + 1))
        (fun _ => 0) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) x := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hγ := snoc_sub_restrictSpacePrefix hj1 α c ν
  have hkey : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (flagFirstIndex
        (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) =
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj ν) (flagFirstIndex
        (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) := by
    rw [hγ, matchesBoundAux_snoc (additiveGeomPresentation hmodel X G) j hj1
      (α - restrictSpacePrefix j hj ν) (c - ν ⟨j, by omega⟩)
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) (by omega)]
  have h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (flagFirstIndex
        (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
        ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (j + 1) + 1 :=
    le_trans (matchesBoundAux_le_of_le (additiveGeomPresentation hmodel X G) hp (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν)
      (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j + 1 by omega))
      (Nat.le_succ _)
  have h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1 ν) (flagFirstIndex
        (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj ν) j + 1 := by
    rw [hkey]
    exact le_trans (matchesBoundAux_le_of_le (additiveGeomPresentation hmodel X G) hp j hj
      (α - restrictSpacePrefix j hj ν)
      (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j by omega))
      (Nat.le_succ _)
  exact paramExtract_additiveBoundedInner_truncation hmodel X G hc word sign n' π vExp (j + 1) hj1
    (by omega) _ _ _ h₁ h₂ (fun _ => 0) x hroom

/-- For an ordinary inner clock after `σ(i)` (and before the last band), at an input whose band-`j` and
band-`(j+1)` evaluation points lie in the wide room, the transition function is the family transition of the
bounded formal prefactor terms of the charge of the label, with the truncation order of the parent at both
bands.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`) with `hterms`, `hlast`. Unfold the parent
`additivePrefixValue … t.band.val _ α` (`PrefixShifts.lean:2705`): ordinary branch (`rw hc`), `¬ j ≤ s`
(`hs`), the bounded formal sum over `π ∈ X.boundedPrefactors`, `δ`; rewrite as the sum over
`boundedTermIndex` (`Finset.sum_sigma`) and reassociate (`mul_assoc`); the kernel is
`additiveBoundedInner … (matchesBoundAux P j _ α' j + 1)` (`PrefixBallDefs.lean:45`, `rfl`). For each child
`snoc α c`: the charge is that of `α` (`additiveCharge`, the node `i < j` is a coordinate of `α`;
`Fin.snoc_castSucc`), `¬ j + 1 ≤ s`; its kernel order is `matchesBoundAux P (j+1) _ γ (j+1) + 1` with
`γ := snoc α c − ν|_{j+1}`; replace it by the parent's order with `paramExtract_additiveBoundedInner_truncation`
(`O2Truncation.lean`, at `j' := j + 1`, `hroom₁`): both orders exceed `matchesBoundAux P (j+1) _ γ (s+1)`, which
equals `matchesBoundAux P j _ α' (s+1)` (`matchesBoundAux_snoc`, `MatchSum.lean`; `γ = snoc α' (c − ν_j)` by
`funext`/`Fin.lastCases`) and is at most `matchesBoundAux P j _ α' j` (`matchesBoundAux_mono`, `s + 1 ≤ j`).
Proof-irrelevant `≤ m` arguments: `rfl`. Source: `06-additive.tex:1385–1434`. -/
theorem additiveTransitionFun_O2_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additiveTransitionFun hmodel X G word t terms x =
      (∑ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additiveBoundedInner hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                  (logChoiceUnitCount e.2)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                    (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                      (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2))
                    t.band.val + 1))
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                  (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2)) x)) -
        ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ boundedTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                  (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveBoundedInner hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2)
                    (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
                      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                        (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2))
                      t.band.val + 1))
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt
                      (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) e.1.1 e.2)) x) := by
  have hi : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val := hs
  have hsj1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    additivePrefixValue_of_lt hmodel X G word t.sign hc t.band.val t.band.isLt.le hsj t.prefixValues x]
  congr 1
  · simp only [boundedTermIndex, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [additivePrefixValue_of_lt hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast) hsj1
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x,
      additiveCharge_snoc_of_lt hmodel G t.prefixValues c hi]
    simp only [boundedTermIndex, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [paramExtract_child_eq hmodel X G hc word t.sign (additiveCharge hmodel G t.prefixValues) π
      (logChoiceUnitCount δ) t.band.val t.band.isLt.le t.band.isLt hsj t.prefixValues c
      (boundedPrefactorShift hmodel X G (additiveCharge hmodel G t.prefixValues) π.1 δ) x hroom₁]
    ring

end Hilbert16.AdditiveA
