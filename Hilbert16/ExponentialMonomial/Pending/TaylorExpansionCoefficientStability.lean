import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoefficientBelowProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreFactorProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorExpansionRaisedCutoff
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveExpansionCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem positiveExpansion_lowerBound_local
    (F : FlagSignature m k) (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.LowerBound 0 (BandExpansion.positiveExpansion F K M τ) := by
  unfold BandExpansion.positiveExpansion
  have hrates : TaylorSeries.LowerBound 0
      (TaylorSeries.expTrunc M
        ((List.finRange m).flatMap fun l =>
          if d < l.val then
            TaylorSeries.smul (-(τ.rate l : ℂ)) (BandExpansion.rateDifference F K M l)
          else [])) := by
    apply TaylorSeries.lowerBound_expTrunc
    apply TaylorSeries.lowerBound_flatMap
    intro l hl
    split_ifs with h
    · exact TaylorSeries.lowerBound_smul _ (BandExpansion.rateDifference_lowerBound F K M l)
    · exact TaylorSeries.lowerBound_nil 0
  simpa using TaylorSeries.lowerBound_mulTrunc
    (BandExpansion.backgrounds_lowerBound K M τ (List.finRange m)) hrates

/- Source: 04-calculus.tex:245–277,292–303,315–346.
Raise each positive cutoff to its own Ti=Mi+coreKidShift via the raised
coefficient bridge. Put N=min(M1,M2)-e and L=sum of the GLOBAL atlas lower
bounds. Factor products agree below N. The positive parts agree below
min(T1,T2)>=N-L; use positiveExpansion stability and their lower bound0.
CoefficientsEqBelow.mul combines these below N with the factor lower bound L;
the common degree-zero base term preserves it. Evaluate at c-e<N and undo
both raised bridges. Cutoffs, finite minima and list orders may all differ.
-/
/-- expandTerm coefficients stable.
Source: 04-calculus.tex:245–277,292–303,315–346. -/
theorem BandExpansion.expandTerm_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (τ : TaylorTerm m d) (M1 M2 c : ℝ) (hc1 : c < M1) (hc2 : c < M2)
    (v : TermValuation m (d + 1)) :
    TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F
          (coreChildren C sign d hd (M1 + coreKidShift C sign d hd τ)) hd M1 τ) =
      TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F
          (coreChildren C sign d hd (M2 + coreKidShift C sign d hd τ)) hd M2 τ) := by
  let s := coreKidShift C sign d hd τ
  let T1 := M1 + s
  let T2 := M2 + s
  let e := τ.rate ⟨d, hd⟩
  let N := min M1 M2 - e
  let L := (τ.factors.map fun f => atlasChildLower C sign d hd f.1 f.2).sum
  let S1 := BandExpansion.factorProduct (coreChildren C sign d hd T1) τ
  let S2 := BandExpansion.factorProduct (coreChildren C sign d hd T2) τ
  let P1 := BandExpansion.positiveExpansion F (coreChildren C sign d hd T1) T1 τ
  let P2 := BandExpansion.positiveExpansion F (coreChildren C sign d hd T2) T2 τ
  let B : TaylorSeries m (d + 1) := [(0, BandExpansion.baseTerm τ)]

  have hbudget1 : min M1 M2 + s ≤ T1 := by
    dsimp [T1]
    exact add_le_add (min_le_left M1 M2) le_rfl
  have hbudget2 : min M1 M2 + s ≤ T2 := by
    dsimp [T2]
    exact add_le_add (min_le_right M1 M2) le_rfl

  have hNlower : N - L ≤ min M1 M2 + s := by
    dsimp [N, L, s, e, coreKidShift, termLower]
    have hmin := min_le_right (0 : ℝ)
      ((τ.factors.map fun f => atlasChildLower C sign d hd f.1 f.2).sum +
        τ.rate ⟨d, hd⟩)
    linarith
  have hcut1 : N - L ≤ T1 := by
    dsimp [T1]
    exact hNlower.trans (add_le_add (min_le_left M1 M2) le_rfl)
  have hcut2 : N - L ≤ T2 := by
    dsimp [T2]
    exact hNlower.trans (add_le_add (min_le_right M1 M2) le_rfl)
  have hcut : N - L ≤ min T1 T2 := le_min hcut1 hcut2

  have hfac : TaylorSeries.CoefficientsEqBelow v N S1 S2 := by
    exact BandExpansion.factorProduct_coefficients_stable C sign hd τ (min M1 M2) T1 T2
      (by simpa [T1, s] using hbudget1) (by simpa [T2, s] using hbudget2) v

  have hL1 : TaylorSeries.LowerBound L S1 := by
    simpa [L, S1, BandExpansion.factorProduct] using
      (BandExpansion.factors_lowerBound (coreChildren C sign d hd T1)
        (fun l α => atlasChildLower C sign d hd l α)
        (fun l α => coreChildren_bound C sign d hd T1 l α) τ.factors)
  have hL2 : TaylorSeries.LowerBound L S2 := by
    simpa [L, S2, BandExpansion.factorProduct] using
      (BandExpansion.factors_lowerBound (coreChildren C sign d hd T2)
        (fun l α => atlasChildLower C sign d hd l α)
        (fun l α => coreChildren_bound C sign d hd T2 l α) τ.factors)

  have hP1 : TaylorSeries.LowerBound 0 P1 := by
    exact positiveExpansion_lowerBound_local F (coreChildren C sign d hd T1) T1 τ
  have hP2 : TaylorSeries.LowerBound 0 P2 := by
    exact positiveExpansion_lowerBound_local F (coreChildren C sign d hd T2) T2 τ
  have hpos : TaylorSeries.CoefficientsEqBelow v (min T1 T2) P1 P2 := by
    exact BandExpansion.positiveExpansion_coefficients_stable C sign hd T1 T2 T1 T2
      le_rfl le_rfl τ v
  have hposN : TaylorSeries.CoefficientsEqBelow v (N - L) P1 P2 := by
    intro x hx
    exact hpos x (lt_of_lt_of_le hx hcut)

  have hfacN0 : TaylorSeries.CoefficientsEqBelow v (N - 0) S1 S2 := by
    simpa using hfac
  have hinner : TaylorSeries.CoefficientsEqBelow v N
      (TaylorSeries.mul S1 P1) (TaylorSeries.mul S2 P2) := by
    exact TaylorSeries.CoefficientsEqBelow.mul v N L 0 S1 S2 P1 P2
      hL1 hL2 hP1 hP2 hfacN0 hposN

  have hbaseLower : TaylorSeries.LowerBound 0 B := by
    intro p hp
    simp only [B, List.mem_singleton] at hp
    subst p
    exact le_rfl
  have hinnerLower1 : TaylorSeries.LowerBound L (TaylorSeries.mul S1 P1) := by
    simpa using TaylorSeries.lowerBound_mul hL1 hP1
  have hinnerLower2 : TaylorSeries.LowerBound L (TaylorSeries.mul S2 P2) := by
    simpa using TaylorSeries.lowerBound_mul hL2 hP2
  have hbaseEq : TaylorSeries.CoefficientsEqBelow v (N - L) B B := by
    intro x hx
    rfl
  have hinnerN0 : TaylorSeries.CoefficientsEqBelow v (N - 0)
      (TaylorSeries.mul S1 P1) (TaylorSeries.mul S2 P2) := by
    simpa using hinner
  have hproduct : TaylorSeries.CoefficientsEqBelow v N
      (TaylorSeries.mul B (TaylorSeries.mul S1 P1))
      (TaylorSeries.mul B (TaylorSeries.mul S2 P2)) := by
    exact TaylorSeries.CoefficientsEqBelow.mul v N 0 L B B
      (TaylorSeries.mul S1 P1) (TaylorSeries.mul S2 P2)
      hbaseLower hbaseLower hinnerLower1 hinnerLower2 hbaseEq hinnerN0

  have hraise1 := BandExpansion.expandTerm_coefficient_eq_raised C sign hd τ M1 T1 c
    (by dsimp [T1, s]; rfl) hc1 v
  have hraise2 := BandExpansion.expandTerm_coefficient_eq_raised C sign hd τ M2 T2 c
    (by dsimp [T2, s]; rfl) hc2 v
  have hce : c - e < N := by
    dsimp [N, e]
    exact sub_lt_sub_right (lt_min hc1 hc2) _
  calc
    TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F (coreChildren C sign d hd T1) hd M1 τ) =
      TaylorSeries.coefficientValue v (c - e)
        (TaylorSeries.mul B (TaylorSeries.mul S1 P1)) := hraise1
    _ = TaylorSeries.coefficientValue v (c - e)
        (TaylorSeries.mul B (TaylorSeries.mul S2 P2)) := hproduct (c - e) hce
    _ = TaylorSeries.coefficientValue v c
        (BandExpansion.expandTerm F (coreChildren C sign d hd T2) hd M2 τ) := hraise2.symm

end Hilbert16.ExponentialMonomial
