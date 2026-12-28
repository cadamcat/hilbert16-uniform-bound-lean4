import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedSourcePullback
/-! # Original source identities and factors of the displayed pullback

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Use exactly Classical.choose origin and its full choose_spec. Transport its
member, sign and band equalities in retainedSourcePullbackAtIndex. All metadata
then reduces to the literal original term or output term. The original exact
precision gives the theta bound by multiplication with a nonnegative precision;
theta ≤ 1 pays copied costLower. The merged-threshold guard gives value equality
and the same original activity certificate. No new index is selected. -/
open Classical in
private lemma retainedSourcePullbackAtIndex_fields {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {E' : PacketEvaluation Q ((A.test i).weaken hRW)}
    (out : PacketSource E' sign j HO) (s : PacketSourceIndex B)
    (hmember : s.member = i) (hsign : s.sign = sign) (hband : s.band = j)
    (hcost : out.cost = s.term.cost)
    (hactive : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      HO.Ready (A.test i).path z.re → out.value z ≠ 0 → z ∈ s.active) :
    let pulled := retainedSourcePullbackAtIndex hRW hback A E B i sign j out s hmember hsign hband hcost hactive
    HEq pulled.mechanism s.term.mechanism ∧
    pulled.cost = s.term.cost ∧
    pulled.costLower = s.term.costLower ∧
    pulled.precision = out.precision ∧
    (∀ z ∈ ((A.test i).geometry.room sign j).domain,
      (⟨B.threshold.comparisons ++ HO.comparisons⟩ : RateThreshold m).Ready
        (A.test i).path z.re → pulled.value z = out.value z) ∧
    (∀ z ∈ ((A.test i).geometry.room sign j).domain,
      (⟨B.threshold.comparisons ++ HO.comparisons⟩ : RateThreshold m).Ready
        (A.test i).path z.re → pulled.value z ≠ 0 → z ∈ s.active) := by
  cases hmember
  cases hsign
  cases hband
  refine ⟨HEq.rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hr
    have hO : HO.Ready (A.test s.member).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hcond : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain ∧
        HO.Ready (A.test s.member).path z.re := ⟨hz, hO⟩
    exact if_pos hcond
  · intro z hz hr hv
    have hO : HO.Ready (A.test s.member).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hcond : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain ∧
        HO.Ready (A.test s.member).path z.re := ⟨hz, hO⟩
    change (if z ∈ ((A.test s.member).geometry.room s.sign s.band).domain ∧
        HO.Ready (A.test s.member).path z.re then out.value z else 0) ≠ 0 at hv
    rw [if_pos hcond] at hv
    exact hactive z hz hO hv

/-- The pulled-back source retains the very original index selected from its
full displayed origin certificate, with both separate relative factors. -/
theorem displayedSourcePullbackOfOrigin_source_factors {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {lambda : ℝ}
    {E' : PacketEvaluation Q ((A.test i).weaken hRW)} (out : PacketSource E' sign j HO)
    (origin : DisplayedSourceOrigin B i sign j HO lambda out)
    (theta : ℝ) (htheta : theta ≤ 1) (hthetaLambda : theta ≤ lambda) :
    let pulled := displayedSourcePullbackOfOrigin hRW hback A E B i sign j out origin
    ∃ s : PacketSourceIndex B,
      s = Classical.choose origin ∧ s.member = i ∧ s.sign = sign ∧ s.band = j ∧
      HEq pulled.mechanism s.term.mechanism ∧ pulled.cost = s.term.cost ∧
      pulled.costLower = s.term.costLower ∧ pulled.precision = lambda * s.term.precision ∧
      theta * s.term.precision ≤ pulled.precision ∧
      theta * s.term.costLower ≤ pulled.costLower ∧
      (∀ z ∈ ((A.test i).geometry.room sign j).domain,
        (⟨B.threshold.comparisons ++ HO.comparisons⟩ : RateThreshold m).Ready
          (A.test i).path z.re → pulled.value z = out.value z) ∧
      (∀ z ∈ ((A.test i).geometry.room sign j).domain,
        (⟨B.threshold.comparisons ++ HO.comparisons⟩ : RateThreshold m).Ready
          (A.test i).path z.re → pulled.value z ≠ 0 → z ∈ s.active) := by
  intro pulled
  let s := Classical.choose origin
  have hspec := Classical.choose_spec origin
  have hmember := hspec.1
  have hsign := hspec.2.1
  have hband := hspec.2.2.1
  have hcost := hspec.2.2.2.2.1
  have hprec := hspec.2.2.2.2.2.1
  have hcostLower := hspec.2.2.2.2.2.2.1
  have hactive := hspec.2.2.2.2.2.2.2
  have hfields := retainedSourcePullbackAtIndex_fields hRW hback A E B i sign j out s
    hmember hsign hband hcost hactive
  have hprec_eq : pulled.precision = lambda * s.term.precision :=
    hfields.2.2.2.1.trans hprec
  have htheta_prec : theta * s.term.precision ≤ pulled.precision := by
    rw [hprec_eq]
    exact mul_le_mul_of_nonneg_right hthetaLambda (le_of_lt s.term.precision_positive)
  have hcostLower_eq : pulled.costLower = s.term.costLower := hfields.2.2.1
  have htheta_costLower : theta * s.term.costLower ≤ pulled.costLower := by
    rw [hcostLower_eq]
    have h1 : theta * s.term.costLower ≤ 1 * s.term.costLower :=
      mul_le_mul_of_nonneg_right htheta (le_of_lt s.term.costLower_positive)
    rwa [one_mul] at h1
  exact ⟨s, rfl, hmember, hsign, hband, hfields.1, hfields.2.1, hcostLower_eq,
    hprec_eq, htheta_prec, htheta_costLower, hfields.2.2.2.2.1, hfields.2.2.2.2.2⟩

end Hilbert16.IndependentDerivatives
