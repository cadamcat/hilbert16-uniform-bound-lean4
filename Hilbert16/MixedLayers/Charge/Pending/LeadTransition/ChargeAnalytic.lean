import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LowCharges
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
/-! # Analyticity of the finite charge remainder -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The extraction at the root is the value at the actual arguments. -/
theorem chargePart_eq_extract_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    (x : ComplexSpace (n + k)) :
    P.chargePart x = P.extract 0 (Nat.zero_le m) 0 x := by
  classical
  have hmatch : ∀ β, P.Matches 0 (Nat.zero_le m) 0 β ↔ β = 0 := by
    intro β
    constructor
    · intro h
      funext s
      exact h.1 s (by simp [FlagPresentation.Early])
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun l => Fin.elim0 l⟩
  symm
  rw [FlagPresentation.extract, finsum_eq_single _ 0]
  · have hz : P.Matches 0 (Nat.zero_le m) 0 (0 : Fin P.count → ℕ) := (hmatch 0).mpr rfl
    have hempty (l : List (Fin P.count)) : l.flatMap (fun _ => ([] : List (Fin P.count))) = [] := by
      induction l with
      | nil => rfl
      | cons s l ih => simpa only [List.flatMap_cons, List.nil_append] using ih
    have hlist : multiIndexList (0 : Fin P.count → ℕ) = [] := hempty _
    have hderiv (q : ℕ) (hq : q = 0)
        (v : Fin q → (Fin P.count → ℂ) × ComplexSpace n) :
        iteratedFDeriv ℂ q P.value (P.pointAt 0 x) v = P.value (P.pointAt 0 x) := by
      subst q
      simp only [iteratedFDeriv_zero_apply]
    have hcoeff : smallTaylorCoeff P.value (P.pointAt 0 x) (0 : Fin P.count → ℕ) =
        P.value (P.pointAt 0 x) := by
      unfold smallTaylorCoeff
      rw [hderiv _ (congrArg List.length hlist)]
      simp
    rw [if_pos hz]
    simp only [hcoeff, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
      FlagPresentation.chargePart]
  · intro β hβ
    exact if_neg (fun h => hβ ((hmatch β).mp h))

/-- A charge part is holomorphic on its extraction domain at the root. -/
theorem chargePart_analyticOnNhd {E : FlagChartExtension D} (P : FlagPresentation E) :
    AnalyticOnNhd ℂ P.chargePart (P.extractDomain 0) := by
  have heq : P.chargePart = P.extract 0 (Nat.zero_le m) 0 :=
    funext fun x => chargePart_eq_extract_zero P x
  rw [heq]
  exact P.analyticOnNhd_extract 0 (Nat.zero_le m) 0

/-- The continued passage minus its low-charge sum is holomorphic wherever the central function
and all of the finitely many nonnegative low-charge parts are defined. -/
theorem remainder_analyticOnNhd (X : MixedChargeChart G c₀ word A) (N : ℝ)
    (charges : Finset ℝ) (hcharges : ∀ ν, ν ∈ charges ↔ ν ∈ X.chargeSet ∧ 0 ≤ ν ∧ ν < N)
    (U : Set (ComplexSpace (n + k))) (hcentral : U ⊆ mixedCentralDomain X.passage X.data)
    (hdom : ∀ ν (hν : 0 ≤ ν), ν ∈ X.chargeSet → ν < N → U ⊆ (X.pres ν hν).extractDomain 0) :
    AnalyticOnNhd ℂ (fun y => mixedComplexJet X.passage C word (X.data.point y) -
      ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)) U := by
  classical
  have hsum : (fun y => ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)) =
      (fun y => ∑ ν ∈ charges, (if hν : 0 ≤ ν then (X.pres ν hν).chargePart y else 0)) :=
    funext fun y => low_chargeSum_eq_sum X N charges hcharges y
  have hcentralAnalytic := (analyticOnNhd_mixedCentral X.passage X.data word).mono hcentral
  apply hcentralAnalytic.sub
  rw [hsum]
  intro y hy
  apply Finset.analyticAt_fun_sum
  intro ν hνmem
  obtain ⟨hmem, hnn, hlt⟩ := (hcharges ν).mp hνmem
  have hpart := chargePart_analyticOnNhd (X.pres ν hnn) y (hdom ν hnn hmem hlt hy)
  simpa only [dif_pos hnn] using hpart

end Hilbert16.MixedLayers.ChargeLeadTransition
