import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerEvaluation
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerValueAnalytic
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The terminal coefficients of the extracted layer array
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Only finitely many multi-indices match a prefix, so their coordinate in one small argument is
bounded. -/
private theorem lfa_matches_bound {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (ν : Space m) (i : Fin P.count) :
    ∃ N : ℕ, ∀ β : Fin P.count → ℕ, P.Matches m le_rfl ν β → β i ≤ N := by
  obtain ⟨N, hN⟩ := ((P.matches_finite m le_rfl ν).image fun β => β i).bddAbove
  exact ⟨N, fun β hβ => hN (Set.mem_image_of_mem _ hβ)⟩

/-- The charge filter: a formal term whose charge differs from the floor charge of the exponent has
zero coefficient at that exponent. Source: `07-regular.tex:433–503`. -/
private theorem lfa_term_zero_of_charge (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (p q r : ℕ)
    (hne : p + q ≠ layerCharge A ν) :
    (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff (exponentOfCoordinates m ν) = 0 := by
  have hA : layerLeadCoeff A ≠ 0 := (layerLeadCoeff_pos A).ne'
  apply (layer_flagEvaluation X C word A).2.2.2.2 p q r ν
  intro h
  apply hne
  unfold layerCharge
  rw [dif_pos (layerLeadNode A).isLt]
  have hx : ν ⟨(layerLeadNode A).val, (layerLeadNode A).isLt⟩ / layerLeadCoeff A = (p + q : ℕ) := by
    rw [show ν ⟨(layerLeadNode A).val, (layerLeadNode A).isLt⟩ = ν (layerLeadNode A) from rfl, h]
    push_cast
    field_simp
  rw [hx, Nat.floor_natCast]

open Classical in
/-- Band-`m` extraction when every small argument is early: the matching sum of Taylor coefficients
of the presentation value at the ordinary point, times the ordinary factors. -/
private theorem lfa_extract_top {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (hE : ∀ t, P.Early m t) (ν : Space m) (w : ComplexSpace n) :
    P.extract m le_rfl ν (Fin.append w 0) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
        smallTaylorCoeff P.value (0, w) β * ∏ t, P.factor t w ^ β t else 0 := by
  classical
  unfold FlagPresentation.extract
  refine finsum_congr fun β => ?_
  have hcp : complexOrdinaryPart (Fin.append w 0 : ComplexSpace (n + k)) = w := by
    funext j
    simp [complexOrdinaryPart]
  have hpt : P.pointAt m (Fin.append w 0) = ((0 : Fin P.count → ℂ), w) := by
    unfold FlagPresentation.pointAt
    refine Prod.ext ?_ ?_
    · funext t
      simp [hE t]
    · exact hcp
  have hsh : ∀ t, P.shifted m t (Fin.append w 0) = P.factor t w := by
    intro t
    unfold FlagPresentation.shifted flagShiftFrom
    have h0 : ∀ l : Fin m, (if m ≤ l.val then ((P.exponent t l : ℝ) : ℂ) *
        flagScales E (Fin.append w 0 : ComplexSpace (n + k)) l else 0) = 0 :=
      fun l => if_neg (not_le.mpr l.isLt)
    simp [h0, hcp]
  simp only [hpt, hsh]

/-- Counting the directions outside the kernel of `ℓ` when the last direction is peeled off. -/
private theorem lfa_card_filter_succ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : V →L[ℂ] ℂ) (k : ℕ) (v : Fin (k + 1) → V) :
    (Finset.univ.filter fun r : Fin (k + 1) => ℓ (v r) ≠ 0).card =
      (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card +
        (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

/-- Derivative of `ℓ ^ (e + 1) * G` in a direction `u`, where `ℓ` is linear. -/
private theorem lfa_fderivWithin_pow_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : V →L[ℂ] ℂ) {U : Set V} (hU : IsOpen U) {G : V → ℂ} (hG : ContDiffOn ℂ (⊤ : ℕ∞) G U)
    (e : ℕ) {y : V} (hy : y ∈ U) (u : V) :
    fderivWithin ℂ (fun z => ℓ z ^ (e + 1) * G z) U y u =
      ((e + 1 : ℕ) : ℂ) * (ℓ y ^ e * ℓ u) * G y + ℓ y ^ (e + 1) * fderivWithin ℂ G U y u := by
  have hGd : DifferentiableAt ℂ G y := (hG.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hy)
  have hprod : HasFDerivAt (fun z => ℓ z ^ (e + 1) * G z)
      (ℓ y ^ (e + 1) • fderiv ℂ G y + G y • (((e + 1) • ℓ y ^ (e + 1 - 1)) • ℓ)) y :=
    ((ℓ.hasFDerivAt : HasFDerivAt ℓ ℓ y).pow (e + 1)).mul hGd.hasFDerivAt
  simp only [fderivWithin_of_isOpen hU hy]
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Iterated derivatives of `ℓ ^ e * G` vanish at a zero of the linear form `ℓ` when fewer than `e`
of the directions lie outside its kernel. The proof peels off the last direction. -/
private theorem lfa_iteratedFDerivWithin_pow_mul_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ℓ : V →L[ℂ] ℂ) {U : Set V} (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hℓx : ℓ x = 0) (k : ℕ) :
    ∀ (e : ℕ) (G : V → ℂ), ContDiffOn ℂ (⊤ : ℕ∞) G U → ∀ v : Fin k → V,
      (Finset.univ.filter fun r => ℓ (v r) ≠ 0).card < e →
      iteratedFDerivWithin ℂ k (fun y => ℓ y ^ e * G y) U x v = 0 := by
  induction k with
  | zero =>
    intro e G _ v hcard
    have he : 0 < e := by simpa using hcard
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [iteratedFDerivWithin_zero_apply]
    simp [hℓx]
  | succ k ih =>
    intro e G hG v hcard
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := by
      have : 0 < e := lt_of_le_of_lt (Nat.zero_le _) hcard
      exact ⟨e - 1, by omega⟩
    have hdiff : UniqueDiffOn ℂ U := hU.uniqueDiffOn
    have hℓc : ContDiff ℂ (⊤ : ℕ∞) ℓ := ℓ.contDiff
    have hF : ContDiffOn ℂ (⊤ : ℕ∞) (fun z => ℓ z ^ (e' + 1) * G z) U :=
      (hℓc.pow (e' + 1)).contDiffOn.mul hG
    have hC : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y) U :=
      hF.fderivWithin hdiff (by simp)
    have hpeel : iteratedFDerivWithin ℂ (k + 1) (fun y => ℓ y ^ (e' + 1) * G y) U x v =
        iteratedFDerivWithin ℂ k (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y
          (v (Fin.last k))) U x (Fin.init v) := by
      rw [iteratedFDerivWithin_succ_apply_right hdiff hx,
        iteratedFDerivWithin_clm_apply_const_apply hdiff hC (by simp) hx]
    have hGu : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => fderivWithin ℂ G U y (v (Fin.last k))) U :=
      (hG.fderivWithin hdiff (by simp)).clm_apply contDiffOn_const
    have hA₀ : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) U :=
      (hℓc.pow e').contDiffOn.mul (contDiffOn_const.mul hG)
    have hB₀ : ContDiffOn ℂ (⊤ : ℕ∞) (fun y => ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k))) U :=
      (hℓc.pow (e' + 1)).contDiffOn.mul hGu
    have hEq : EqOn (fun y => fderivWithin ℂ (fun z => ℓ z ^ (e' + 1) * G z) U y (v (Fin.last k)))
        ((fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) +
          (fun y => ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k)))) U := by
      intro y hy
      simp only [Pi.add_apply]
      rw [lfa_fderivWithin_pow_mul ℓ hU hG e' hy]
      ring
    have hcardsplit := lfa_card_filter_succ ℓ k v
    have hAzero : (iteratedFDerivWithin ℂ k (fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y))
        U x) (Fin.init v) = 0 := by
      by_cases hu0 : ℓ (v (Fin.last k)) = 0
      · have hfun : (fun y => ℓ y ^ e' * (((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)) = fun _ => 0 := by
          funext y
          simp [hu0]
        rw [hfun]
        simp
      · have hcard' : (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card < e' := by
          have h1 : (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0) = 1 := if_pos hu0
          rw [hcardsplit, h1] at hcard
          omega
        exact ih e' (fun y => ((e' + 1 : ℕ) : ℂ) * ℓ (v (Fin.last k)) * G y)
          (contDiffOn_const.mul hG) (Fin.init v) hcard'
    have hBzero : (iteratedFDerivWithin ℂ k (fun y => ℓ y ^ (e' + 1) * fderivWithin ℂ G U y (v (Fin.last k)))
        U x) (Fin.init v) = 0 := by
      have hcard' : (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card < e' + 1 := by
        have h3 := Nat.le_add_right (Finset.univ.filter fun r : Fin k => ℓ (v r.castSucc) ≠ 0).card
          (if ℓ (v (Fin.last k)) ≠ 0 then 1 else 0)
        rw [hcardsplit] at hcard
        omega
      exact ih (e' + 1) (fun y => fderivWithin ℂ G U y (v (Fin.last k))) hGu (Fin.init v) hcard'
    rw [hpeel, iteratedFDerivWithin_congr hEq hx k,
      iteratedFDerivWithin_add_apply ((hA₀.of_le (by simp)).contDiffWithinAt hx)
        ((hB₀.of_le (by simp)).contDiffWithinAt hx) hdiff hx,
      ContinuousMultilinearMap.add_apply, hAzero, hBzero, add_zero]

/-- Counting the positions of a value in a list. -/
private theorem lfa_card_get_eq_count {α : Type*} [DecidableEq α] (L : List α) (c : α) :
    (Finset.univ.filter fun r : Fin L.length => L.get r = c).card = L.count c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 : (Finset.univ.filter fun r : Fin (x :: L).length => (x :: L).get r = c).card =
        (if x = c then 1 else 0) + (Finset.univ.filter fun r : Fin L.length => L.get r = c).card := by
      rw [Finset.card_filter, Finset.card_filter]
      erw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
      rfl
    rw [h1, ih, List.count_cons]
    by_cases hx : x = c
    · simp [hx, add_comm]
    · simp [hx]

/-- The number of times a coordinate occurs in the multi-index list is its multiplicity. -/
private theorem lfa_count_multiIndexList {p : ℕ} (β : Fin p → ℕ) (c : Fin p) :
    (multiIndexList β).count c = β c := by
  classical
  unfold multiIndexList
  rw [List.count_flatMap]
  have h : ∀ t : Fin p, (List.replicate (β t) t).count c = if t = c then β t else 0 := by
    intro t
    rw [List.count_replicate]
    by_cases htc : t = c
    · subst htc
      simp
    · simp [htc, Ne.symm htc]
  simp only [Function.comp_def, h]
  rw [← Fin.sum_univ_def]
  simp

private theorem lfa_smallTaylor_pow_zero {p : ℕ} (i : Fin p) (d : ℕ)
    (G : (Fin p → ℂ) × ComplexSpace n → ℂ) {w : ComplexSpace n}
    (hG : AnalyticAt ℂ G ((0 : Fin p → ℂ), w)) (β : Fin p → ℕ) (hβ : β i < d) :
    smallTaylorCoeff (fun y => (y.1 i) ^ d * G y) (0, w) β = 0 := by
  classical
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp hG.eventually_analyticAt
  have hGU : ContDiffOn ℂ (⊤ : ℕ∞) G U := fun z hz => ((hUsub hz).contDiffAt).contDiffWithinAt
  let ℓ : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ComplexSpace n))
  have hℓ : ∀ y : (Fin p → ℂ) × ComplexSpace n, ℓ y = y.1 i := fun y => rfl
  have hℓx : ℓ ((0 : Fin p → ℂ), w) = 0 := by simp [hℓ]
  have hcard : (Finset.univ.filter fun r : Fin (multiIndexList β).length =>
      ℓ ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) ≠ 0).card < d := by
    have hfilt : (Finset.univ.filter fun r : Fin (multiIndexList β).length =>
        ℓ ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n)) ≠ 0) =
        Finset.univ.filter fun r : Fin (multiIndexList β).length => (multiIndexList β).get r = i := by
      apply Finset.filter_congr
      intro r _
      rw [hℓ]
      simp only [Pi.single_apply]
      by_cases h : (multiIndexList β).get r = i <;> simp [h, eq_comm]
    rw [hfilt, lfa_card_get_eq_count, lfa_count_multiIndexList]
    exact hβ
  have hiter := lfa_iteratedFDerivWithin_pow_mul_zero ℓ hUo hxU hℓx (multiIndexList β).length d G hGU
    (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) hcard
  have hiter' : iteratedFDerivWithin ℂ (multiIndexList β).length
      (fun y : (Fin p → ℂ) × ComplexSpace n => (y.1 i) ^ d * G y) U ((0 : Fin p → ℂ), w)
      (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))) = 0 :=
    hiter
  unfold smallTaylorCoeff
  rw [← (iteratedFDerivWithin_of_isOpen (multiIndexList β).length hUo) hxU, hiter', zero_div]

/-- Lexicographic exponent coordinates are additive. -/
private theorem lfa_expCoord_add {m : ℕ} (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero =>
    change (PUnit.unit : PUnit) = PUnit.unit + PUnit.unit
    exact Subsingleton.elim _ _
  | succ m ih =>
    have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := by
      funext i
      rfl
    change toLex (x 0 + y 0, exponentOfCoordinates m (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates m (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [← toLex_add]
    apply toLex.injective
    simp [htail, ih]

private theorem lfa_expCoord_sum {m : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Space m) :
    exponentOfCoordinates m (∑ i ∈ s, x i) = ∑ i ∈ s, exponentOfCoordinates m (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exponentOfCoordinates_zero m
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lfa_expCoord_add, ih]

private theorem lfa_expCoord_nsmul {m : ℕ} (k : ℕ) (x : Space m) :
    exponentOfCoordinates m (k • x) = k • exponentOfCoordinates m x := by
  induction k with
  | zero => simpa using exponentOfCoordinates_zero m
  | succ k ih => rw [succ_nsmul, succ_nsmul, lfa_expCoord_add, ih]

/-- The product exponent of a multi-index lies in the additive closure of the exponents. -/
private theorem lfa_productExponent_mem {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (β : Fin P.count → ℕ) :
    P.productExponent β ∈
      AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  unfold FlagPresentation.productExponent
  have h : ∑ t, (β t : ℝ) • P.exponent t = ∑ t, β t • P.exponent t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
  rw [h, lfa_expCoord_sum]
  refine AddSubmonoid.sum_mem _ fun t _ => ?_
  rw [lfa_expCoord_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self t)) _

/-- The flag evaluation has nonzero coefficients only in the additive closure of its exponents. -/
private theorem lfa_flagEvaluation_support {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (ν : Retest.FlagExponent m)
    (hν : (P.flagEvaluation f).coeff ν ≠ 0) :
    ν ∈ AddSubmonoid.closure (Set.range fun t => exponentOfCoordinates m (P.exponent t)) := by
  classical
  by_contra hmem
  apply hν
  have hzero : (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
      P.smallCoeffGerm f β * ∏ t, P.factorGerm t ^ β t else 0) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro β
    split_ifs with h
    · exact absurd (h ▸ lfa_productExponent_mem P β) hmem
    · rfl
  unfold FlagPresentation.flagEvaluation arrayOfCoeff
  split_ifs <;> simp [hzero]

/-- Powers of an array with support in an additive submonoid keep that bound. -/
private theorem lfa_pow_support {R : Type*} [CommRing R] (X : Retest.CoefficientArray m R)
    (M : AddSubmonoid (Retest.FlagExponent m)) (hX : Function.support X.coeff ⊆ (M : Set (Retest.FlagExponent m))) (j : ℕ) :
    Function.support (X ^ j).coeff ⊆ (M : Set (Retest.FlagExponent m)) := by
  induction j with
  | zero =>
    intro ν hν
    rw [pow_zero] at hν
    have h0 : ν = 0 := by
      by_contra h
      apply Function.mem_support.1 hν
      rw [Retest.CoefficientArray.coeff_one, if_neg h]
    rw [h0]
    exact M.zero_mem
  | succ j ih =>
    intro ν hν
    rw [pow_succ] at hν
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_add.1 (Retest.CoefficientArray.support_mul_subset _ _ hν)
    exact M.add_mem (ih hx) (hX hz)
private theorem lfa_arrayOfCoeff_coeff {R : Type*} [Ring R] (f : Retest.FlagExponent m → R)
    (hf : Retest.PrefixLeftFinite (Function.support f)) :
    (arrayOfCoeff f).coeff = f := by
  classical
  unfold arrayOfCoeff
  rw [dif_pos hf]

/-- The support of the triple substitution lies in a prefix-left finite additive submonoid when the three
arrays are supported there. -/
private theorem lfa_tripleSupport_prefixLeftFinite {R : Type*} [CommRing R] (c : ℕ → ℕ → ℕ → R)
    (ζ Q y : Retest.CoefficientArray m R) (M : AddSubmonoid (Retest.FlagExponent m))
    (hM : Retest.PrefixLeftFinite (M : Set (Retest.FlagExponent m)))
    (hζ : Function.support ζ.coeff ⊆ (M : Set (Retest.FlagExponent m))) (hQ : Function.support Q.coeff ⊆ (M : Set (Retest.FlagExponent m)))
    (hy : Function.support y.coeff ⊆ (M : Set (Retest.FlagExponent m))) :
    Retest.PrefixLeftFinite (Function.support fun ν : Retest.FlagExponent m =>
      ∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν) := by
  have hmul : ∀ X Y : Retest.CoefficientArray m R,
      Function.support X.coeff ⊆ (M : Set (Retest.FlagExponent m)) →
      Function.support Y.coeff ⊆ (M : Set (Retest.FlagExponent m)) →
      Function.support (X * Y).coeff ⊆ (M : Set (Retest.FlagExponent m)) := by
    intro X Y hX' hY' μ hμ
    obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_add.1 (Retest.CoefficientArray.support_mul_subset X Y hμ)
    exact M.add_mem (hX' hx) (hY' hz)
  refine Retest.PrefixLeftFinite.mono hM ?_
  intro ν hν
  have hne : (∑ᶠ p : ℕ × ℕ × ℕ, c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν) ≠ 0 := hν
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ × ℕ,
      c p.1 p.2.1 p.2.2 * (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (finsum_eq_zero_of_forall_eq_zero h)
  have hX : (ζ ^ p.1 * Q ^ p.2.1 * y ^ p.2.2).coeff ν ≠ 0 := fun h => hp (by rw [h, mul_zero])
  have hfin := hmul _ _ (hmul _ _ (lfa_pow_support ζ M hζ p.1) (lfa_pow_support Q M hQ p.2.1))
    (lfa_pow_support y M hy p.2.2)
  exact hfin hX

/-- The ratio-and-clock function of a layer chart is analytic at points whose ordinary part lies in
the chart domain. -/
private theorem lfa_analyticAt_theta {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (layerTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * z.1 (layerRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (layerRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (layerRatioCoeff A l : ℂ) * z.1 (layerRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

/-- An analytic function on an open set around the base point of the presentation is small-analytic. -/
private theorem lfa_smallAnalytic_of_open {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    {S : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hS : IsOpen S)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ S) (hf : AnalyticOnNhd ℂ f S) :
    P.SmallAnalytic f := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds h0)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hcv : complexify b ∈ interior v := mem_interior_iff_mem_nhds.mpr hv
  refine ⟨ρ, interior v, hρ, isOpen_interior, hcv, ?_⟩
  refine (hf.mono ?_)
  exact (Set.prod_mono hball interior_subset).trans huv

/-- Germs of functions that agree near the base point coincide. -/
private theorem lfa_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem lfa_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem lfa_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

/-- The flag evaluation of the constant function one is one. -/
private theorem lfa_flagEvaluation_one {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) : P.flagEvaluation (fun _ => (1 : ℂ)) = 1 := by
  have h := P.flagEvaluation_ordinary (V := Set.univ) (h := fun _ : ComplexSpace n => (1 : ℂ))
    isOpen_univ (Set.mem_univ _) analyticOnNhd_const
  have hc : flagConstant (b := b) m (fun _ : Space n => (1 : ℂ)) = 1 := by
    unfold flagConstant
    rw [lfa_germ_one, map_one]
  simpa [hc] using h

/-- Powers of a function analytic on an open neighbourhood of the base point: the flag evaluation of a
power of the layer presentation is the power of the flag evaluation. -/
private theorem lfa_pow_layer (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D)
    (Ω : Set ((Fin (m + 3) → ℂ) × ComplexSpace n)) (hΩ : IsOpen Ω)
    (h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω)
    (f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ) (hf : AnalyticOnNhd ℂ f Ω) (j : ℕ) :
    (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => f y ^ j) =
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation f ^ j := by
  have hSA : ∀ g : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ, AnalyticOnNhd ℂ g Ω →
      (layerPresentation X C word (layerChartData A) 0 0).SmallAnalytic g :=
    fun g hg => lfa_smallAnalytic_of_open _ hΩ h0 hg
  induction j with
  | zero =>
    simp only [pow_zero]
    exact lfa_flagEvaluation_one _
  | succ j ih =>
    have hfun : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => f y ^ (j + 1)) =
        fun y => f y ^ j * f y := funext fun y => pow_succ _ _
    have hm : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => f y ^ j * f y) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => f y ^ j) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation f :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (hSA _ fun y hy => (hf y hy).pow j) (hSA _ hf)
    rw [hfun, hm, ih, pow_succ]

/-- Terms of inverse-clock degree above the matching bound have zero coefficient. -/
private theorem lfa_term_zero_of_degree (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (p q r Nb : ℕ)
    (hN : ∀ β : Fin (m + 3) → ℕ,
      (layerPresentation X C word (layerChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb)
    (hr : Nb < r) :
    (formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff (exponentOfCoordinates m ν) = 0 := by
  classical
  obtain ⟨e0, e1, e2, -, -⟩ := layer_flagEvaluation X C word A
  have hcb : complexify b ∈ (layerPresentation X C word (layerChartData A) 0 0).ordinaryDomain :=
    germ_mem_layerChartData_ordinaryDomain (layerChartData A)
  let Ω : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) :=
    {y | y.2 ∈ (layerChartData A).ordinaryDomain} ∩ layerTheta (layerChartData A) ⁻¹' Metric.ball 0 (1 / 2)
  have hSopen : IsOpen Ω := by
    have hD : IsOpen {y : (Fin (m + 3) → ℂ) × ComplexSpace n | y.2 ∈ (layerChartData A).ordinaryDomain} :=
      (isOpen_layerChartData_ordinaryDomain (layerChartData A)).preimage continuous_snd
    have hcont : ContinuousOn (layerTheta (layerChartData A))
        {y : (Fin (m + 3) → ℂ) × ComplexSpace n | y.2 ∈ (layerChartData A).ordinaryDomain} :=
      fun y hy => (lfa_analyticAt_theta (layerChartData A) y hy).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hD Metric.isOpen_ball
  have hS0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ Ω := by
    refine ⟨hcb, ?_⟩
    simp [layerTheta]
  have hSan : ∀ y ∈ Ω, AnalyticAt ℂ (layerTheta (layerChartData A)) y :=
    fun y hy => lfa_analyticAt_theta (layerChartData A) y hy.1
  have hne : ∀ y ∈ Ω, (1 : ℂ) + layerTheta (layerChartData A) y ≠ 0 := by
    intro y hy h
    have h1 : layerTheta (layerChartData A) y = -1 := by linear_combination h
    have h2 : ‖layerTheta (layerChartData A) y‖ < 1 / 2 := by
      simpa [Metric.mem_ball] using hy.2
    rw [h1] at h2
    norm_num at h2
  have hcoord : ∀ (i : Fin (m + 3)) (y : (Fin (m + 3) → ℂ) × ComplexSpace n),
      AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) y := fun i y =>
    (analyticAt_pi_iff.mp (analyticAt_fst : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y)) i
  have hA0 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) Ω :=
    fun y _ => hcoord 0 y
  have hA1 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) Ω :=
    fun y hy => (analyticAt_const.mul (hcoord 1 y)).mul (analyticAt_const.add (hSan y hy))
  have hA2 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) Ω :=
    fun y hy => (hcoord 2 y).mul ((analyticAt_const.add (hSan y hy)).inv (hne y hy))
  -- the function whose flag evaluation is the monomial, with the factor `(y.1 2)^r` split off
  have hSA : ∀ f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ, AnalyticOnNhd ℂ f Ω →
      (layerPresentation X C word (layerChartData A) 0 0).SmallAnalytic f :=
    fun f hf => lfa_smallAnalytic_of_open _ hSopen hS0 hf
  have hF0pow : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ p) =
      formalDecay D (A.clockExpression 0) ^ p := by
    rw [lfa_pow_layer X word A _ hSopen hS0 _ hA0 p, e0]
  have hF1pow : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) =
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q := by
    rw [lfa_pow_layer X word A _ hSopen hS0 _ hA1 q, e1]
  have hF2pow : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
      Ring.inverse (formalClock D (A.clockExpression 0)) ^ r := by
    rw [lfa_pow_layer X word A _ hSopen hS0 _ hA2 r, e2]
  have hG01 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) Ω :=
    fun y hy => ((hA0 y hy).pow p).mul ((hA1 y hy).pow q)
  have hA2r : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) Ω :=
    fun y hy => (hA2 y hy).pow r
  have hm1 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) =
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ p) *
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) :=
    (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
      (hSA _ fun y hy => (hA0 y hy).pow p) (hSA _ fun y hy => (hA1 y hy).pow q)
  have hm2 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
          (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) :=
    (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul (hSA _ hG01) (hSA _ hA2r)
  have hflag : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
          (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
      formalDecay D (A.clockExpression 0) ^ p *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ q *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r := by
    rw [hm2, hm1, hF0pow, hF1pow, hF2pow]
  have hFeq : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
        (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
      fun y => (y.1 2) ^ r * ((y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
        ((1 + layerTheta (layerChartData A) y)⁻¹) ^ r) := by
    funext y
    rw [mul_pow]
    ring
  have hGA : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
        ((1 + layerTheta (layerChartData A) y)⁻¹) ^ r) Ω :=
    fun y hy => (hG01 y hy).mul (((analyticAt_const.add (hSan y hy)).inv (hne y hy)).pow r)
  have hcont : Continuous (fun t : Space n => ((0 : Fin (m + 3) → ℂ), complexify t)) :=
    continuous_const.prodMk (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hev : ∀ᶠ t in nhds b, ((0 : Fin (m + 3) → ℂ), complexify t) ∈ Ω :=
    hcont.continuousAt.preimage_mem_nhds (hSopen.mem_nhds hS0)
  have hFA3 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
        (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) Ω :=
    fun y hy => (hG01 y hy).mul (hA2r y hy)
  rw [← hflag, (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_coeff
    (hSA _ hFA3) hcb]
  · rw [← lfa_germ_zero]
    apply lfa_germ_congr
    filter_upwards [hev] with t ht
    apply finsum_eq_zero_of_forall_eq_zero
    intro β
    split_ifs with hβ
    · have hz : smallTaylorCoeff (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          (y.1 0 ^ p * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ q) *
            (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) (0, complexify t) β = 0 := by
        rw [hFeq]
        exact lfa_smallTaylor_pow_zero (2 : Fin (m + 3)) r _ (hGA _ ht) β
          (lt_of_le_of_lt (hN β hβ) hr)
      exact (congrArg (fun z => z * _) hz).trans (zero_mul _)
    · rfl

/-! ### Analyticity on the layer room

The analyticity of the derived charge coefficients at the bounded point and of the ordinary
variables is copied from the layer value analyticity file, where these lemmas are private. -/

private theorem lfa_chargeDerivative_analyticOnNhd {U : Set (LayerBoundedPoint S)}
    (hU : IsOpen U) (v : LayerArguments S.left.count S.right.count S.ordinaryDimension)
    (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ)
    (hc : ∀ k l j, AnalyticOnNhd ℂ (c k l j) U) (k l j : ℕ) :
    AnalyticOnNhd ℂ (layerChargeDerivative v c k l j) U := by
  intro w hw
  have hck := hc k l j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else
        ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp [hj]
      exact analyticAt_const
    · simp [hj]
      exact analyticAt_const.mul (hc k l (j - 1) w hw)
  have hsum : AnalyticAt ℂ (fun x =>
      -(k : ℂ) * c k l j x +
        (if j = 0 then 0 else
          ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) w := by
    exact (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k l j) x (layerBoundedDirection v)) w := by
    exact ((ContinuousLinearMap.apply ℂ ℂ (layerBoundedDirection v)).analyticAt _).comp
      ((hc k l j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k l j x +
      (if j = 0 then 0 else
        ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) x)) +
      fderiv ℂ (c k l j) x (layerBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem lfa_jet_analyticOnNhd {C : LayerCertificate K S} (X : LayerChargeDescription Φ)
    (word : List (Fin a)) :
    ∀ i l j, AnalyticOnNhd ℂ (layerJetCoefficient C word X.coefficient i l j)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  have hU : IsOpen (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius)) := isOpen_layerBoundedBox S _ _ _
  induction word with
  | nil =>
      intro i l j
      exact X.analytic i l j
  | cons r rest ih =>
      intro i l j
      exact lfa_chargeDerivative_analyticOnNhd hU (C.layout (Pi.single r 1))
        (layerJetCoefficient C rest X.coefficient) ih i l j

private theorem lfa_analyticAt_boundedPointAt {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => layerBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := layerComplexLayout C
        map_add' := by
          intro x z
          simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [layerComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        layerComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (layerComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (layerComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

private theorem lfa_coord_analyticAt (i : Fin (m + 3))
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) :
    AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 i) y :=
  (analyticAt_pi_iff.mp
    (analyticAt_fst : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y)) i

private theorem lfa_jet_analyticOnRoom {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (X : LayerChargeDescription Φ) (word : List (Fin a)) (Y : LayerChartData A E)
    (κ ℓ r : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt Y y.2))
      (layerRoom (B := B) Y) := by
  intro y hy
  have hcoeffAt : AnalyticAt ℂ (layerJetCoefficient C word X.coefficient κ ℓ r)
      (layerBoundedPointAt Y y.2) :=
    lfa_jet_analyticOnNhd X word κ ℓ r (layerBoundedPointAt Y y.2) hy.2.1
  have hbpa : AnalyticAt ℂ (fun w : ComplexSpace n => layerBoundedPointAt Y w) y.2 :=
    lfa_analyticAt_boundedPointAt Y y.2 hy.1
  exact (hcoeffAt.comp hbpa).comp analyticAt_snd

private theorem lfa_room_unit_ne {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y ∈ layerRoom (B := B) Y) : (1 : ℂ) + layerTheta Y y ≠ 0 := by
  intro h
  have h1 : layerTheta Y y = -1 := by linear_combination h
  have h2 : ‖layerTheta Y y‖ < 1 / 4 := hy.2.2
  rw [h1, norm_neg, norm_one] at h2
  norm_num at h2

private theorem lfa_room_f0 {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0)
      (layerRoom (B := B) Y) :=
  fun y _ => lfa_coord_analyticAt 0 y

private theorem lfa_room_f1 {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta Y y)) (layerRoom (B := B) Y) :=
  fun y hy => ((analyticAt_const (v := (layerLeadCoeff A : ℂ))).mul
      (lfa_coord_analyticAt 1 y)).mul
    ((analyticAt_const (v := (1 : ℂ))).add (lfa_analyticAt_theta Y y hy.1))

private theorem lfa_room_f2 {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      y.1 2 * (1 + layerTheta Y y)⁻¹) (layerRoom (B := B) Y) :=
  fun y hy => (lfa_coord_analyticAt 2 y).mul
    (((analyticAt_const (v := (1 : ℂ))).add (lfa_analyticAt_theta Y y hy.1)).inv
      (lfa_room_unit_ne Y y hy))

private theorem lfa_mono_analyticOnRoom {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (κ ℓ r : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta Y y)) ^ ℓ) *
        (y.1 2 * (1 + layerTheta Y y)⁻¹) ^ r) (layerRoom (B := B) Y) :=
  fun y hy => ((((lfa_room_f0 (B := B) Y) y hy).pow (κ - ℓ)).mul
      (((lfa_room_f1 (B := B) Y) y hy).pow ℓ)).mul
    (((lfa_room_f2 (B := B) Y) y hy).pow r)

/-- The base point, with zero small arguments, lies in the layer room: its bounded arguments lie in the
library box shrunk by a fixed margin, which is inside the doubled box. -/
private theorem lfa_zero_mem_room {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (hC : B.Compatible C) :
    ((0 : Fin (m + 3) → ℂ), complexify b) ∈ layerRoom (B := B) (layerChartData A) := by
  obtain ⟨hord, hbox⟩ := germ_mem_layerBoxRoom B hC (layerChartData A)
  have hmg : (0 : ℝ) ≤ layerBoxMargin B A := le_max_left _ _
  have hbox' : layerBoundedPointAt (layerChartData A) (complexify b) ∈
      layerBoundedBox S (B.amplitude - layerBoxMargin B A) (B.inputRadius - layerBoxMargin B A)
        (B.parameterRadius - layerBoxMargin B A) := hbox
  obtain ⟨h1, h2, h3, h4⟩ := hbox'
  have n1 := norm_nonneg (layerBoundedPointAt (layerChartData A) (complexify b)).1
  have n2 := norm_nonneg (layerBoundedPointAt (layerChartData A) (complexify b)).2.1
  have n3 := norm_nonneg ((layerBoundedPointAt (layerChartData A) (complexify b)).2.2.1 -
    (S.base.stateCenter : ℂ))
  have n4 := norm_nonneg ((layerBoundedPointAt (layerChartData A) (complexify b)).2.2.2 -
    complexify S.base.parameterCenter)
  refine ⟨hord, ?_, ?_⟩
  · show layerBoundedPointAt (layerChartData A) (complexify b) ∈
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)
    simp only [layerBoundedBox, Set.mem_setOf_eq] at h1 h2 h3 h4 ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · show ‖layerTheta (layerChartData A) ((0 : Fin (m + 3) → ℂ), complexify b)‖ < 1 / 4
    simp [layerTheta]

/-- The coefficient of the flag evaluation of a finite sum of functions analytic on an open set
containing the base point is the sum of the coefficients. -/
private theorem lfa_coeff_sum_flagEvaluation {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} (P : FlagPresentation E)
    {Ω : Set ((Fin P.count → ℂ) × ComplexSpace n)} (hΩ : IsOpen Ω)
    (h0 : ((0 : Fin P.count → ℂ), complexify b) ∈ Ω)
    (g : ℕ → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    (hg : ∀ ℓ, AnalyticOnNhd ℂ (g ℓ) Ω) (ν : Retest.FlagExponent m) (N : ℕ) :
    (P.flagEvaluation (fun y => ∑ ℓ ∈ Finset.range (N + 1), g ℓ y)).coeff ν =
      ∑ ℓ ∈ Finset.range (N + 1), (P.flagEvaluation (g ℓ)).coeff ν := by
  induction N with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
  | succ N ih =>
      have hA : AnalyticOnNhd ℂ (fun y => ∑ ℓ ∈ Finset.range (N + 1), g ℓ y) Ω :=
        fun y hy => Finset.analyticAt_fun_sum _ fun ℓ _ => hg ℓ y hy
      have hfun : (fun y => ∑ ℓ ∈ Finset.range (N + 1 + 1), g ℓ y) =
          fun y => (∑ ℓ ∈ Finset.range (N + 1), g ℓ y) + g (N + 1) y := by
        funext y
        rw [Finset.sum_range_succ]
      rw [hfun, P.flagEvaluation_add (lfa_smallAnalytic_of_open P hΩ h0 hA)
        (lfa_smallAnalytic_of_open P hΩ h0 (hg (N + 1)))]
      rw [Finset.sum_range_succ (fun ℓ => (P.flagEvaluation (g ℓ)).coeff ν) (N + 1)]
      simp only [Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply, ih]

/-- The flag evaluation does not depend on the inverse-clock degree or the charge of the presentation,
which enter only through the value. -/
private theorem lfa_flagEvaluation_indep (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (κ d : ℕ)
    (f : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ) :
    (layerPresentation X C word (layerChartData A) κ d).flagEvaluation f =
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation f := by
  unfold FlagPresentation.flagEvaluation
  first
    | rfl
    | simp only [layerPresentation]

open Classical in
/-- The flag expansion of one inverse-clock degree of the layer value, at the coefficient `ν`, is the
germ of the terminal extraction of that degree. -/
private theorem lfa_slice (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (hC : B.Compatible C)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (κ r : ℕ)
    (hb : complexify b ∈ (layerPresentation X C word (layerChartData A) κ r).ordinaryDomain) :
    ∑ ℓ ∈ Finset.range (κ + 1),
        ordinaryGermAt b (fun t => layerJetCoefficient C word X.coefficient κ ℓ r
          (layerBoundedArguments C (A.boundedArguments t))) *
          (formalDecay D (A.clockExpression 0) ^ (κ - ℓ) *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => ∑ᶠ β : Fin (m + 3) → ℕ,
        if (layerPresentation X C word (layerChartData A) κ r).Matches m le_rfl ν β then
          smallTaylorCoeff (layerValue X C word (layerChartData A) κ r) (0, complexify t) β *
            ∏ s, (layerPresentation X C word (layerChartData A) κ r).factor s (complexify t) ^ β s
        else 0) := by
  have hΩ : IsOpen (layerRoom (B := B) (layerChartData A)) := isOpen_layerRoom _
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ layerRoom (B := B) (layerChartData A) :=
    lfa_zero_mem_room hC
  have hSA : ∀ g : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ g (layerRoom (B := B) (layerChartData A)) →
        (layerPresentation X C word (layerChartData A) 0 0).SmallAnalytic g :=
    fun g hg => lfa_smallAnalytic_of_open _ hΩ h0 hg
  have hgAn : ∀ ℓ : ℕ, AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt (layerChartData A) y.2) *
        ((y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
            (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
          (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r))
        (layerRoom (B := B) (layerChartData A)) := fun ℓ =>
    (lfa_jet_analyticOnRoom X word (layerChartData A) κ ℓ r).mul
      (lfa_mono_analyticOnRoom (layerChartData A) κ ℓ r)
  have hmonoF : ∀ ℓ : ℕ, (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
            (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
          (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
      formalDecay D (A.clockExpression 0) ^ (κ - ℓ) *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ r := by
    intro ℓ
    obtain ⟨e0, e1, e2, -, -⟩ := layer_flagEvaluation X C word A
    have hA0 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ (κ - ℓ))
        (layerRoom (B := B) (layerChartData A)) :=
      fun y hy => (((lfa_room_f0 (B := B) (layerChartData A)) y hy).pow _)
    have hA1 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ ℓ)
        (layerRoom (B := B) (layerChartData A)) :=
      fun y hy => (((lfa_room_f1 (B := B) (layerChartData A)) y hy).pow _)
    have hA2 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r)
        (layerRoom (B := B) (layerChartData A)) :=
      fun y hy => (((lfa_room_f2 (B := B) (layerChartData A)) y hy).pow _)
    have hA01 : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
          (1 + layerTheta (layerChartData A) y)) ^ ℓ)
        (layerRoom (B := B) (layerChartData A)) :=
      fun y hy => (hA0 y hy).mul (hA1 y hy)
    have hm1 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
              (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
            (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
              (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (hSA _ hA01) (hSA _ hA2)
    have hm2 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
            (1 + layerTheta (layerChartData A) y)) ^ ℓ) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0 ^ (κ - ℓ)) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) ^ ℓ) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (hSA _ hA0) (hSA _ hA1)
    rw [hm1, hm2,
      lfa_pow_layer X word A _ hΩ h0 _ (lfa_room_f0 (B := B) (layerChartData A)) (κ - ℓ),
      lfa_pow_layer X word A _ hΩ h0 _ (lfa_room_f1 (B := B) (layerChartData A)) ℓ,
      lfa_pow_layer X word A _ hΩ h0 _ (lfa_room_f2 (B := B) (layerChartData A)) r,
      e0, e1, e2]
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1),
      ordinaryGermAt b (fun t => layerJetCoefficient C word X.coefficient κ ℓ r
          (layerBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ (κ - ℓ) *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ r).coeff
          (exponentOfCoordinates m ν) =
      ((layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt (layerChartData A) y.2) *
            ((y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
                (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
              (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r))).coeff
          (exponentOfCoordinates m ν) := by
    intro ℓ _
    have hjet : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt (layerChartData A) y.2))
        (layerRoom (B := B) (layerChartData A)) :=
      lfa_jet_analyticOnRoom X word (layerChartData A) κ ℓ r
    have hmono : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
            (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
          (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r)
        (layerRoom (B := B) (layerChartData A)) :=
      lfa_mono_analyticOnRoom (layerChartData A) κ ℓ r
    have hm : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt (layerChartData A) y.2) *
            ((y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
                (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
              (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r)) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            layerJetCoefficient C word X.coefficient κ ℓ r
              (layerBoundedPointAt (layerChartData A) y.2)) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
            (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
                (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
              (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (hSA _ hjet) (hSA _ hmono)
    have hj4 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
          layerJetCoefficient C word X.coefficient κ ℓ r
            (layerBoundedPointAt (layerChartData A) y.2)) =
        flagConstant m (fun t => layerJetCoefficient C word X.coefficient κ ℓ r
          (layerBoundedArguments C (A.boundedArguments t))) :=
      (layer_flagEvaluation X C word A).2.2.2.1 κ ℓ r
    rw [hm, hj4, hmonoF ℓ]
    unfold flagConstant
    rw [← Hilbert16.Retest.CoefficientArray.single_zero_exponent,
      Hilbert16.Retest.CoefficientArray.coeff_single_mul, sub_zero]
  have hval : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ ℓ ∈ Finset.range (κ + 1),
        layerJetCoefficient C word X.coefficient κ ℓ r (layerBoundedPointAt (layerChartData A) y.2) *
          ((y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
              (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
            (y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) ^ r)) =
      layerValue X C word (layerChartData A) κ r := by
    funext y
    unfold layerValue
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  have hSk : (layerPresentation X C word (layerChartData A) κ r).SmallAnalytic
      (layerValue X C word (layerChartData A) κ r) :=
    lfa_smallAnalytic_of_open _ hΩ h0 (analyticOnNhd_layerValue X C word (layerChartData A) κ r)
  have hPk := (layerPresentation X C word (layerChartData A) κ r).flagEvaluation_coeff hSk hb ν
  rw [lfa_flagEvaluation_indep X word A κ r (layerValue X C word (layerChartData A) κ r)] at hPk
  rw [Finset.sum_congr rfl hterm,
    ← lfa_coeff_sum_flagEvaluation (layerPresentation X C word (layerChartData A) 0 0) hΩ h0 _ hgAn
      (exponentOfCoordinates m ν) κ]
  refine Eq.trans (congrArg (fun F : (Fin (m + 3) → ℂ) × ComplexSpace n → ℂ =>
    ((layerPresentation X C word (layerChartData A) 0 0).flagEvaluation F).coeff
      (exponentOfCoordinates m ν)) hval) ?_
  exact hPk

/-! ### Germ additivity and analyticity of the extracted terms

The analyticity lemmas below repeat those of the flag evaluation coefficient file, where they are
private. -/

private theorem lfa_ordinaryGermAt_eq_ofFun {g : Space n → ℂ} (h : AnalyticAt ℝ g b) :
    ordinaryGermAt b g = ComplexOrdinaryGerm.ofFun g h := by
  unfold ordinaryGermAt
  rw [dif_pos h]

private theorem lfa_coe_ordinaryGermAt {g : Space n → ℂ} (h : AnalyticAt ℝ g b) :
    ((ordinaryGermAt b g : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) =
      ((g : Space n → ℂ) : Germ (nhds b) ℂ) := by
  rw [lfa_ordinaryGermAt_eq_ofFun h]
  rfl

/-- The germ of a finite sum of functions analytic at the base point is the sum of the germs. -/
private theorem lfa_germ_finset_sum {ι : Type*} (s : Finset ι) {u : ι → Space n → ℂ}
    (hu : ∀ i, AnalyticAt ℝ (u i) b) :
    ordinaryGermAt b (fun t => ∑ i ∈ s, u i t) = ∑ i ∈ s, ordinaryGermAt b (u i) := by
  have hA : AnalyticAt ℝ (fun t : Space n => ∑ i ∈ s, u i t) b :=
    Finset.analyticAt_fun_sum s fun i _ => hu i
  apply Subtype.ext
  have h1 : ((ordinaryGermAt b (fun t => ∑ i ∈ s, u i t) : ComplexOrdinaryGerm b) :
        Germ (nhds b) ℂ) = (((∑ i ∈ s, u i) : Space n → ℂ) : Germ (nhds b) ℂ) := by
    have hfun : ((fun t : Space n => ∑ i ∈ s, u i t) : Space n → ℂ) = (∑ i ∈ s, u i) := by
      funext t
      rw [Finset.sum_apply]
    rw [lfa_ordinaryGermAt_eq_ofFun hA]
    show ((fun t : Space n => ∑ i ∈ s, u i t) : Germ (nhds b) ℂ) =
      (((∑ i ∈ s, u i) : Space n → ℂ) : Germ (nhds b) ℂ)
    rw [hfun]
  rw [h1, Germ.coe_sum]
  rw [show ((∑ i ∈ s, ordinaryGermAt b (u i) : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) =
      ∑ i ∈ s, ((ordinaryGermAt b (u i) : ComplexOrdinaryGerm b) : Germ (nhds b) ℂ) from by simp]
  rw [Finset.sum_congr rfl (fun i _ => lfa_coe_ordinaryGermAt (hu i))]

private def lfa_complexifyCLM (n : ℕ) : Space n →L[ℝ] ComplexSpace n where
  toFun := complexify
  map_add' := by
    intro x y
    ext j
    simp [complexify]
  map_smul' := by
    intro c x
    ext j
    simp [complexify]
  cont := by
    rw [continuous_pi_iff]
    intro j
    exact Complex.continuous_ofReal.comp (continuous_apply j)

private theorem lfa_analyticAt_complexify :
    AnalyticAt ℝ (fun t : Space n => complexify t) b :=
  (lfa_complexifyCLM n).analyticAt b

private theorem lfa_analyticAt_smallTay {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β) b := by
  obtain ⟨ρ, V, hρ, hV, hbV, hfan⟩ := hf
  have hmem : ((0 : Fin P.count → ℂ), complexify b) ∈
      Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V := ⟨by simpa using hρ, hbV⟩
  have hiter : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length f)
      ((0 : Fin P.count → ℂ), complexify b) :=
    hfan.iteratedFDeriv (multiIndexList β).length _ hmem
  have hw : AnalyticAt ℂ
      (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0)))
      ((0 : Fin P.count → ℂ), complexify b) :=
    (ContinuousMultilinearMap.apply ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin P.count → ℂ) × ComplexSpace n) ℂ
      (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))).analyticAt
      (iteratedFDeriv ℂ (multiIndexList β).length f ((0 : Fin P.count → ℂ), complexify b))
      |>.comp hiter
  have hreal : AnalyticAt ℝ
      (fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0)))
      ((0 : Fin P.count → ℂ), complexify b) := hw.restrictScalars
  have hcc : AnalyticAt ℝ (fun t : Space n => ((0 : Fin P.count → ℂ), complexify t)) b :=
    (analyticAt_const (v := (0 : Fin P.count → ℂ))).prod lfa_analyticAt_complexify
  have hcomp : AnalyticAt ℝ
      (fun t : Space n => iteratedFDeriv ℂ (multiIndexList β).length f
        ((0 : Fin P.count → ℂ), complexify t)
        (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))) b :=
    AnalyticAt.comp (x := b)
      (f := fun t : Space n => ((0 : Fin P.count → ℂ), complexify t))
      (g := fun y : (Fin P.count → ℂ) × ComplexSpace n =>
        iteratedFDeriv ℂ (multiIndexList β).length f y
          (fun r => (Pi.single ((multiIndexList β).get r) 1, 0))) hreal hcc
  have hdiv := hcomp.div_const (c := ∏ t, ((β t).factorial : ℂ))
  simpa only [smallTaylorCoeff] using hdiv

private theorem lfa_analyticAt_factor {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (hb : complexify b ∈ P.ordinaryDomain) (s : Fin P.count) :
    AnalyticAt ℝ (fun t : Space n => P.factor s (complexify t)) b :=
  ((P.factor_analytic s) (complexify b) hb).restrictScalars.comp lfa_analyticAt_complexify

private theorem lfa_analyticAt_factorProd {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} (P : FlagPresentation E) (hb : complexify b ∈ P.ordinaryDomain)
    (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => ∏ s, P.factor s (complexify t) ^ β s) b := by
  have hfun : (∏ s, (fun t : Space n => P.factor s (complexify t)) ^ β s) =
      (fun t => ∏ s, P.factor s (complexify t) ^ β s) := by
    funext t
    rw [Finset.prod_apply]
    simp
  rw [← hfun]
  exact Finset.analyticAt_prod Finset.univ
    (fun s _ => (lfa_analyticAt_factor P hb s).pow (β s))

private theorem lfa_analyticAt_summand {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hb : complexify b ∈ P.ordinaryDomain) (β : Fin P.count → ℕ) :
    AnalyticAt ℝ (fun t : Space n => smallTaylorCoeff f (0, complexify t) β *
      ∏ s, P.factor s (complexify t) ^ β s) b :=
  (lfa_analyticAt_smallTay P hf β).mul (lfa_analyticAt_factorProd P hb β)

open Classical in
/-- The extracted function of a flag presentation is real-analytic at the base point. -/
private theorem lfa_extract_analyticAt {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hb : complexify b ∈ P.ordinaryDomain) (ν : Space m) :
    AnalyticAt ℝ (fun t : Space n => ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
      smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) b := by
  have hfin : (fun t : Space n => ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl ν β then
      smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0) =
      fun t => ∑ β ∈ (P.matches_finite m le_rfl ν).toFinset,
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s := by
    funext t
    rw [finsum_eq_sum_of_support_subset _ (s := (P.matches_finite m le_rfl ν).toFinset) ?_]
    · refine Finset.sum_congr rfl fun β hβ => ?_
      rw [if_pos]
      exact (Set.Finite.mem_toFinset (P.matches_finite m le_rfl ν)).mp hβ
    · intro β hβ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset (P.matches_finite m le_rfl ν)]
      by_contra h
      have hM : ¬ P.Matches m le_rfl ν β := h
      exact (Function.mem_support.mp hβ) (if_neg hM)
  rw [hfin]
  exact Finset.analyticAt_fun_sum _ fun β _ => lfa_analyticAt_summand P hf hb β

private theorem lfa_flagFirstIndex_le (ν : Space m) : flagFirstIndex ν ≤ m := by
  unfold flagFirstIndex
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

private theorem lfa_eq_zero_of_flagFirstIndex_eq {ν : Space m} (h : flagFirstIndex ν = m) :
    ν = 0 := by
  funext j
  by_contra hj
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, by simpa using hj⟩
  have h1 : flagFirstIndex ν = Nat.find hex := by simp only [flagFirstIndex, dif_pos hex]
  have h2 : Nat.find hex < m := (Nat.find_spec hex).1
  omega

/-- At the last band every small argument is early, since its exponent is nonzero. -/
private theorem lfa_early_band {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    (P : FlagPresentation E) (t : Fin P.count) : P.Early m t := by
  have hle := lfa_flagFirstIndex_le (P.exponent t)
  by_contra h
  have heq : flagFirstIndex (P.exponent t) = m := le_antisymm hle (not_lt.mp h)
  have hzero : P.exponent t = 0 := lfa_eq_zero_of_flagFirstIndex_eq heq
  have hpos := P.exponent_positive t
  rw [hzero, exponentOfCoordinates_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The additive closure of the exponents of the layer presentation is prefix-left finite. -/
private theorem lfa_exponentMonoid_prefixLeftFinite {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    Retest.PrefixLeftFinite ((AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
      exponentOfCoordinates m (layerExponent A t)) : AddSubmonoid (Retest.FlagExponent m)) :
        Set (Retest.FlagExponent m)) :=
  (Retest.PrefixLeftFinite.of_finite (Set.finite_range _)).addSubmonoid_closure (by
    rintro _ ⟨t, rfl⟩
    exact layerExponent_positive A t)

/-- The matching multi-indices do not depend on the charge or the inverse-clock degree. -/
private theorem lfa_matches_indep (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (κ d κ' d' : ℕ)
    (β : Fin (m + 3) → ℕ) :
    (layerPresentation X C word (layerChartData A) κ d).Matches m le_rfl ν β ↔
      (layerPresentation X C word (layerChartData A) κ' d').Matches m le_rfl ν β := by
  unfold FlagPresentation.Matches FlagPresentation.Early
  first
    | exact Iff.rfl
    | simp only [layerPresentation]

/-- The value of the layer presentation, split off the factor of the inverse-clock degree. -/
private theorem lfa_value_factor (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (κ d : ℕ) :
    layerValue X C word Y κ d = fun y => y.1 2 ^ d * ∑ ℓ ∈ Finset.range (κ + 1),
      layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
        (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta Y y)) ^ ℓ) *
          ((1 + layerTheta Y y)⁻¹) ^ d := by
  funext y
  unfold layerValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ring

/-- The bracket of the value factorisation is analytic on the layer room. -/
private theorem lfa_G_analyticOnRoom (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ ℓ ∈ Finset.range (κ + 1),
        layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
          (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta Y y)) ^ ℓ) *
            ((1 + layerTheta Y y)⁻¹) ^ d) (layerRoom (B := B) Y) := by
  intro y hy
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have hjet : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y z.2)) y :=
    lfa_jet_analyticOnRoom X word Y κ ℓ d y hy
  have hθ : AnalyticAt ℂ (layerTheta Y) y := lfa_analyticAt_theta Y y hy.1
  have hu : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y z) y :=
    (analyticAt_const (v := (1 : ℂ))).add hθ
  have hA : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (layerLeadCoeff A : ℂ) * z.1 1 * (1 + layerTheta Y z)) y :=
    ((analyticAt_const (v := (layerLeadCoeff A : ℂ))).mul (lfa_coord_analyticAt 1 y)).mul hu
  have hinv : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      (1 + layerTheta Y z)⁻¹) y :=
    hu.inv (lfa_room_unit_ne Y y hy)
  exact (hjet.mul (((lfa_coord_analyticAt 0 y).pow (κ - ℓ)).mul (hA.pow ℓ))).mul (hinv.pow d)

/-- The extraction of an inverse-clock degree beyond the matching bound vanishes near the base point. -/
private theorem lfa_extract_vanish (X : LayerChargeDescription Φ) {C : LayerCertificate K S}
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) (κ d Nb : ℕ)
    (hN : ∀ β : Fin (m + 3) → ℕ,
      (layerPresentation X C word (layerChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb)
    (hd : Nb < d) (w : ComplexSpace n)
    (hw : ((0 : Fin (m + 3) → ℂ), w) ∈ layerRoom (B := B) (layerChartData A)) :
    (layerPresentation X C word (layerChartData A) κ d).extract m le_rfl ν (Fin.append w 0) = 0 := by
  classical
  rw [lfa_extract_top (layerPresentation X C word (layerChartData A) κ d)
    (fun t => lfa_early_band _ t) ν w]
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  by_cases hβ : (layerPresentation X C word (layerChartData A) κ d).Matches m le_rfl ν β
  · have hβ2 : β (2 : Fin (m + 3)) ≤ Nb := hN β ((lfa_matches_indep X word A ν κ d 0 0 β).mp hβ)
    have hfun : (layerPresentation X C word (layerChartData A) κ d).value =
        fun y => y.1 2 ^ d * ∑ ℓ ∈ Finset.range (κ + 1),
          layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt (layerChartData A) y.2) *
            (y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 *
              (1 + layerTheta (layerChartData A) y)) ^ ℓ) *
              ((1 + layerTheta (layerChartData A) y)⁻¹) ^ d :=
      lfa_value_factor X word (layerChartData A) κ d
    have hz : smallTaylorCoeff (layerPresentation X C word (layerChartData A) κ d).value
        (0, w) β = 0 := by
      rw [hfun]
      exact lfa_smallTaylor_pow_zero (2 : Fin (m + 3)) d _
        (lfa_G_analyticOnRoom X word (layerChartData A) κ d ((0 : Fin (m + 3) → ℂ), w) hw) β
        (lt_of_le_of_lt hβ2 hd)
    rw [if_pos hβ, hz, zero_mul]
  · rw [if_neg hβ]

set_option maxHeartbeats 1000000 in
/-- The coefficient of the extracted layer array at an exponent tuple is the
germ at the base point of the terminal function on real ordinary points.
Formal side: `tripleSubstitution` of the derived coefficient germs in
`ζ = formalDecay`, `Q = formalClock · ζ`, `y = Ring.inverse formalClock`, where the
formal clock is `A₀ Z_i (1 + Θ)` with `Θ` the formal linear form in the ratio
monomials and `h₀`; analytic side: `layerValue κ d` is
`∑_ℓ c(κ,ℓ,d) ζ^{κ-ℓ} (A₀ (Z_iζ) (1+Θ))^ℓ (h₀ (1+Θ)⁻¹)^d`, whose Taylor coefficients in
the small arguments at zero are the coefficients of the same series with the
monomials `ζ, Z_iζ, h₀, Z_l/Z_i` treated as independent; extraction collects
them by flag exponent with the ordinary factors, exactly as the coefficient of
the formal product collects the factor germs (`formalDecay` carries `e^{-o}`,
`formalScale` the backgrounds).
Source: `07-regular.tex:433–509`. -/
theorem layerExtractedArray_coeff_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (sign : Bool) (ν : Space m) :
    ((layerExtractedArray X C A word) sign).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => layerLeafValue X C word A ν (complexify t)) := by
  classical
  have hΩ : IsOpen (layerRoom (B := B) (layerChartData A)) := isOpen_layerRoom _
  have h0 : ((0 : Fin (m + 3) → ℂ), complexify b) ∈ layerRoom (B := B) (layerChartData A) :=
    lfa_zero_mem_room hC
  have hbY : complexify b ∈ (layerChartData A).ordinaryDomain :=
    germ_mem_layerChartData_ordinaryDomain (layerChartData A)
  obtain ⟨e0, e1, e2, -, -⟩ := layer_flagEvaluation X C word A
  -- the three formal arrays lie in the additive closure of the exponents
  have hζ : Function.support (formalDecay D (A.clockExpression 0)).coeff ⊆
      ((AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
        exponentOfCoordinates m (layerExponent A t)) : AddSubmonoid (Retest.FlagExponent m)) :
        Set (Retest.FlagExponent m)) := by
    intro ν' hν'
    rw [← e0] at hν'
    exact lfa_flagEvaluation_support (layerPresentation X C word (layerChartData A) 0 0)
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) ν' (Function.mem_support.mp hν')
  have hQ : Function.support
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)).coeff ⊆
      ((AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
        exponentOfCoordinates m (layerExponent A t)) : AddSubmonoid (Retest.FlagExponent m)) :
        Set (Retest.FlagExponent m)) := by
    intro ν' hν'
    rw [← e1] at hν'
    exact lfa_flagEvaluation_support (layerPresentation X C word (layerChartData A) 0 0)
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerLeadCoeff A : ℂ) * y.1 1 *
        (1 + layerTheta (layerChartData A) y)) ν' (Function.mem_support.mp hν')
  have hy : Function.support (Ring.inverse (formalClock D (A.clockExpression 0))).coeff ⊆
      ((AddSubmonoid.closure (Set.range fun t : Fin (m + 3) =>
        exponentOfCoordinates m (layerExponent A t)) : AddSubmonoid (Retest.FlagExponent m)) :
        Set (Retest.FlagExponent m)) := by
    intro ν' hν'
    rw [← e2] at hν'
    exact lfa_flagEvaluation_support (layerPresentation X C word (layerChartData A) 0 0)
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹)
      ν' (Function.mem_support.mp hν')
  have hPLF := lfa_tripleSupport_prefixLeftFinite
    (fun i l j => ordinaryGermAt b fun t => layerJetCoefficient C word X.coefficient (i + l) l j
      (layerBoundedArguments C (A.boundedArguments t)))
    (formalDecay D (A.clockExpression 0))
    (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0))
    (Ring.inverse (formalClock D (A.clockExpression 0)))
    (AddSubmonoid.closure (Set.range fun t : Fin (m + 3) => exponentOfCoordinates m (layerExponent A t)))
    (lfa_exponentMonoid_prefixLeftFinite A) hζ hQ hy
  have hLHS : ((layerExtractedArray X C A word) sign).coeff (exponentOfCoordinates m ν) =
      ∑ᶠ p : ℕ × ℕ × ℕ, ordinaryGermAt b (fun t => layerJetCoefficient C word X.coefficient
          (p.1 + p.2.1) p.2.1 p.2.2 (layerBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ p.1 *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
              (exponentOfCoordinates m ν) :=
    congrFun (lfa_arrayOfCoeff_coeff _ hPLF) (exponentOfCoordinates m ν)
  -- the degree cutoff of the inverse-clock series
  obtain ⟨Nb, hN⟩ : ∃ Nb : ℕ, ∀ β : Fin (m + 3) → ℕ,
      (layerPresentation X C word (layerChartData A) 0 0).Matches m le_rfl ν β → β 2 ≤ Nb :=
    lfa_matches_bound (layerPresentation X C word (layerChartData A) 0 0) ν (2 : Fin (m + 3))
  -- the terms vanish off the charge `κ` and beyond the cutoff
  have hzeroC : ∀ i l j : ℕ, i + l ≠ layerCharge A ν →
      (formalDecay D (A.clockExpression 0) ^ i *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ l *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ j).coeff
            (exponentOfCoordinates m ν) = 0 := by
    intro i l j hne
    have hA : layerLeadCoeff A ≠ 0 := (layerLeadCoeff_pos A).ne'
    apply (layer_flagEvaluation X C word A).2.2.2.2 i l j ν
    intro h
    apply hne
    unfold layerCharge
    rw [dif_pos (layerLeadNode A).isLt]
    have hx : ν ⟨(layerLeadNode A).val, (layerLeadNode A).isLt⟩ / layerLeadCoeff A =
        ((i + l : ℕ) : ℝ) := by
      rw [show ν ⟨(layerLeadNode A).val, (layerLeadNode A).isLt⟩ = ν (layerLeadNode A) from rfl, h]
      push_cast
      field_simp
    rw [hx, Nat.floor_natCast]
  have hzeroD : ∀ i l j : ℕ, Nb < j →
      (formalDecay D (A.clockExpression 0) ^ i *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ l *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ j).coeff
            (exponentOfCoordinates m ν) = 0 :=
    fun i l j hj => lfa_term_zero_of_degree X word A ν i l j Nb hN hj
  -- the nonzero terms are indexed by the cutoff `j ≤ Nb` and the degree `ℓ ≤ κ`
  have hsupp : Function.support (fun p : ℕ × ℕ × ℕ => ordinaryGermAt b
      (fun t => layerJetCoefficient C word X.coefficient (p.1 + p.2.1) p.2.1 p.2.2
        (layerBoundedArguments C (A.boundedArguments t))) *
      (formalDecay D (A.clockExpression 0) ^ p.1 *
        (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
          Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
            (exponentOfCoordinates m ν)) ⊆
      ↑(((Finset.range (Nb + 1)) ×ˢ (Finset.range (layerCharge A ν + 1))).image
        (fun q : ℕ × ℕ => (layerCharge A ν - q.2, q.2, q.1))) := by
    intro p hp
    rw [Function.mem_support] at hp
    have hp' : p.1 + p.2.1 = layerCharge A ν ∧ p.2.2 ≤ Nb := by
      by_contra hcon
      apply hp
      by_cases h1 : p.1 + p.2.1 = layerCharge A ν
      · have h2 : Nb < p.2.2 := by
          by_contra h2
          exact hcon ⟨h1, not_lt.mp h2⟩
        rw [hzeroD p.1 p.2.1 p.2.2 h2, mul_zero]
      · rw [hzeroC p.1 p.2.1 p.2.2 h1, mul_zero]
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(p.2.2, p.2.1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · show (layerCharge A ν - p.2.1, p.2.1, p.2.2) = p
      rw [show layerCharge A ν - p.2.1 = p.1 by omega]
  have hLHS2 : ∑ᶠ p : ℕ × ℕ × ℕ, ordinaryGermAt b (fun t => layerJetCoefficient C word X.coefficient
          (p.1 + p.2.1) p.2.1 p.2.2 (layerBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ p.1 *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ p.2.1 *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ p.2.2).coeff
              (exponentOfCoordinates m ν) =
      ∑ j ∈ Finset.range (Nb + 1), ∑ ℓ ∈ Finset.range (layerCharge A ν + 1),
        ordinaryGermAt b (fun t => layerJetCoefficient C word X.coefficient (layerCharge A ν) ℓ j
          (layerBoundedArguments C (A.boundedArguments t))) *
        (formalDecay D (A.clockExpression 0) ^ (layerCharge A ν - ℓ) *
          (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
            Ring.inverse (formalClock D (A.clockExpression 0)) ^ j).coeff
              (exponentOfCoordinates m ν) := by
    have hinj : ∀ x ∈ (Finset.range (Nb + 1)) ×ˢ (Finset.range (layerCharge A ν + 1)),
        ∀ y ∈ (Finset.range (Nb + 1)) ×ˢ (Finset.range (layerCharge A ν + 1)),
        (fun q : ℕ × ℕ => (layerCharge A ν - q.2, q.2, q.1)) x =
          (fun q : ℕ × ℕ => (layerCharge A ν - q.2, q.2, q.1)) y → x = y := by
      intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.2.2 hxy.2.1
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ' := Finset.mem_range.mp hℓ
    try dsimp only
    rw [show layerCharge A ν - ℓ + ℓ = layerCharge A ν by omega]
  -- the coefficients of the right side are the germs of the extracted functions
  have hfunEq : ∀ d : ℕ, (fun t : Space n =>
      (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
        (Fin.append (complexify t) 0)) = (fun t : Space n => ∑ᶠ β : Fin (m + 3) → ℕ,
      if (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).Matches m le_rfl ν β then
        smallTaylorCoeff (layerValue X C word (layerChartData A) (layerCharge A ν) d)
          (0, complexify t) β *
          ∏ s, (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).factor s
            (complexify t) ^ β s
      else 0) := by
    intro d
    funext t
    exact lfa_extract_top (layerPresentation X C word (layerChartData A) (layerCharge A ν) d)
      (fun t => lfa_early_band _ t) ν (complexify t)
  have hRHS : ordinaryGermAt b (fun t => layerLeafValue X C word A ν (complexify t)) =
      ∑ j ∈ Finset.range (Nb + 1), ordinaryGermAt b (fun t => ∑ᶠ β : Fin (m + 3) → ℕ,
        if (layerPresentation X C word (layerChartData A) (layerCharge A ν) j).Matches m le_rfl ν β then
          smallTaylorCoeff (layerValue X C word (layerChartData A) (layerCharge A ν) j)
            (0, complexify t) β *
            ∏ s, (layerPresentation X C word (layerChartData A) (layerCharge A ν) j).factor s
              (complexify t) ^ β s
        else 0) := by
    have hcont : Continuous (fun t : Space n => ((0 : Fin (m + 3) → ℂ), complexify t)) :=
      continuous_const.prodMk
        (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
    have hev : ∀ᶠ t in nhds b,
        ((0 : Fin (m + 3) → ℂ), complexify t) ∈ layerRoom (B := B) (layerChartData A) :=
      hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h0)
    have hLeaf : (fun t : Space n => layerLeafValue X C word A ν (complexify t)) =ᶠ[nhds b]
        (fun t : Space n => ∑ d ∈ Finset.range (Nb + 1),
          (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
            (Fin.append (complexify t) 0)) := by
      filter_upwards [hev] with t ht
      have hsub : Function.support (fun d : ℕ =>
          (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
            (Fin.append (complexify t) 0)) ⊆ ↑(Finset.range (Nb + 1)) := by
        intro d hd
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hcon
        exact Function.mem_support.mp hd
          (lfa_extract_vanish X word A ν (layerCharge A ν) d Nb hN (by omega) (complexify t) ht)
      unfold layerLeafValue
      rw [finsum_eq_sum_of_support_subset _ hsub]
    have hanal : ∀ d : ℕ, AnalyticAt ℝ (fun t : Space n =>
        (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
          (Fin.append (complexify t) 0)) b := by
      intro d
      rw [hfunEq d]
      exact lfa_extract_analyticAt (layerPresentation X C word (layerChartData A) (layerCharge A ν) d)
        (lfa_smallAnalytic_of_open (layerPresentation X C word (layerChartData A) (layerCharge A ν) d)
          hΩ h0 (analyticOnNhd_layerValue X C word (layerChartData A) (layerCharge A ν) d))
        hbY ν
    rw [lfa_germ_congr hLeaf, lfa_germ_finset_sum (Finset.range (Nb + 1)) hanal]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hfunEq d]
  rw [hLHS, hLHS2]
  exact (Finset.sum_congr rfl fun j _ =>
    lfa_slice X hC word A ν (layerCharge A ν) j hbY).trans hRHS.symm


end Hilbert16.OneRateLayers
