import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

private theorem flagFirstIndex_le_of_ne_zero {μ : Space m} {l : Fin m} (hμ : μ l ≠ 0) :
    flagFirstIndex μ ≤ l.val := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · exact Nat.find_min' h ⟨l.isLt, hμ⟩
  · exact (h ⟨l.val, ⟨l.isLt, hμ⟩⟩).elim

private theorem flagFirstIndex_ge_of_zero_prefix {μ : Space m} {j : ℕ} (hj : j ≤ m)
    (hμ : ∀ l : Fin m, l.val < j → μ l = 0) : j ≤ flagFirstIndex μ := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · by_contra hnot
    have hlt : Nat.find h < j := Nat.lt_of_not_ge hnot
    obtain ⟨hl, hne⟩ := Nat.find_spec h
    exact hne (hμ ⟨Nat.find h, hl⟩ hlt)
  · exact hj

private theorem detuningCoeff_zero_before_lead
    (X : MixedSeparatedChart G c₀ word A) (l : Fin m)
    (hl : l ≤ mixedLeadNode A) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hmin : (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l :=
    Finset.min_le hmem
  have hdet : mixedLeadNode A < mixedDetuningNode A c₀ := X.detuning_lead
  change (Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0)).min ≤ l at hmin
  cases hlead : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      have hnode : mixedDetuningNode A c₀ = mixedLeadNode A := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      rw [hnode] at hdet
      exact (lt_irrefl _) hdet
  | coe j =>
      have hnode : mixedDetuningNode A c₀ = j := by
        unfold mixedDetuningNode
        rw [hlead]
        rfl
      have hlt : mixedLeadNode A < j := by rw [hnode] at hdet; exact hdet
      change leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) at hmin
      rw [hlead] at hmin
      have hjl : j ≤ l := WithTop.coe_le_coe.mp hmin
      exact (not_lt_of_ge (le_trans hjl hl)) hlt

private theorem mixedLeadClockCoeff (A : PrimitiveFlagMap (.mixed S C) D) :
    clockCoefficients (A.clockExpression 0) (mixedLeadNode A) = mixedLeadCoeff A := by
  unfold mixedLeadCoeff mixedPrimary
  change clockCoefficients (A.clockExpression 0) (mixedLeadNode A) =
    clockCoefficients (.primary (mixed_first_clock_primary A).choose) (mixedLeadNode A)
  exact congrArg (fun e => clockCoefficients e (mixedLeadNode A))
    (mixed_first_clock_primary A).choose_spec

private theorem mixedSepExponent_clock_before (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : t.val < Q) (l : Fin m) (hl : l.val < (mixedLeadNode A).val) :
    mixedSepExponent A c₀ ν Q dec t l = 0 := by
  have hclock : clockCoefficients (A.clockExpression 0) l = 0 := by
    exact X.clock_lead 0 l (by omega)
  have hdet := X.detuningCoeff_zero_before_lead l (by omega)
  have hnode := X.detuning_lead
  have hFi : F.coefficient (mixedLeadNode A) l = 0 := F.triangular _ _ (by omega)
  have hFip : F.coefficient (mixedDetuningNode A c₀) l = 0 :=
    F.triangular _ _ (by omega)
  by_cases hν : ν = 0
  · simp [mixedSepExponent, ht, hν, hFi]
  · simp [mixedSepExponent, ht, hν, hclock, hdet, hFi, hFip]

private theorem mixedSepExponent_clock_at_lead (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : t.val < Q) :
    mixedSepExponent A c₀ ν Q dec t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  have hFi : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 := F.triangular _ _ le_rfl
  have hFip : F.coefficient (mixedDetuningNode A c₀) (mixedLeadNode A) = 0 :=
    F.triangular _ _ (by have := X.detuning_lead; omega)
  have hdet := X.detuningCoeff_zero_before_lead (mixedLeadNode A) le_rfl
  have hclock := mixedLeadClockCoeff A
  by_cases hν : ν = 0
  · simp [mixedSepExponent, ht, hν, hFi]
  · simp [mixedSepExponent, ht, hν, hFi, hFip, hdet, hclock]

private theorem mixedSepExponent_tail_zero (X : MixedSeparatedChart G c₀ word A)
    (ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (ht : Q ≤ t.val) (l : Fin m) (hl : l ≤ mixedLeadNode A) :
    mixedSepExponent A c₀ ν Q dec t l = 0 := by
  classical
  have hFi : F.coefficient (mixedLeadNode A) l = 0 := F.triangular _ _ (by omega)
  have hnode := X.detuning_lead
  have hFip : F.coefficient (mixedDetuningNode A c₀) l = 0 :=
    F.triangular _ _ (by omega)
  have hdet := X.detuningCoeff_zero_before_lead l hl
  unfold mixedSepExponent
  by_cases hQ : t.val < Q
  · omega
  · by_cases hEq : t.val = Q
    · simp [hQ, hEq, hFi]
    · by_cases hL : t.val < Q + 1 + m
      · by_cases hLidx : (mixedLeadNode A).val < t.val - (Q + 1)
        · have hj : mixedLeadNode A < (⟨t.val - (Q + 1), by omega⟩ : Fin m) :=
              Fin.lt_iff_val_lt_val.mpr hLidx
          have hrow := F.triangular (⟨t.val - (Q + 1), by omega⟩ : Fin m) l (by omega)
          simp [hQ, hEq, hL, hLidx, hFi, hrow]
        · simp [hQ, hEq, hL, hLidx, hFi]
      · by_cases hEqH : t.val = Q + 1 + m
        · have hnot₁ : ¬ Q + 1 + m < Q := by omega
          have hnot₂ : ¬ Q + 1 + m = Q := by omega
          have hnot₃ : ¬ Q + 1 + m < Q + 1 + m := by omega
          simp [hEqH, hnot₁, hnot₂, hnot₃, hFip]
        · by_cases hH : t.val < Q + 2 + 2 * m
          · by_cases hHidx : (mixedDetuningNode A c₀).val < t.val - (Q + 2 + m)
            · have hj : mixedLeadNode A < (⟨t.val - (Q + 2 + m), by omega⟩ : Fin m) := by
                  exact lt_trans hnode (Fin.lt_iff_val_lt_val.mpr hHidx)
              have hrow := F.triangular (⟨t.val - (Q + 2 + m), by omega⟩ : Fin m) l (by omega)
              simp [hQ, hEq, hL, hEqH, hH, hHidx, hFi, hFip, hrow]
            · simp [hQ, hEq, hL, hEqH, hH, hHidx, hFi, hFip]
          · simp [hQ, hEq, hL, hEqH, hH, hFi]

private theorem mixedSepExponent_zero_prefix (X : MixedSeparatedChart G c₀ word A)
    (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2))
    (l : Fin m) (hl : l ≤ mixedLeadNode A) :
    mixedSepExponent A c₀ 0 Q dec t l = 0 := by
  by_cases ht : t.val < Q
  · by_cases hli : l.val < (mixedLeadNode A).val
    · exact mixedSepExponent_clock_before X 0 Q dec t ht l hli
    · have hEq : l = mixedLeadNode A := Fin.ext (by omega)
      subst l
      have hFi : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 :=
        F.triangular _ _ le_rfl
      simp [mixedSepExponent, ht, hFi]
  · exact mixedSepExponent_tail_zero X 0 Q dec t (by omega) l hl

private theorem fderiv_line_of_homogeneous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (f : V → ℂ) (y v : V) (hdiff : DifferentiableAt ℂ f y)
    (hline : ∀ z : ℂ, f (y + z • v) = z * f (y + v)) :
    fderiv ℂ f y v = f (y + v) := by
  let I : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
  let L : ℂ →L[ℂ] V := I.smulRight v
  have hlineF : HasFDerivAt (fun z : ℂ => z • v) L 0 := by
    simpa [L] using (hasFDerivAt_id (0 : ℂ)).smul_const v
  have hinput : HasFDerivAt (fun z : ℂ => y + z • v) L 0 := by
    simpa [L, add_comm] using hlineF.const_add y
  have hdiff0 : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using hdiff.hasFDerivAt
  have hcomp := hdiff0.comp 0 hinput
  have hcomp' : HasFDerivAt (fun z : ℂ => f (y + z • v)) ((fderiv ℂ f y).comp L) 0 := by
    simpa [Function.comp_def] using hcomp
  have hknown : HasFDerivAt (fun z : ℂ => z * f (y + v))
      (I.smulRight (f (y + v))) 0 := by
    simpa [smul_eq_mul] using (hasFDerivAt_id (0 : ℂ)).smul_const (f (y + v))
  have hfun : (fun z : ℂ => f (y + z • v)) = (fun z => z * f (y + v)) := by
    funext z
    exact hline z
  have hderiv : (fderiv ℂ f y).comp L =
      I.smulRight (f (y + v)) := by
    calc
      (fderiv ℂ f y).comp L = fderiv ℂ (fun z : ℂ => f (y + z • v)) 0 := hcomp'.fderiv.symm
      _ = fderiv ℂ (fun z : ℂ => z * f (y + v)) 0 := by rw [hfun]
      _ = (1 : ℂ →L[ℂ] ℂ).smulRight (f (y + v)) := hknown.fderiv
  calc
    fderiv ℂ f y v = ((fderiv ℂ f y).comp L) 1 := by simp [L, I]
    _ = (I.smulRight (f (y + v))) 1 := by rw [hderiv]
    _ = f (y + v) := by simp [I]

private theorem mixedSepClockPart_scale
    {E : FlagChartExtension D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) (B : ℚ) (μ : MixedMonomial)
    (u v : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (r : ℂ)
    (h₂ : u.2 = v.2)
    (hfar : ∀ t, Q ≤ t.val → u.1 t = v.1 t)
    (hnear : ∀ t, t.val < Q → u.1 t = r * v.1 t) :
    mixedSepClockPart Y c₀ Q enc B μ u = r * mixedSepClockPart Y c₀ Q enc B μ v := by
  have hθL : mixedSepThetaL Y Q u = mixedSepThetaL Y Q v := by
    unfold mixedSepThetaL
    congr 1
    · apply Finset.sum_congr rfl
      intro l hl
      rw [hfar (⟨Q + 1 + l.val, by omega⟩ : Fin (Q + 2 * m + 2)) (by simp; omega)]
    · rw [hfar (⟨Q, by omega⟩ : Fin (Q + 2 * m + 2)) (by simp), h₂]
  have hθH : mixedSepThetaH Y c₀ Q u = mixedSepThetaH Y c₀ Q v := by
    unfold mixedSepThetaH
    congr 1
    · apply Finset.sum_congr rfl
      intro l hl
      rw [hfar (⟨Q + 2 + m + l.val, by omega⟩ : Fin (Q + 2 * m + 2)) (by simp; omega)]
    · rw [hfar (⟨Q + 1 + m, by omega⟩ : Fin (Q + 2 * m + 2)) (by simp; omega), h₂]
  have hδ : mixedSepDelta Y c₀ Q u = mixedSepDelta Y c₀ Q v := by
    unfold mixedSepDelta
    rw [hfar (⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ : Fin (Q + 2 * m + 2))
      (by simp; omega), hθH, hθL]
  dsimp only [mixedSepClockPart]
  cases henc : enc (B,
      ((μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower).toNat,
      (-((μ.detuningPower : ℤ) - μ.inverseDetuningPower)).toNat) with
  | none => simp
  | some j =>
      dsimp
      rw [hnear ⟨j.val, by omega⟩ j.isLt, hθL, hθH, hδ]
      rw [hfar (⟨Q, by omega⟩ : Fin (Q + 2 * m + 2)) (by simp)]
      ring

private theorem mixedSepChargeValue_clock_scale
    {E : FlagChartExtension D} (Y : MixedChartData A E) (R : MixedComplexRecipe S)
    (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (u v : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) (r : ℂ) (hν0 : ν ≠ 0)
    (h₂ : u.2 = v.2)
    (hfar : ∀ t, Q ≤ t.val → u.1 t = v.1 t)
    (hnear : ∀ t, t.val < Q → u.1 t = r * v.1 t) :
    mixedSepChargeValue Y R c₀ ν Q enc u = r * mixedSepChargeValue Y R c₀ ν Q enc v := by
  classical
  unfold mixedSepChargeValue
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hterm : (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧
      (R.monomial p).clockPower 1 = 0 ∧ (R.monomial p).inversePower 1 = 0
  · by_cases hB : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1
    · simp only [if_pos hterm, if_neg hν0, dif_pos hB]
      rw [h₂, mixedSepClockPart_scale Y c₀ Q enc hB.choose (R.monomial p) u v r h₂ hfar hnear]
      ring
    · simp only [if_pos hterm, if_neg hν0, dif_neg hB]
      rw [h₂]
      simp
  · simp [hterm]

private theorem multiIndexList_single {p : ℕ} (t : Fin p) :
    multiIndexList (Pi.single t (1 : ℕ)) = [t] := by
  induction p with
  | zero => exact Fin.elim0 t
  | succ p ih =>
      cases t using Fin.cases with
      | zero => simp [multiIndexList, List.finRange_succ, Pi.single_apply]
      | succ t =>
          simp only [multiIndexList, List.finRange_succ, List.flatMap_cons, Pi.single_apply]
          have hzero : (0 : Fin (p + 1)) ≠ t.succ := by
            intro h
            exact Fin.succ_ne_zero t h.symm
          have hhead : List.replicate (if (0 : Fin (p + 1)) = t.succ then 1 else 0) 0 = [] := by
            simp [hzero]
          have htail : List.flatMap (fun s : Fin p =>
              List.replicate (if s = t then 1 else 0) s) (List.finRange p) = [t] := by
            simpa [multiIndexList, Pi.single_apply] using ih t
          simp [hzero]
          rw [List.flatMap_map]
          simp only [Fin.succ_inj, ← List.map_replicate]
          rw [← List.map_flatMap]
          rw [htail]
          rfl

private theorem multiIndexList_zero {p : ℕ} :
    multiIndexList (0 : Fin p → ℕ) = [] := by
  simp [multiIndexList, List.flatMap]

private theorem smallTaylorCoeff_zero
    {p n : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) :
    smallTaylorCoeff f y (0 : Fin p → ℕ) = f y := by
  unfold smallTaylorCoeff
  rw [multiIndexList_zero]
  simp [iteratedFDeriv_zero_apply]

private theorem smallTaylorCoeff_single
    {p n : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (t : Fin p) :
    smallTaylorCoeff f y (Pi.single t (1 : ℕ)) =
      fderiv ℂ f y (Pi.single t (1 : ℂ), (0 : ComplexSpace n)) := by
  rw [smallTaylorCoeff, multiIndexList_single]
  have hprod : (∏ x : Fin p, (((Pi.single t (1 : ℕ) : Fin p → ℕ) x).factorial : ℂ)) = 1 := by
    rw [Finset.prod_eq_single t]
    · simp
    · intro x hx hxt
      simp [Pi.single_apply, hxt]
    · simp
  have hget : ∀ r : Fin 1, ([t] : List (Fin p)).get r = t := by
    intro r
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst r
    rfl
  change (iteratedFDeriv ℂ 1 f y
    (fun r : Fin 1 => (Pi.single (([t] : List (Fin p)).get r) 1, (0 : ComplexSpace n))) / _) = _
  rw [iteratedFDeriv_one_apply]
  simp [hprod, hget]

private theorem flagShiftFrom_split_lead {E : FlagChartExtension D} (i : Fin m)
    (μ : Space m) (c : ℝ) (x : ComplexSpace (n + k))
    (hbelow : ∀ l : Fin m, l.val < i.val → μ l = 0) (hlead : μ i = c) :
    Complex.exp (-((c : ℂ) * flagScales E x i)) * flagShiftFrom E (i.val + 1) μ x =
      flagShiftFrom E 0 μ x := by
  have hsum :
      (∑ l : Fin m, (μ l : ℂ) * flagScales E x l) =
        (c : ℂ) * flagScales E x i +
          ∑ l : Fin m, if i.val + 1 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 := by
    calc
      (∑ l : Fin m, (μ l : ℂ) * flagScales E x l) =
          ∑ l : Fin m,
            ((if l = i then (c : ℂ) * flagScales E x i else 0) +
              if i.val + 1 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0) := by
        apply Finset.sum_congr rfl
        intro l hl
        by_cases hlt : l.val < i.val
        · have hμ := hbelow l hlt
          have hne : l ≠ i := by intro h; subst l; omega
          simp [hμ, hne, hlt]
        · by_cases heq : l = i
          · subst l
            simp [hlead]
          · have hgt : i.val < l.val := by omega
            simp [heq, hgt]
      _ = (∑ l : Fin m, if l = i then (c : ℂ) * flagScales E x i else 0) +
            ∑ l : Fin m, if i.val + 1 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 :=
          Finset.sum_add_distrib
      _ = _ := by simp
  have hsum0 :
      (∑ l : Fin m, if 0 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0) =
        (c : ℂ) * flagScales E x i +
          ∑ l : Fin m, if i.val + 1 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 := by
    simpa using hsum
  unfold flagShiftFrom
  rw [hsum0]
  rw [← Complex.exp_add]
  congr 1 <;> ring

/- Proof sketch. As `MixedComparableChart.lead_child_extract` (Pending/MixedLeadChild.lean): at band `i + 1` exactly the clock
slots are early; matching forces one clock slot; the value is linear in them, so the extraction times `exp (-c Z_i)` is the value
at the actual arguments. -/
theorem lead_child : ∀ (c : ℝ) (hν : 0 ≤ mixedLeadCharge A
      (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)))
    (hm : (mixedLeadNode A).val + 1 ≤ m) (x : ComplexSpace (n + k)),
    x ∈ (X.baseRooms.presentation _ hν).extractDomain ((mixedLeadNode A).val + 1) →
    Complex.exp (-(c : ℂ) * flagScales X.baseExtension x (mixedLeadNode A)) *
        (X.baseRooms.presentation _ hν).extract _ hm
          (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)) x =
      (X.baseRooms.presentation _ hν).chargePart x := by
  intro c hν hm x hx
  classical
  let i := mixedLeadNode A
  let j := i.val + 1
  let α : Space j := Fin.snoc (0 : Space i.val) c
  let ν := mixedLeadCharge A α
  let Q := X.baseRooms.size ν
  let P := X.baseRooms.presentation ν hν
  have hν_eq : ν = c / mixedLeadCoeff A := by
    have hlast : (⟨i.val, by dsimp [j]; omega⟩ : Fin j) = Fin.last i.val := by
      apply Fin.ext
      rfl
    simp [ν, α, j, mixedLeadCharge, i, hlast, Fin.snoc_last]
  change Complex.exp (-(c : ℂ) * flagScales X.baseExtension x i) *
      P.extract j hm α x = P.value (P.pointAt 0 x)
  by_cases hν0 : ν = 0
  · have hc : c = 0 := by
      have hdiv : c / mixedLeadCoeff A = 0 := by simpa [hν_eq] using hν0
      rcases (div_eq_zero_iff).mp hdiv with hzero | hbad
      · exact hzero
      · exact (ne_of_gt (mixedLeadCoeff_pos A) hbad).elim
    subst c
    subst ν
    have hα0 : α = 0 := by
      funext l
      simp [α, j, Fin.snoc]
    have hnoEarly : ∀ t : Fin P.count, ¬ P.Early j t := by
      intro t
      apply not_lt_of_ge
      apply flagFirstIndex_ge_of_zero_prefix hm
      intro l hl
      have hli : l ≤ i := by dsimp [j, i] at hl ⊢; omega
      have hcoord : P.exponent t l = 0 := by
        simpa [P, MixedSepChargeRooms.presentation, hν0] using
          (mixedSepExponent_zero_prefix X Q (X.baseRooms.dec (mixedLeadCharge A α)) t l hli)
      exact hcoord
    have hpoint : P.pointAt j x = P.pointAt 0 x := by
      apply Prod.ext
      · funext t
        simp only [FlagPresentation.pointAt]
        rw [if_neg (hnoEarly t)]
        simp [FlagPresentation.Early]
      · rfl
    have hmatch0 : {β : Fin P.count → ℕ | P.Matches j hm α β} = {0} := by
      ext β
      constructor
      · intro hβ
        have hzero : ∀ t, β t = 0 := fun t => hβ.1 t (hnoEarly t)
        have : β = 0 := funext hzero
        simp [this]
      · intro hβ
        have hβ0 : β = 0 := Set.mem_singleton_iff.mp hβ
        subst β
        constructor
        · intro t ht
          simp
        · intro l
          simp [hα0]
    have hfin := P.matches_finite j hm α
    have hfinset : hfin.toFinset = {0} := by
      ext β
      simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
      rw [hmatch0]
      simp
    rw [P.extract_eq_sum j hm α hfin x, hfinset]
    simp [smallTaylorCoeff_zero, hpoint]
  · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
    have hc : c = ν * mixedLeadCoeff A := by
      calc
        c = (c / mixedLeadCoeff A) * mixedLeadCoeff A := by
          field_simp [ne_of_gt (mixedLeadCoeff_pos A)]
        _ = ν * mixedLeadCoeff A := by rw [← hν_eq]
    let l₀ : Fin j := ⟨i.val, by dsimp [j]; omega⟩
    have hαi : α l₀ = c := by
      have hl₀ : l₀ = Fin.last i.val := Fin.ext rfl
      rw [hl₀]
      exact Fin.snoc_last _ _
    have hclockAt : ∀ t : Fin P.count, t.val < Q → P.exponent t i = ν * mixedLeadCoeff A := by
      intro t ht
      change mixedSepExponent A c₀ ν Q (X.baseRooms.dec ν) t i = _
      exact mixedSepExponent_clock_at_lead X ν Q (X.baseRooms.dec ν) t ht
    have hclockBefore : ∀ t : Fin P.count, t.val < Q → ∀ l : Fin m,
        l.val < i.val → P.exponent t l = 0 := by
      intro t ht l hl
      change mixedSepExponent A c₀ ν Q (X.baseRooms.dec ν) t l = 0
      exact mixedSepExponent_clock_before X ν Q (X.baseRooms.dec ν) t ht l hl
    have htail : ∀ t : Fin P.count, Q ≤ t.val → ∀ l : Fin m,
        l ≤ i → P.exponent t l = 0 := by
      intro t ht l hl
      change mixedSepExponent A c₀ ν Q (X.baseRooms.dec ν) t l = 0
      exact mixedSepExponent_tail_zero X ν Q (X.baseRooms.dec ν) t ht l (by simpa [i] using hl)
    have hearly : ∀ t : Fin P.count, t.val < Q → P.Early j t := by
      intro t ht
      apply Nat.lt_succ_of_le
      apply flagFirstIndex_le_of_ne_zero
      rw [hclockAt t ht]
      exact mul_ne_zero hνpos.ne' (ne_of_gt (mixedLeadCoeff_pos A))
    have hnotEarly : ∀ t : Fin P.count, Q ≤ t.val → ¬ P.Early j t := by
      intro t ht
      apply not_lt_of_ge
      apply flagFirstIndex_ge_of_zero_prefix hm
      intro l hl
      have hli : l ≤ i := by dsimp [j, i] at hl ⊢; omega
      exact htail t ht l hli
    have hQle : Q ≤ P.count := by
      change X.baseRooms.size ν ≤ (X.baseRooms.presentation ν hν).count
      change X.baseRooms.size ν ≤ X.baseRooms.size ν + 2 * m + 2
      omega
    let embed : Fin Q → Fin P.count := fun t => ⟨t.val, lt_of_lt_of_le t.isLt hQle⟩
    let onehot : Fin Q → (Fin P.count → ℕ) := fun t => Pi.single (embed t) 1
    have hmatches : ∀ β : Fin P.count → ℕ,
        P.Matches j hm α β ↔ ∃ t : Fin Q, β = onehot t := by
      intro β
      constructor
      · intro hβ
        have hβfar : ∀ s : Fin P.count, Q ≤ s.val → β s = 0 := by
          intro s hs
          exact hβ.1 s (hnotEarly s hs)
        have hcoord := hβ.2 l₀
        have hcoord' :
            (∑ s : Fin P.count, (β s : ℝ) * P.exponent s i) = c := by
          simpa [l₀, hαi] using hcoord
        have hsumFactor :
            (∑ s : Fin P.count, (β s : ℝ)) * (ν * mixedLeadCoeff A) = c := by
          calc
            (∑ s : Fin P.count, (β s : ℝ)) * (ν * mixedLeadCoeff A) =
                ∑ s : Fin P.count, (β s : ℝ) * (ν * mixedLeadCoeff A) := Finset.sum_mul ..
            _ = ∑ s : Fin P.count, (β s : ℝ) * P.exponent s i := by
              apply Finset.sum_congr rfl
              intro s hs
              by_cases hsQ : s.val < Q
              · rw [hclockAt s hsQ]
              · have hzero : β s = 0 := hβfar s (Nat.le_of_not_gt hsQ)
                simp [hzero]
            _ = c := hcoord'
        have hfac : ν * mixedLeadCoeff A ≠ 0 :=
          mul_ne_zero hνpos.ne' (ne_of_gt (mixedLeadCoeff_pos A))
        have hsumReal : (∑ s : Fin P.count, (β s : ℝ)) = 1 := by
          apply mul_right_cancel₀ hfac
          calc
            (∑ s : Fin P.count, (β s : ℝ)) * (ν * mixedLeadCoeff A) = c := hsumFactor
            _ = 1 * (ν * mixedLeadCoeff A) := by rw [hc]; ring
        have hsumNat : (∑ s : Fin P.count, β s) = 1 := by exact_mod_cast hsumReal
        have hexists : ∃ t : Fin P.count, β t ≠ 0 := by
          by_contra h
          push_neg at h
          have hz : (∑ s : Fin P.count, β s) = 0 := by simp [h]
          omega
        obtain ⟨t, htβ⟩ := hexists
        have htQ : t.val < Q := by
          by_contra hnot
          have hzero : β t = 0 := hβfar t (Nat.le_of_not_gt hnot)
          exact htβ hzero
        have hβle : ∀ s : Fin P.count, β s ≤ 1 := by
          intro s
          have hle := Finset.single_le_sum (s := Finset.univ)
            (f := β) (fun u hu => Nat.zero_le (β u)) (Finset.mem_univ s)
          simpa [hsumNat] using hle
        have htβone : β t = 1 := by have := hβle t; omega
        have hβother : ∀ s : Fin P.count, s ≠ t → β s = 0 := by
          intro s hst
          have hsumErase : (∑ u ∈ Finset.univ.erase t, β u) = 0 := by
            have h := Finset.sum_erase_add Finset.univ β (Finset.mem_univ t)
            rw [hsumNat, htβone] at h
            omega
          have hmem : s ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩
          have hle := Finset.single_le_sum (s := Finset.univ.erase t)
            (f := β) (fun u hu => Nat.zero_le (β u)) hmem
          rw [hsumErase] at hle
          exact Nat.eq_zero_of_le_zero hle
        have hβeq : β = Pi.single t 1 := by
          funext s
          by_cases hst : s = t
          · subst s
            simp [htβone]
          · rw [hβother s hst]
            simp [Pi.single_apply, hst]
        let u : Fin Q := ⟨t.val, htQ⟩
        have hEmbed : embed u = t := Fin.ext rfl
        exact ⟨u, by simpa [onehot, hEmbed] using hβeq⟩
      · rintro ⟨t, rfl⟩
        constructor
        · intro s hs
          by_cases hsQ : s.val < Q
          · exact (hs (hearly s hsQ)).elim
          · have hne : s ≠ embed t := by
              intro h
              have hval := congrArg Fin.val h
              simp [embed] at hval
              omega
            simp [onehot, Pi.single_apply, hne]
        · intro l
          let v : Fin m := ⟨l.val, by omega⟩
          have hcoord : P.exponent (embed t) v = α l := by
            by_cases hli : l.val < i.val
            · have hzero := hclockBefore (embed t) (by simpa [embed] using t.isLt) v hli
              have hαzero : α l = 0 := by simp [α, Fin.snoc, hli]
              simpa [v, hαzero] using hzero
            · by_cases hlast : l.val = i.val
              · have hl : l = l₀ := Fin.ext (by dsimp [l₀]; omega)
                subst l
                have hval := hclockAt (embed t) (by simpa [embed] using t.isLt)
                simpa [hαi, hc] using hval
              · have : i.val < l.val := by omega
                have : l.val < j := l.isLt
                omega
          have hsumSingle :
              (∑ s : Fin P.count, (onehot t s : ℝ) * P.exponent s v) = P.exponent (embed t) v := by
            simp [onehot, Pi.single_apply]
          rw [hsumSingle, hcoord]
    have hfin := P.matches_finite j hm α
    have hinj : Function.Injective onehot := by
      intro s t hst
      have hval : embed s = embed t := by
        have h := congrFun hst (embed s)
        simpa [onehot, Pi.single_apply] using h
      apply Fin.ext
      have hv := congrArg Fin.val hval
      simpa [embed] using hv
    have hfinset : hfin.toFinset = Finset.univ.image onehot := by
      ext β
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hβ
        obtain ⟨t, ht⟩ := (hmatches β).mp hβ
        exact ⟨t, ht.symm⟩
      · rintro ⟨t, rfl⟩
        exact (hmatches (onehot t)).mpr ⟨t, rfl⟩
    let y₀ := P.pointAt j x
    let r : ℂ := Complex.exp (-(c : ℂ) * flagScales X.baseExtension x i)
    have hcount : P.count = Q + 2 * m + 2 := rfl
    let w : (Fin P.count → ℂ) × ComplexSpace n :=
      (fun t => if t.val < Q then P.shifted j t x else 0, 0)
    have harg : ∀ t : Fin P.count, t.val < Q → P.argument t x = r * P.shifted j t x := by
      intro t ht
      have hbelow : ∀ l : Fin m, l.val < i.val → P.exponent t l = 0 := hclockBefore t ht
      have hlead : P.exponent t i = c := by rw [hclockAt t ht, hc]
      have hsplit := flagShiftFrom_split_lead (E := X.baseExtension) i (P.exponent t) c x hbelow hlead
      unfold r
      unfold FlagPresentation.argument FlagPresentation.shifted
      calc
        flagShiftFrom X.baseExtension 0 (P.exponent t) x *
            P.factor t (complexOrdinaryPart x) =
            (Complex.exp (-(c : ℂ) * flagScales X.baseExtension x i) *
              flagShiftFrom X.baseExtension j (P.exponent t) x) *
              P.factor t (complexOrdinaryPart x) := by
          simpa [j] using congrArg (fun z : ℂ => z * P.factor t (complexOrdinaryPart x)) hsplit.symm
        _ = Complex.exp (-(c : ℂ) * flagScales X.baseExtension x i) *
              (flagShiftFrom X.baseExtension j (P.exponent t) x *
                P.factor t (complexOrdinaryPart x)) := by ring
    have hactual : P.pointAt 0 x = y₀ + r • w := by
      apply Prod.ext
      · funext t
        by_cases ht : t.val < Q
        · have he := hearly t ht
          have hzero : ¬ P.Early 0 t := by simp [FlagPresentation.Early]
          have hy₀ : y₀.1 t = 0 := by
            simp [y₀, FlagPresentation.pointAt, he]
          change (if P.Early 0 t then 0 else P.argument t x) =
            y₀.1 t + r * (if t.val < Q then P.shifted j t x else 0)
          rw [if_neg hzero, hy₀, if_pos ht]
          rw [harg t ht]
          simp
        · have hl := hnotEarly t (Nat.le_of_not_gt ht)
          have hzero : ¬ P.Early 0 t := by simp [FlagPresentation.Early]
          have hy₀ : y₀.1 t = P.argument t x := by
            simp [y₀, FlagPresentation.pointAt, hl]
          change (if P.Early 0 t then 0 else P.argument t x) =
            y₀.1 t + r * (if t.val < Q then P.shifted j t x else 0)
          rw [if_neg hzero, hy₀, if_neg ht]
          simp
      · change (P.pointAt 0 x).2 = y₀.2 + r • (0 : ComplexSpace n)
        simp [y₀, FlagPresentation.pointAt]
    have hscale : ∀ z : ℂ, P.value (y₀ + z • w) = z * P.value (y₀ + (1 : ℂ) • w) := by
      intro z
      change mixedSepChargeValue X.baseData
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q
        (X.baseRooms.enc ν) (y₀ + z • w) =
        z * mixedSepChargeValue X.baseData
          (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q
          (X.baseRooms.enc ν) (y₀ + (1 : ℂ) • w)
      apply mixedSepChargeValue_clock_scale X.baseData
        (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S c₀)) c₀ ν Q
        (X.baseRooms.enc ν) (y₀ + z • w) (y₀ + (1 : ℂ) • w) z hν0
      · change y₀.2 + z • (0 : ComplexSpace n) = y₀.2 + (1 : ℂ) • (0 : ComplexSpace n)
        simp
      · intro t ht
        change y₀.1 t + z * (if t.val < Q then P.shifted j t x else 0) =
          y₀.1 t + (1 : ℂ) * (if t.val < Q then P.shifted j t x else 0)
        simp [not_lt_of_ge ht]
      · intro t ht
        let s : Fin P.count := Fin.cast hcount.symm t
        have hs : s.val < Q := by simpa [s] using ht
        have he := hearly s hs
        have hy₀ : y₀.1 s = 0 := by
          simp [y₀, FlagPresentation.pointAt, he]
        change y₀.1 s + z * (if s.val < Q then P.shifted j s x else 0) =
          z * (y₀.1 s + (1 : ℂ) * (if s.val < Q then P.shifted j s x else 0))
        rw [if_pos hs, hy₀]
        ring
    have hyroom : y₀ ∈ P.room := hx.2
    have hdiff : DifferentiableAt ℂ P.value y₀ := (P.analytic y₀ hyroom).differentiableAt
    have hw : w = ∑ t : Fin Q, P.shifted j (embed t) x •
        ((Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) := by
      apply Prod.ext
      · funext s
        have hproj :
            (∑ t : Fin Q, P.shifted j (embed t) x •
              ((Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n))).1 s =
              ∑ t : Fin Q, P.shifted j (embed t) x *
                (Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ) s := by
          simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hproj]
        by_cases hs : s.val < Q
        · let t : Fin Q := ⟨s.val, hs⟩
          have het : embed t = s := Fin.ext rfl
          rw [Finset.sum_eq_single t]
          · simp [w, t, het, hs]
          · intro u hu hut
            have hne : embed u ≠ s := by
              intro he
              apply hut
              apply Fin.ext
              have hval := congrArg Fin.val he
              simpa [embed] using hval
            simp [Pi.single_eq_of_ne' hne]
          · simp
        · have hne : ∀ t : Fin Q, embed t ≠ s := by
            intro t ht
            have hv := congrArg Fin.val ht
            simp [embed] at hv
            omega
          have hzero : ∀ t : Fin Q,
              P.shifted j (embed t) x * (Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ) s = 0 := by
            intro t
            rw [Pi.single_eq_of_ne' (hne t)]
            simp
          rw [Finset.sum_eq_zero (fun t ht => hzero t)]
          simp [w, hs]
      · dsimp [w]
        simp only [Prod.snd_sum, Prod.smul_snd]
        simp
    have hderivsum :
        (fderiv ℂ P.value y₀) w =
          ∑ t : Fin Q, P.shifted j (embed t) x *
            fderiv ℂ P.value y₀
              ((Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) := by
      rw [hw, map_sum]
      simp_rw [map_smul, smul_eq_mul]
    have hsingleProd (t : Fin Q) :
        (∏ s : Fin P.count, P.shifted j s x ^ onehot t s) = P.shifted j (embed t) x := by
      simp [onehot, Pi.single_apply]
    have hextract :
        P.extract j hm α x = (fderiv ℂ P.value y₀) w := by
      rw [P.extract_eq_sum j hm α hfin x, hfinset, Finset.sum_image hinj.injOn]
      calc
        (∑ t : Fin Q,
            smallTaylorCoeff P.value (P.pointAt j x) (onehot t) *
              ∏ s : Fin P.count, P.shifted j s x ^ onehot t s) =
          ∑ t : Fin Q,
            (fderiv ℂ P.value y₀
              ((Pi.single (embed t) (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n))) *
              P.shifted j (embed t) x := by
                apply Finset.sum_congr rfl
                intro t ht
                rw [smallTaylorCoeff_single, hsingleProd]
        _ = (fderiv ℂ P.value y₀) w := by
              rw [hderivsum]
              apply Finset.sum_congr rfl
              intro t ht
              ring
    have hline : ∀ z : ℂ, P.value (y₀ + z • w) = z * P.value (y₀ + w) := by
      intro z
      simpa only [one_smul] using hscale z
    have hdiffline := fderiv_line_of_homogeneous P.value y₀ w hdiff hline
    calc
      r * P.extract j hm α x = r * (fderiv ℂ P.value y₀) w := by rw [hextract]
      _ = r * P.value (y₀ + w) := by rw [hdiffline]
      _ = P.value (y₀ + r • w) := by simpa only [one_smul] using (hscale r).symm
      _ = P.value (P.pointAt 0 x) := by rw [hactual]

end MixedSeparatedChart

end Hilbert16.MixedLayers
