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
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.MixedTaylorBound
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Children of the leading band of a comparable mixed jet
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

section LeadChildHelpers

/-- A nonzero entry at index `i` makes the first nonzero index at most `i`. -/
private lemma flagFirstIndex_le_of_ne_zero' {ν : Space m} {i : Fin m} (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex]
    exact dif_pos hex
  rw [hfind]
  exact Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩

/-- If all entries below `j ≤ m` vanish, the first nonzero index is not below `j`. -/
private lemma not_flagFirstIndex_lt_of_zero' {ν : Space m} {j : ℕ} (hj : j ≤ m)
    (h : ∀ l : Fin m, l.val < j → ν l = 0) : ¬ flagFirstIndex ν < j := by
  classical
  intro hlt
  unfold flagFirstIndex at hlt
  split_ifs at hlt with hex
  · obtain ⟨hl, hne⟩ := Nat.find_spec hex
    exact hne (h ⟨Nat.find hex, hl⟩ hlt)
  · omega

private lemma lead_coeff_eq_zero' {A : PrimitiveFlagMap (.mixed S C) D} {l : Fin m}
    (hl : l.val < (mixedLeadNode A).val) : (mixedPrimary A).coefficient l = 0 :=
  (mixedPrimary A).positive_leading.choose_spec.2 l (Fin.lt_iff_val_lt_val.mpr hl)

private lemma triangular_lead' {A : PrimitiveFlagMap (.mixed S C) D} {l : Fin m}
    (hl : l.val ≤ (mixedLeadNode A).val) : F.coefficient (mixedLeadNode A) l = 0 :=
  F.triangular _ _ (Fin.le_iff_val_le_val.mpr hl)

private lemma ratioUsed_gt' {A : PrimitiveFlagMap (.mixed S C) D} {u : Fin m}
    (hu : MixedRatioUsed A u) : (mixedLeadNode A).val < u.val := by
  obtain ⟨hne, hcoef⟩ := hu
  by_contra h
  rcases Nat.lt_or_eq_of_le (not_lt.mp h) with hlt | heq
  · exact hcoef (lead_coeff_eq_zero' hlt)
  · exact hne (Fin.ext heq)

private lemma exponent_Q_eq' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val ≤ P) :
    mixedExponent A ν P t = if ν = 0 then F.coefficient (mixedLeadNode A) else
      ν • (mixedPrimary A).coefficient - (t.val : ℝ) • F.coefficient (mixedLeadNode A) := by
  unfold mixedExponent
  rw [if_pos ht]

private lemma exponent_h0_eq' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val = P + 1) :
    mixedExponent A ν P t = F.coefficient (mixedLeadNode A) := by
  unfold mixedExponent
  rw [if_neg (show ¬ t.val ≤ P by omega), if_pos ht]

private lemma exponent_used_eq' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : P + 2 ≤ t.val)
    (hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩) :
    mixedExponent A ν P t = F.coefficient (mixedLeadNode A) -
      F.coefficient ⟨t.val - (P + 2), by omega⟩ := by
  unfold mixedExponent
  rw [if_neg (show ¬ t.val ≤ P by omega), if_neg (show ¬ t.val = P + 1 by omega), dif_pos ht,
    if_pos hu]

private lemma exponent_unused_eq' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : P + 2 ≤ t.val)
    (hu : ¬ MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩) :
    mixedExponent A ν P t = if ν = 0 then F.coefficient (mixedLeadNode A) else
      ν • (mixedPrimary A).coefficient := by
  unfold mixedExponent
  rw [if_neg (show ¬ t.val ≤ P by omega), if_neg (show ¬ t.val = P + 1 by omega), dif_pos ht,
    if_neg hu]

/-- Every exponent vanishes below the leading node. -/
private lemma exponent_below_lead' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) {l : Fin m} (hl : l.val < (mixedLeadNode A).val) :
    mixedExponent A ν P t l = 0 := by
  have hF : F.coefficient (mixedLeadNode A) l = 0 := triangular_lead' hl.le
  have hP : (mixedPrimary A).coefficient l = 0 := lead_coeff_eq_zero' hl
  by_cases h1 : t.val ≤ P
  · rw [exponent_Q_eq' ν P t h1]
    split_ifs <;> simp [hF, hP]
  by_cases h2 : t.val = P + 1
  · rw [exponent_h0_eq' ν P t h2, hF]
  by_cases h3 : P + 2 ≤ t.val
  · by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
    · rw [exponent_used_eq' ν P t h3 hu]
      have hgt := ratioUsed_gt' hu
      have hF' : F.coefficient ⟨t.val - (P + 2), by omega⟩ l = 0 :=
        triangular_lead' (A := A) (l := l) (by simp only [Fin.val_mk] at hgt ⊢; omega) |>.trans
          (by rfl) |> fun _ => by
            exact F.triangular _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_mk] at hgt ⊢; omega))
      simp [Pi.sub_apply, hF, hF']
    · rw [exponent_unused_eq' ν P t h3 hu]
      split_ifs <;> simp [hF, hP]
  · exfalso
    omega

private lemma exponent_h0_upto_lead' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val = P + 1) {l : Fin m}
    (hl : l.val ≤ (mixedLeadNode A).val) : mixedExponent A ν P t l = 0 := by
  rw [exponent_h0_eq' ν P t ht]
  exact triangular_lead' hl

private lemma exponent_used_upto_lead' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : P + 2 ≤ t.val)
    (hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩) {l : Fin m}
    (hl : l.val ≤ (mixedLeadNode A).val) : mixedExponent A ν P t l = 0 := by
  rw [exponent_used_eq' ν P t ht hu, Pi.sub_apply, triangular_lead' hl]
  have hgt := ratioUsed_gt' hu
  have hu' : F.coefficient ⟨t.val - (P + 2), by omega⟩ l = 0 :=
    F.triangular _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_mk] at hgt ⊢; omega))
  rw [hu', sub_zero]

/-- Exponent of a clock slot at the leading node. -/
private lemma exponent_lead_Q' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (hν : ν ≠ 0) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val ≤ P) :
    mixedExponent A ν P t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  have hF : F.coefficient (mixedLeadNode A) (mixedLeadNode A) = 0 :=
    triangular_lead' (le_refl _)
  rw [exponent_Q_eq' ν P t ht, if_neg hν]
  simp [hF, mixedLeadCoeff]

/-- Exponent of an unused ratio slot at the leading node. -/
private lemma exponent_lead_unused' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (hν : ν ≠ 0)
    (P : ℕ) (t : Fin (P + m + 2)) (ht : P + 2 ≤ t.val)
    (hu : ¬ MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩) :
    mixedExponent A ν P t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  rw [exponent_unused_eq' ν P t ht hu, if_neg hν]
  simp [mixedLeadCoeff]

/-- At charge zero all exponents vanish up to the leading node. -/
private lemma exponent_zero_upto_lead_nu_zero' {A : PrimitiveFlagMap (.mixed S C) D} (P : ℕ)
    (t : Fin (P + m + 2)) {l : Fin m} (hl : l.val ≤ (mixedLeadNode A).val) :
    mixedExponent A 0 P t l = 0 := by
  by_cases h1 : t.val ≤ P
  · rw [exponent_Q_eq' 0 P t h1, if_pos rfl]
    exact triangular_lead' hl
  by_cases h2 : t.val = P + 1
  · exact exponent_h0_upto_lead' 0 P t h2 hl
  by_cases h3 : P + 2 ≤ t.val
  · by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
    · exact exponent_used_upto_lead' 0 P t h3 hu hl
    · rw [exponent_unused_eq' 0 P t h3 hu, if_pos rfl]
      exact triangular_lead' hl
  · exfalso
    omega

/-- Slots that are not clock slots and not unused ratio slots are not early. -/
private lemma not_early_h0' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val = P + 1) :
    ¬ flagFirstIndex (mixedExponent A ν P t) < (mixedLeadNode A).val + 1 :=
  not_flagFirstIndex_lt_of_zero' (Nat.succ_le_of_lt (mixedLeadNode A).isLt)
    (fun l hl => exponent_h0_upto_lead' ν P t ht (by omega))

private lemma not_early_used' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : P + 2 ≤ t.val)
    (hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩) :
    ¬ flagFirstIndex (mixedExponent A ν P t) < (mixedLeadNode A).val + 1 :=
  not_flagFirstIndex_lt_of_zero' (Nat.succ_le_of_lt (mixedLeadNode A).isLt)
    (fun l hl => exponent_used_upto_lead' ν P t ht hu (by omega))

private lemma not_early_nu_zero' {A : PrimitiveFlagMap (.mixed S C) D} (P : ℕ)
    (t : Fin (P + m + 2)) :
    ¬ flagFirstIndex (mixedExponent A 0 P t) < (mixedLeadNode A).val + 1 :=
  not_flagFirstIndex_lt_of_zero' (Nat.succ_le_of_lt (mixedLeadNode A).isLt)
    (fun l hl => exponent_zero_upto_lead_nu_zero' P t (by omega))

/-- A clock slot is early for a nonzero charge. -/
private lemma early_of_Q' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (hν : ν ≠ 0) (P : ℕ)
    (t : Fin (P + m + 2)) (ht : t.val ≤ P) :
    flagFirstIndex (mixedExponent A ν P t) < (mixedLeadNode A).val + 1 := by
  have hne : mixedExponent A ν P t (mixedLeadNode A) ≠ 0 := by
    rw [exponent_lead_Q' ν hν P t ht]
    exact mul_ne_zero hν (ne_of_gt (mixedLeadCoeff_pos A))
  have hle := flagFirstIndex_le_of_ne_zero' (ν := mixedExponent A ν P t)
    (i := mixedLeadNode A) hne
  exact Nat.lt_succ_of_le hle

/-- An early slot for a nonzero charge has exponent `ν A_L` at the leading node. -/
private lemma early_exponent_lead' {A : PrimitiveFlagMap (.mixed S C) D} (ν : ℝ) (hν : ν ≠ 0)
    (P : ℕ) (t : Fin (P + m + 2))
    (hE : flagFirstIndex (mixedExponent A ν P t) < (mixedLeadNode A).val + 1) :
    mixedExponent A ν P t (mixedLeadNode A) = ν * mixedLeadCoeff A := by
  by_cases h1 : t.val ≤ P
  · exact exponent_lead_Q' ν hν P t h1
  by_cases h2 : t.val = P + 1
  · exact absurd hE (not_early_h0' ν P t h2)
  have h3 : P + 2 ≤ t.val := by omega
  by_cases hu : MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩
  · exact absurd hE (not_early_used' ν P t h3 hu)
  · exact exponent_lead_unused' ν hν P t h3 hu

/-- A nonzero ratio coefficient means the corresponding ratio slot is used. -/
private lemma mixedRatioCoeff_ne_zero_used {A : PrimitiveFlagMap (.mixed S C) D} {l : Fin m}
    (hl : mixedRatioCoeff A l ≠ 0) : MixedRatioUsed A l := by
  unfold mixedRatioCoeff at hl
  by_cases hli : l = mixedLeadNode A
  · simp [hli] at hl
  · refine ⟨hli, ?_⟩
    intro h0
    apply hl
    simp [hli, h0]

/-- The relative correction `Θ` does not change along a direction supported on early slots. -/
private lemma mixedTheta_smul_eq' {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (P : ℕ) (y0 v : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (s : ℂ)
    (hv2 : v.2 = 0) (hv1 : v.1 ⟨P + 1, by omega⟩ = 0)
    (hvR : ∀ l : Fin m, mixedRatioCoeff A l ≠ 0 → v.1 ⟨P + 2 + l.val, by omega⟩ = 0) :
    mixedTheta Y P (y0 + s • v) = mixedTheta Y P y0 := by
  unfold mixedTheta
  have h2 : (y0 + s • v).2 = y0.2 := by simp [hv2]
  rw [h2]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    by_cases hc : mixedRatioCoeff A l = 0
    · simp [hc]
    · simp [Prod.fst_add, Prod.smul_fst, hvR l hc]
  · simp [Prod.fst_add, Prod.smul_fst, hv1]

private lemma mixedClockPart_smul' {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ν : ℝ) (hν : ν ≠ 0) (P : ℕ) (μ : MixedMonomial)
    (y0 v : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (s : ℂ)
    (h0 : ∀ t : Fin (P + m + 2), t.val ≤ P → y0.1 t = 0)
    (hv2 : v.2 = 0) (hv1 : v.1 ⟨P + 1, by omega⟩ = 0)
    (hvR : ∀ l : Fin m, mixedRatioCoeff A l ≠ 0 → v.1 ⟨P + 2 + l.val, by omega⟩ = 0) :
    mixedClockPart Y ν P μ (y0 + s • v) = s * mixedClockPart Y ν P μ (y0 + v) := by
  have hT1 := mixedTheta_smul_eq' Y P y0 v s hv2 hv1 hvR
  have hT2 : mixedTheta Y P (y0 + v) = mixedTheta Y P y0 := by
    simpa using mixedTheta_smul_eq' Y P y0 v 1 hv2 hv1 hvR
  have hA : ∀ (k : ℕ) (hk : k ≤ P) (hkl : k < P + m + 2),
      (y0 + s • v).1 ⟨k, hkl⟩ = s * v.1 ⟨k, hkl⟩ := by
    intro k hk hkl
    simp [Prod.fst_add, Prod.smul_fst, h0 ⟨k, hkl⟩ hk]
  have hB : ∀ (k : ℕ) (hk : k ≤ P) (hkl : k < P + m + 2),
      (y0 + v).1 ⟨k, hkl⟩ = v.1 ⟨k, hkl⟩ := by
    intro k hk hkl
    simp [Prod.fst_add, h0 ⟨k, hkl⟩ hk]
  have hC : (y0 + s • v).1 ⟨P + 1, by omega⟩ = (y0 + v).1 ⟨P + 1, by omega⟩ := by
    simp [Prod.fst_add, Prod.smul_fst, hv1]
  unfold mixedClockPart
  simp only [if_neg hν]
  by_cases hc : μ.inversePower 0 ≤ μ.clockPower 0
  · simp only [if_pos hc]
    by_cases h : μ.clockPower 0 - μ.inversePower 0 ≤ P
    · simp only [dif_pos h]
      rw [hT1, hT2, hA _ h (by omega), hB _ h (by omega)]
      ring
    · simp only [dif_neg h]
      ring
  · simp only [if_neg hc]
    rw [hT1, hT2, hA 0 (Nat.zero_le P) (by omega), hB 0 (Nat.zero_le P) (by omega), hC]
    ring

private lemma mixedRecipeChargeValue_smul' {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (R : MixedComplexRecipe S) (c₀ ν : ℝ) (hν : ν ≠ 0) (P : ℕ)
    (y0 v : (Fin (P + m + 2) → ℂ) × ComplexSpace n) (s : ℂ)
    (h0 : ∀ t : Fin (P + m + 2), t.val ≤ P → y0.1 t = 0)
    (hv2 : v.2 = 0) (hv1 : v.1 ⟨P + 1, by omega⟩ = 0)
    (hvR : ∀ l : Fin m, mixedRatioCoeff A l ≠ 0 → v.1 ⟨P + 2 + l.val, by omega⟩ = 0) :
    mixedRecipeChargeValue Y R c₀ ν P (y0 + s • v) =
      s * mixedRecipeChargeValue Y R c₀ ν P (y0 + v) := by
  unfold mixedRecipeChargeValue
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hs2 : (y0 + s • v).2 = y0.2 := by simp [hv2]
  have hv2' : (y0 + v).2 = y0.2 := by simp [hv2]
  rw [hs2, hv2']
  split_ifs with hc
  · rw [mixedClockPart_smul' Y ν hν P _ y0 v s h0 hv2 hv1 hvR]
    ring
  · ring

private lemma iteratedFDeriv_length_zero' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (y : X) (L : ℕ) (hL : L = 0) (v : Fin L → X) :
    iteratedFDeriv ℂ L f y v = f y := by
  subst hL
  simp

private lemma iteratedFDeriv_length_one' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : X → ℂ) (y : X) (L : ℕ) (hL : L = 1) (v : Fin L → X) :
    iteratedFDeriv ℂ L f y v = fderiv ℂ f y (v ⟨0, by omega⟩) := by
  subst hL
  exact iteratedFDeriv_one_apply v

private lemma multiIndexList_zero' {p : ℕ} : multiIndexList (0 : Fin p → ℕ) = [] := by
  simp [multiIndexList]

private lemma multiIndexList_single' {p : ℕ} (t : Fin p) :
    multiIndexList (Pi.single t (1 : ℕ) : Fin p → ℕ) = [t] := by
  have key : ∀ l : List (Fin p), l.Nodup → t ∈ l →
      l.flatMap (fun s => List.replicate ((Pi.single t (1 : ℕ) : Fin p → ℕ) s) s) = [t] := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro hnd hmem
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      by_cases hat : a = t
      · subst hat
        have hz : l.flatMap (fun s => List.replicate ((Pi.single a (1 : ℕ) : Fin p → ℕ) s) s) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro s hs
          have hne : s ≠ a := fun h => hnd.1 (h ▸ hs)
          simp [hne]
        simp [hz]
      · have ha : (Pi.single t (1 : ℕ) : Fin p → ℕ) a = 0 := by
          simp [Ne.symm hat]
        have hmem' : t ∈ l := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hat
          · exact h
        simp [ha, ih hnd.2 hmem']
  unfold multiIndexList
  exact key _ (List.nodup_finRange p) (List.mem_finRange t)

private lemma list_get_eq_single' {p : ℕ} (l : List (Fin p)) (t : Fin p) (hl : l = [t])
    (h : 0 < l.length) : l.get ⟨0, h⟩ = t := by
  subst hl
  rfl

private lemma prod_factorial_single' {p : ℕ} (t : Fin p) :
    ∏ s, (Nat.factorial ((Pi.single t (1 : ℕ) : Fin p → ℕ) s) : ℂ) = 1 := by
  rw [Fintype.prod_eq_single t (fun x hx => by simp [Pi.single_apply, hx])]
  simp

private lemma smallTaylorCoeff_zero' {p : ℕ} {n : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_length_zero' f y (multiIndexList (0 : Fin p → ℕ)).length
    (by rw [multiIndexList_zero']; rfl)]
  simp

private lemma smallTaylorCoeff_single' {p : ℕ} {n : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (t : Fin p) :
    smallTaylorCoeff f y (Pi.single t (1 : ℕ) : Fin p → ℕ) =
      fderiv ℂ f y ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_length_one' f y (multiIndexList (Pi.single t (1 : ℕ) : Fin p → ℕ)).length
    (by rw [multiIndexList_single']; rfl)]
  rw [list_get_eq_single' _ t (multiIndexList_single' t), prod_factorial_single', div_one]

private lemma prod_shifted_single' {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (t : Fin P.count) (x : ComplexSpace (n + k)) :
    ∏ s, P.shifted j s x ^ (Pi.single t (1 : ℕ) : Fin P.count → ℕ) s = P.shifted j t x := by
  rw [Fintype.prod_eq_single t (fun s hs => by simp [Pi.single_apply, hs])]
  simp

private lemma pointAt_fst_of_early' {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (t : Fin P.count) (ht : P.Early j t) :
    (P.pointAt j x).1 t = 0 := by
  unfold FlagPresentation.pointAt
  simp [ht]

private lemma pointAt_fst_of_not_early' {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) (t : Fin P.count) (ht : ¬ P.Early j t) :
    (P.pointAt j x).1 t = P.argument t x := by
  unfold FlagPresentation.pointAt
  simp [ht]

private lemma pointAt_snd' {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ)
    (x : ComplexSpace (n + k)) : (P.pointAt j x).2 = complexOrdinaryPart x := by
  unfold FlagPresentation.pointAt
  rfl

private lemma not_early_zero' {E : FlagChartExtension D} (P : FlagPresentation E)
    (t : Fin P.count) : ¬ P.Early 0 t :=
  Nat.not_lt_zero _

private lemma pointAt_eq_zero_of_no_early' {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hnone : ∀ t : Fin P.count, ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.pointAt j x = P.pointAt 0 x := by
  refine Prod.ext ?_ ?_
  · funext t
    rw [pointAt_fst_of_not_early' P j x t (hnone t),
      pointAt_fst_of_not_early' P 0 x t (not_early_zero' P t)]
  · rw [pointAt_snd', pointAt_snd']

private lemma exp_mul_shifted_eq_argument' {E : FlagChartExtension D} (P : FlagPresentation E)
    (i : Fin m) (c : ℝ) (t : Fin P.count)
    (hbelow : ∀ l : Fin m, l.val < i.val → P.exponent t l = 0)
    (hat : P.exponent t i = c) (x : ComplexSpace (n + k)) :
    Complex.exp (-(c : ℂ) * flagScales E x i) * P.shifted (i.val + 1) t x = P.argument t x := by
  have termwise : ∀ l : Fin m,
      (if 0 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) =
        (if i.val + 1 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) +
          (if l = i then (c : ℂ) * flagScales E x l else 0) := by
    intro l
    by_cases hl : l.val < i.val
    · have hne : l ≠ i := fun h => by rw [h] at hl; exact lt_irrefl _ hl
      have hz := hbelow l hl
      simp [hz, hne, show ¬ (i.val + 1 ≤ l.val) by omega]
    · by_cases heq : l = i
      · subst heq
        simp [hat]
      · have hgt : i.val + 1 ≤ l.val := by
          have : i.val ≠ l.val := fun h => heq (Fin.ext h.symm)
          omega
        simp [heq, hgt]
  have key : ∑ l : Fin m, (if 0 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) =
      (c : ℂ) * flagScales E x i +
        ∑ l : Fin m, (if i.val + 1 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) := by
    simp only [termwise, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  unfold FlagPresentation.shifted FlagPresentation.argument flagShiftFrom
  calc Complex.exp (-(c : ℂ) * flagScales E x i) *
        (Complex.exp (-∑ l : Fin m, if i.val + 1 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) *
          P.factor t (complexOrdinaryPart x))
      = Complex.exp (-(c : ℂ) * flagScales E x i +
          -∑ l : Fin m, if i.val + 1 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) *
          P.factor t (complexOrdinaryPart x) := by
        rw [Complex.exp_add]
        ring
    _ = Complex.exp (-∑ l : Fin m, if 0 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) * flagScales E x l else 0) *
          P.factor t (complexOrdinaryPart x) := by
        congr 2
        rw [key]
        ring

private lemma extract_mul_exp_pos' {E : FlagChartExtension D} (P : FlagPresentation E)
    (i : Fin m) (c : ℝ) (hc : c ≠ 0) (α : Space (i.val + 1))
    (hα : ∀ l : Fin (i.val + 1), α l = if l.val = i.val then c else 0)
    (hbelow : ∀ (t : Fin P.count) (l : Fin m), l.val < i.val → P.exponent t l = 0)
    (hat : ∀ t : Fin P.count, P.Early (i.val + 1) t → P.exponent t i = c)
    (x : ComplexSpace (n + k))
    (hdiff : DifferentiableAt ℂ P.value (P.pointAt (i.val + 1) x))
    (hscale : ∀ v : (Fin P.count → ℂ) × ComplexSpace n,
      (∀ t, ¬ P.Early (i.val + 1) t → v.1 t = 0) →
      (∀ t, P.Early (i.val + 1) t → v.1 t = P.argument t x) → v.2 = 0 →
      ∀ s : ℂ, P.value (P.pointAt (i.val + 1) x + s • v) =
        s * P.value (P.pointAt (i.val + 1) x + v)) :
    Complex.exp (-(c : ℂ) * flagScales E x i) *
        P.extract (i.val + 1) (Nat.succ_le_of_lt i.isLt) α x = P.chargePart x := by
  classical
  have hj : i.val + 1 ≤ m := Nat.succ_le_of_lt i.isLt
  have hmatch : ∀ β : Fin P.count → ℕ, P.Matches (i.val + 1) hj α β ↔
      ∃ t, P.Early (i.val + 1) t ∧ β = Pi.single t (1 : ℕ) := by
    intro β
    constructor
    · rintro ⟨h1, h2⟩
      have hi := h2 ⟨i.val, Nat.lt_succ_self _⟩
      have hi' : ∑ t, (β t : ℝ) * P.exponent t i = c := by
        rw [hα] at hi
        simpa using hi
      have hsum : ∑ t, (β t : ℝ) * P.exponent t i = ∑ t, (β t : ℝ) * c := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : P.Early (i.val + 1) t
        · rw [hat t ht]
        · rw [h1 t ht]
          simp
      rw [hsum, ← Finset.sum_mul] at hi'
      have hsum1 : ∑ t, (β t : ℝ) = 1 := mul_right_cancel₀ hc (by rw [one_mul]; exact hi')
      have hsumN : ∑ t, β t = 1 := by exact_mod_cast hsum1
      have hne : ∑ t, β t ≠ 0 := by
        rw [hsumN]
        exact one_ne_zero
      obtain ⟨t0, _, ht0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hle : β t0 ≤ ∑ t, β t :=
        Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
      have hβt0 : β t0 = 1 := by omega
      have hEt : P.Early (i.val + 1) t0 := by
        by_contra hn
        exact ht0 (h1 t0 hn)
      have hrest : ∑ u ∈ Finset.univ.erase t0, β u = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ t0)
        omega
      refine ⟨t0, hEt, funext fun s => ?_⟩
      by_cases hs : s = t0
      · subst hs
        simp [hβt0]
      · have hz : β s = 0 :=
          (Finset.sum_eq_zero_iff.mp hrest) s (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
        simp [Pi.single_apply, hs, hz]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun u hu => ?_, fun l => ?_⟩
      · have hut : u ≠ t := fun h => hu (h ▸ ht)
        simp [Pi.single_apply, hut]
      · have hsing : ∑ u : Fin P.count, ((Pi.single t (1 : ℕ) : Fin P.count → ℕ) u : ℝ) *
            P.exponent u ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ =
            P.exponent t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ := by
          simp [Pi.single_apply]
        rw [hsing, hα l]
        by_cases hl : l.val = i.val
        · have hfi : (⟨l.val, lt_of_lt_of_le l.isLt hj⟩ : Fin m) = i := Fin.ext hl
          rw [hfi, hat t ht, if_pos hl]
        · rw [if_neg hl, hbelow t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ (by
            have := l.isLt
            simp only [Fin.val_mk]
            omega)]
  obtain ⟨Ef, hEf⟩ : ∃ E' : Finset (Fin P.count), E' = Finset.univ.filter (fun t => P.Early (i.val + 1) t) :=
    ⟨_, rfl⟩
  have hmemEf : ∀ t, t ∈ Ef ↔ P.Early (i.val + 1) t := fun t => by
    rw [hEf]
    simp
  have hextract : P.extract (i.val + 1) hj α x =
      ∑ t ∈ Ef, fderiv ℂ P.value (P.pointAt (i.val + 1) x)
        ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) *
        P.shifted (i.val + 1) t x := by
    unfold FlagPresentation.extract
    have hsupp : Function.support (fun β : Fin P.count → ℕ =>
        if P.Matches (i.val + 1) hj α β then
          smallTaylorCoeff P.value (P.pointAt (i.val + 1) x) β *
            ∏ t, P.shifted (i.val + 1) t x ^ β t
        else 0) ⊆ ↑(Ef.image (fun t => (Pi.single t (1 : ℕ) : Fin P.count → ℕ))) := by
      intro β hβ
      rw [Function.mem_support] at hβ
      by_cases hM : P.Matches (i.val + 1) hj α β
      · obtain ⟨t, ht, rfl⟩ := (hmatch _).1 hM
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, (hmemEf t).mpr ht, rfl⟩)
      · exact absurd (if_neg hM) hβ
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro t ht
      have hM : P.Matches (i.val + 1) hj α (Pi.single t (1 : ℕ)) :=
        (hmatch _).2 ⟨t, (hmemEf t).mp ht, rfl⟩
      rw [if_pos hM, smallTaylorCoeff_single', prod_shifted_single']
    · intro t _ t' _ h
      by_contra hne
      have := congrFun h t
      simp [Pi.single_apply, hne] at this
  obtain ⟨vv, hvv⟩ : ∃ vv : (Fin P.count → ℂ) × ComplexSpace n,
      vv = ((fun t => if P.Early (i.val + 1) t then P.argument t x else 0), (0 : ComplexSpace n)) :=
    ⟨_, rfl⟩
  have hvv0 : ∀ t, ¬ P.Early (i.val + 1) t → vv.1 t = 0 := fun t ht => by
    simp [hvv, ht]
  have hvvE : ∀ t, P.Early (i.val + 1) t → vv.1 t = P.argument t x := fun t ht => by
    simp [hvv, ht]
  have hvv2 : vv.2 = 0 := by
    rw [hvv]
  have hvv_sum : vv = ∑ t ∈ Ef, P.argument t x •
      ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) := by
    refine Prod.ext ?_ ?_
    · funext u
      simp [hvv, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, hmemEf]
    · simp [hvv, Prod.snd_sum]
  have hlin : fderiv ℂ P.value (P.pointAt (i.val + 1) x) vv =
      ∑ t ∈ Ef, P.argument t x * fderiv ℂ P.value (P.pointAt (i.val + 1) x)
        ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) := by
    rw [hvv_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, smul_eq_mul]
  have hderiv : fderiv ℂ P.value (P.pointAt (i.val + 1) x) vv =
      P.value (P.pointAt (i.val + 1) x + vv) := by
    have hd : HasFDerivAt P.value (fderiv ℂ P.value (P.pointAt (i.val + 1) x))
        (P.pointAt (i.val + 1) x) := hdiff.hasFDerivAt
    have hline : HasDerivAt (fun s : ℂ => P.pointAt (i.val + 1) x + s • vv) vv 0 := by
      have h1 : HasDerivAt (fun s : ℂ => s • vv) ((1 : ℂ) • vv) 0 :=
        (hasDerivAt_id (0 : ℂ)).smul_const vv
      simpa using h1.const_add (P.pointAt (i.val + 1) x)
    have hd0 : HasFDerivAt P.value (fderiv ℂ P.value (P.pointAt (i.val + 1) x))
        ((fun s : ℂ => P.pointAt (i.val + 1) x + s • vv) 0) := by
      simpa using hd
    have hcomp : HasDerivAt (fun s : ℂ => P.value (P.pointAt (i.val + 1) x + s • vv))
        (fderiv ℂ P.value (P.pointAt (i.val + 1) x) vv) 0 :=
      hd0.comp_hasDerivAt (0 : ℂ) hline
    have hfun : (fun s : ℂ => P.value (P.pointAt (i.val + 1) x + s • vv)) =
        fun s : ℂ => s * P.value (P.pointAt (i.val + 1) x + vv) :=
      funext fun s => hscale vv hvv0 hvvE hvv2 s
    have hc' : HasDerivAt (fun s : ℂ => s * P.value (P.pointAt (i.val + 1) x + vv))
        (P.value (P.pointAt (i.val + 1) x + vv)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (P.value (P.pointAt (i.val + 1) x + vv))
    rw [hfun] at hcomp
    exact hcomp.unique hc'
  have hpoint : P.pointAt (i.val + 1) x + vv = P.pointAt 0 x := by
    refine Prod.ext ?_ ?_
    · funext t
      simp only [Prod.fst_add, Pi.add_apply]
      by_cases ht : P.Early (i.val + 1) t
      · rw [hvvE t ht, pointAt_fst_of_early' P (i.val + 1) x t ht,
          pointAt_fst_of_not_early' P 0 x t (not_early_zero' P t), zero_add]
      · rw [hvv0 t ht, pointAt_fst_of_not_early' P (i.val + 1) x t ht,
          pointAt_fst_of_not_early' P 0 x t (not_early_zero' P t), add_zero]
    · rw [Prod.snd_add, hvv2, add_zero, pointAt_snd', pointAt_snd']
  have hterm : ∀ t ∈ Ef, Complex.exp (-(c : ℂ) * flagScales E x i) *
      (fderiv ℂ P.value (P.pointAt (i.val + 1) x)
        ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) *
        P.shifted (i.val + 1) t x) =
      P.argument t x * fderiv ℂ P.value (P.pointAt (i.val + 1) x)
        ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) := by
    intro t ht
    have hs := exp_mul_shifted_eq_argument' P i c t (hbelow t) (hat t ((hmemEf t).mp ht)) x
    calc _ = fderiv ℂ P.value (P.pointAt (i.val + 1) x)
          ((Pi.single t (1 : ℂ) : Fin P.count → ℂ), (0 : ComplexSpace n)) *
          (Complex.exp (-(c : ℂ) * flagScales E x i) * P.shifted (i.val + 1) t x) := by ring
      _ = _ := by rw [hs, mul_comm]
  rw [hextract, Finset.mul_sum, Finset.sum_congr rfl hterm, ← hlin, hderiv, hpoint]
  rfl

private lemma extract_of_no_early' {E : FlagChartExtension D} (P : FlagPresentation E)
    (i : Fin m) (α : Space (i.val + 1)) (hα : ∀ l : Fin (i.val + 1), α l = 0)
    (hnone : ∀ t : Fin P.count, ¬ P.Early (i.val + 1) t) (x : ComplexSpace (n + k)) :
    P.extract (i.val + 1) (Nat.succ_le_of_lt i.isLt) α x = P.value (P.pointAt (i.val + 1) x) := by
  classical
  have hM0 : P.Matches (i.val + 1) (Nat.succ_le_of_lt i.isLt) α 0 :=
    ⟨fun t _ => rfl, fun l => by simp [hα l]⟩
  unfold FlagPresentation.extract
  rw [finsum_eq_single _ (0 : Fin P.count → ℕ)]
  · rw [if_pos hM0, smallTaylorCoeff_zero']
    simp
  · intro β hβ
    have hM : ¬ P.Matches (i.val + 1) (Nat.succ_le_of_lt i.isLt) α β := by
      rintro ⟨h1, _⟩
      apply hβ
      funext t
      exact h1 t (hnone t)
    simp [hM]

private lemma snoc_lead_apply' (c : ℝ) {i : ℕ} (l : Fin (i + 1)) :
    (Fin.snoc (0 : Space i) c : Space (i + 1)) l = if l.val = i then c else 0 := by
  cases l using Fin.lastCases with
  | last => simp
  | cast l' =>
    have hl' : l'.val ≠ i := Nat.ne_of_lt l'.isLt
    simp [Fin.snoc_castSucc, Fin.coe_castSucc, hl']

end LeadChildHelpers

/- Proof sketch. `Pν := X.baseRooms.presentation ν hν` with `ν := mixedLeadCharge A (Fin.snoc 0 c) = c / A_L` (`mixedLeadCharge`,
`Fin.snoc_last`). Early slots at band `i + 1` (`i := mixedLeadNode A`) are exactly the clock-weighted slots `p ≤ P` when
`ν > 0` (first index `i`; `h₀` and the ratio slots have first index `> i`: `F.triangular`, used ratios have `l > i`), and none
at `ν = 0` except possibly dummy slots, whose factors vanish. Matching (`FlagPresentation.Matches (i+1)`): the node-`i`
coordinate of `∑ β_t exponent_t` is `ν A_L ∑_{p ≤ P} β_p = c`, the earlier ones vanish; so for `ν > 0` exactly the `β = e_p`
(one clock slot) match, for `ν = 0` (`c = 0`) `β` lives on the dummy slots. `extract_eq_sum`: for `ν > 0`,
`extract = ∑_p ∂_{Q_p} value (pointAt (i+1) x) * shifted (i+1) p x`; the value is linear in the clock slots
(`mixedRecipeChargeValue`, `mixedClockPart`: each term carries exactly one `Q`), so `∑_p ∂_{Q_p} value(pointAt) · Q_p(x) =
value (pointAt 0 x)` (the two points differ only in the clock slots, set to `0` resp. `Q_p(x)`, and the value at `Q = 0` is
`0`); and `Q_p(x) = argument p x = flagShiftFrom E 0 μ_p x * factor = exp (-c Z_i) * flagShiftFrom E (i+1) μ_p x * factor`
(`flagShiftFrom`: the exponent vanishes before `i` and is `c` at `i`), i.e. `exp (-c Z_i) * shifted (i+1) p x = argument p x`.
For `ν = 0`: Taylor coefficients in the dummy slots vanish except `β = 0` (the value does not read them), the dummy arguments are
`0`, so `extract = value (pointAt (i+1) x) = value (pointAt 0 x)` and `exp 0 = 1`. Room membership of the points for the Taylor
expansion: `x ∈ Pν.extractDomain (i+1)` (the room does not constrain clock slots, `mixedRoom`). -/
/-- At the leading band the child of entry `c` contributes, after its shift, the charge part of charge `c / A_L`. -/
theorem MixedComparableChart.lead_child_extract (X : MixedComparableChart G c₀ word A) (c : ℝ)
    (hν : 0 ≤ mixedLeadCharge A (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)))
    (hm : (mixedLeadNode A).val + 1 ≤ m) (x : ComplexSpace (n + k))
    (hx : x ∈ (X.baseRooms.presentation _ hν).extractDomain ((mixedLeadNode A).val + 1)) :
    Complex.exp (-(c : ℂ) * flagScales X.baseExtension x (mixedLeadNode A)) *
        (X.baseRooms.presentation _ hν).extract _ hm
          (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)) x =
      (X.baseRooms.presentation _ hν).chargePart x := by
  have key : ∀ (ν : ℝ) (hνn : 0 ≤ ν), ν * mixedLeadCoeff A = c →
      x ∈ (X.baseRooms.presentation ν hνn).extractDomain ((mixedLeadNode A).val + 1) →
      Complex.exp (-(c : ℂ) * flagScales X.baseExtension x (mixedLeadNode A)) *
          (X.baseRooms.presentation ν hνn).extract _ hm
            (Fin.snoc (0 : Space (mixedLeadNode A).val) c : Space ((mixedLeadNode A).val + 1)) x =
        (X.baseRooms.presentation ν hνn).chargePart x := by
    intro ν hνn hνA hx
    by_cases hν0 : ν = 0
    · subst hν0
      have hc : c = 0 := by
        rw [← hνA, zero_mul]
      subst hc
      have hα0 : ∀ l : Fin ((mixedLeadNode A).val + 1),
          (Fin.snoc (0 : Space (mixedLeadNode A).val) (0 : ℝ) : Space ((mixedLeadNode A).val + 1)) l = 0 := by
        intro l
        rw [snoc_lead_apply']
        split_ifs <;> rfl
      rw [extract_of_no_early' (X.baseRooms.presentation 0 hνn) (mixedLeadNode A) _ hα0
        (fun t => not_early_nu_zero' (A := A) (X.baseRooms.size 0) t) x]
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [pointAt_eq_zero_of_no_early' (X.baseRooms.presentation 0 hνn) _
        (fun t => not_early_nu_zero' (A := A) (X.baseRooms.size 0) t) x]
      rfl
    · have hc : c ≠ 0 := by
        rw [← hνA]
        exact mul_ne_zero hν0 (ne_of_gt (mixedLeadCoeff_pos A))
      have hdiff : DifferentiableAt ℂ (X.baseRooms.presentation ν hνn).value
          ((X.baseRooms.presentation ν hνn).pointAt ((mixedLeadNode A).val + 1) x) :=
        ((X.baseRooms.presentation ν hνn).analytic _ hx.2).differentiableAt
      refine extract_mul_exp_pos' (X.baseRooms.presentation ν hνn) (mixedLeadNode A) c hc _
        (fun l => snoc_lead_apply' c l) ?_ ?_ x hdiff ?_
      · intro t l hl
        exact exponent_below_lead' ν (X.baseRooms.size ν) t hl
      · intro t ht
        exact (early_exponent_lead' ν hν0 (X.baseRooms.size ν) t ht).trans hνA
      · intro v hv0 hvE hv2 s
        have h0 : ∀ t : Fin (X.baseRooms.size ν + m + 2), t.val ≤ X.baseRooms.size ν →
            ((X.baseRooms.presentation ν hνn).pointAt ((mixedLeadNode A).val + 1) x).1 t = 0 :=
          fun t ht => pointAt_fst_of_early' (X.baseRooms.presentation ν hνn)
            ((mixedLeadNode A).val + 1) x t (early_of_Q' ν hν0 _ t ht)
        have hv1 : v.1 ⟨X.baseRooms.size ν + 1, by
            show X.baseRooms.size ν + 1 < X.baseRooms.size ν + m + 2; omega⟩ = 0 :=
          hv0 _ (not_early_h0' ν _ _ rfl)
        have hvR : ∀ l : Fin m, mixedRatioCoeff A l ≠ 0 →
            v.1 ⟨X.baseRooms.size ν + 2 + l.val, by
              show X.baseRooms.size ν + 2 + l.val < X.baseRooms.size ν + m + 2
              have := l.isLt; omega⟩ = 0 := by
          intro l hl
          apply hv0
          have hu : MixedRatioUsed A
              ⟨(X.baseRooms.size ν + 2 + l.val) - (X.baseRooms.size ν + 2), by omega⟩ := by
            have e : (⟨(X.baseRooms.size ν + 2 + l.val) - (X.baseRooms.size ν + 2), by omega⟩ : Fin m) = l :=
              Fin.ext (by simp only [Fin.val_mk]; omega)
            rw [e]
            exact mixedRatioCoeff_ne_zero_used hl
          exact not_early_used' ν _ _ (Nat.le_add_right _ _) hu
        exact mixedRecipeChargeValue_smul' (A := A) X.baseData
          (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S c₀)) c₀ ν hν0
          (X.baseRooms.size ν) _ v s h0 hv2 hv1 hvR
  have hνc : mixedLeadCharge A (Fin.snoc (0 : Space (mixedLeadNode A).val) c :
      Space ((mixedLeadNode A).val + 1)) = c / mixedLeadCoeff A := by
    unfold mixedLeadCharge
    rw [dif_pos (Nat.lt_succ_self _)]
    congr 1
    rw [snoc_lead_apply']
    simp
  have hνA : mixedLeadCharge A (Fin.snoc (0 : Space (mixedLeadNode A).val) c :
      Space ((mixedLeadNode A).val + 1)) * mixedLeadCoeff A = c := by
    rw [hνc]
    exact div_mul_cancel₀ c (ne_of_gt (mixedLeadCoeff_pos A))
  exact key _ hν hνA hx

end Hilbert16.MixedLayers
