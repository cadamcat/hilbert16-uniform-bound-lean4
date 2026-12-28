import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableValueWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.PrefixSupport
/-!
# Late prefix functions are finite sums of extractions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-! ### Finiteness of the matching set (private copy)

The extraction sums over all multi-indices matching the prefix; only finitely many
do, because the small arguments have lexicographically positive shift exponents. -/

/-- A tuple whose first nonzero coordinate is negative is negative in the lexicographic
flag order. -/
private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero coordinate of a lexicographically positive exponent tuple is positive. -/
private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- At a band `j ≤ m` only finitely many multi-indices match a given prefix: each argument
whose first index is below `j` carries a positive leading coordinate, so the matching
conditions bound every entry level by level. -/
private theorem FlagPresentation.matches_finite' (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) : {β : Fin P.count → ℕ | P.Matches j hj α β}.Finite := by
  classical
  have key : ∀ l : ℕ, l ≤ j → ∃ B : Fin P.count → ℕ, ∀ β : Fin P.count → ℕ,
      (∀ t, l ≤ flagFirstIndex (P.exponent t) → β t = 0) →
      (∀ l' : Fin j, l'.val < l →
        ∑ t, (β t : ℝ) * P.exponent t ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l') →
      ∀ t, β t ≤ B t := by
    intro l hl
    induction l with
    | zero => exact ⟨fun _ => 0, fun β hsupp _ t => by
        rw [hsupp t (Nat.zero_le _)]⟩
    | succ l ih =>
      obtain ⟨B, hB⟩ := ih (Nat.le_of_succ_le hl)
      have hlj : l < j := Nat.lt_of_succ_le hl
      let ν : Fin P.count → ℝ := fun t => P.exponent t ⟨l, lt_of_lt_of_le hlj hj⟩
      let R : ℝ := α ⟨l, hlj⟩ + ∑ s, (B s : ℝ) * |ν s|
      refine ⟨fun t => if flagFirstIndex (P.exponent t) = l then Nat.ceil (R / ν t) else B t, ?_⟩
      intro β hsupp hrows t
      have hνzero : ∀ s, l < flagFirstIndex (P.exponent s) → ν s = 0 :=
        fun s hs => flagFirstIndex_zero_of_lt (lt_of_lt_of_le hlj hj) hs
      have hνpos : ∀ s, flagFirstIndex (P.exponent s) = l → 0 < ν s := by
        intro s hs
        have hfm : flagFirstIndex (P.exponent s) < m := by
          rw [hs]; exact lt_of_lt_of_le hlj hj
        have hp := flagFirstIndex_pos (P.exponent_positive s) (hf := hfm)
        simpa only [ν, hs] using hp
      -- the vector with the arguments of first index `l` deleted
      let β' : Fin P.count → ℕ := fun s => if flagFirstIndex (P.exponent s) < l then β s else 0
      have hβ'supp : ∀ s, l ≤ flagFirstIndex (P.exponent s) → β' s = 0 := by
        intro s hs
        show (if flagFirstIndex (P.exponent s) < l then β s else 0) = 0
        rw [if_neg (Nat.not_lt.mpr hs)]
      have hβ'rows : ∀ l' : Fin j, l'.val < l →
          ∑ s, (β' s : ℝ) * P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l' := by
        intro l' hl'
        rw [← hrows l' (by omega)]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : flagFirstIndex (P.exponent s) < l
        · simp only [β', if_pos hs]
        · have hz : P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = 0 :=
            flagFirstIndex_zero_of_lt (lt_of_lt_of_le l'.isLt hj) (by omega)
          simp only [β', if_neg hs, Nat.cast_zero, zero_mul, hz, mul_zero]
      have hβ'bound := hB β' hβ'supp hβ'rows
      by_cases ht : flagFirstIndex (P.exponent t) = l
      · have hνt : 0 < ν t := hνpos t ht
        have hrow := hrows ⟨l, hlj⟩ (Nat.lt_succ_self l)
        -- split the row sum into the levels below `l` and the level `l`
        have hoff : ∀ s, ¬ flagFirstIndex (P.exponent s) = l → ¬ flagFirstIndex (P.exponent s) < l →
            (β s : ℝ) * ν s = 0 := by
          intro s h1 h2
          have : l < flagFirstIndex (P.exponent s) := by omega
          rw [hνzero s this, mul_zero]
        have hlow : -(∑ s, (B s : ℝ) * |ν s|) ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s := by
          have hterm : ∀ s, -((B s : ℝ) * |ν s|) ≤ (β s : ℝ) * ν s := by
            intro s
            by_cases hs : flagFirstIndex (P.exponent s) < l
            · have hbs : β s ≤ B s := by
                have := hβ'bound s
                simpa only [β', if_pos hs] using this
              have h1 : (β s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * ν s :=
                mul_le_mul_of_nonneg_left (neg_abs_le (ν s)) (Nat.cast_nonneg _)
              have h2 : (B s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * (-|ν s|) := by
                apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr (abs_nonneg (ν s)))
                simpa using hbs
              nlinarith [h1, h2]
            · by_cases hsl : flagFirstIndex (P.exponent s) = l
              · have hpos := hνpos s hsl
                nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (β s)) hpos.le,
                  mul_nonneg (Nat.cast_nonneg (α := ℝ) (B s)) (abs_nonneg (ν s))]
              · have hνs : ν s = 0 := hνzero s (by omega)
                simp [hνs]
          calc -(∑ s, (B s : ℝ) * |ν s|) = ∑ s, -((B s : ℝ) * |ν s|) := by
                rw [← Finset.sum_neg_distrib]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  -((B s : ℝ) * |ν s|) := by
                have hcomp : (∑ s ∈ Finset.univ.filter
                    (fun s => ¬ flagFirstIndex (P.exponent s) < l),
                      -((B s : ℝ) * |ν s|)) ≤ 0 :=
                  Finset.sum_nonpos fun s _ =>
                    neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
                have hsplit2 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                  (p := fun s => flagFirstIndex (P.exponent s) < l)
                  (f := fun s => -((B s : ℝ) * |ν s|))
                linarith [hsplit2]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  (β s : ℝ) * ν s :=
                Finset.sum_le_sum fun s _ => hterm s
        have hgroup : (β t : ℝ) * ν t ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s := by
          refine Finset.single_le_sum (f := fun s => (β s : ℝ) * ν s) ?_ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          intro s hs
          by_cases hse : flagFirstIndex (P.exponent s) = l
          · exact mul_nonneg (Nat.cast_nonneg _) (hνpos s hse).le
          · have := Finset.mem_filter.mp hs
            exact absurd this.2 hse
        have hsplit : (∑ s, (β s : ℝ) * ν s) =
            (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s) +
              ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun s => flagFirstIndex (P.exponent s) = l)]
          congr 1
          refine (Finset.sum_subset ?_ ?_).symm
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            omega
          · intro s hst hns
            exact hoff s (by simpa using hst) (by simpa using hns)
        simp only [if_pos ht]
        have hmain : (β t : ℝ) * ν t ≤ R := by
          have hrowν : (∑ s, (β s : ℝ) * ν s) = α ⟨l, hlj⟩ := by
            have h := hrow
            simpa only [ν] using h
          have h1 : (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l),
              (β s : ℝ) * ν s) = α ⟨l, hlj⟩ -
                ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
            linarith [hsplit, hrowν]
          have h2 : α ⟨l, hlj⟩ - ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s ≤ R := by
            have hlow' := hlow
            dsimp only [R]
            linarith
          linarith
        have hb : (β t : ℝ) ≤ R / ν t := (le_div_iff₀ hνt).mpr hmain
        exact_mod_cast le_trans hb (Nat.le_ceil (R / ν t))
      · simp only [if_neg ht]
        by_cases hlt : flagFirstIndex (P.exponent t) < l
        · have := hβ'bound t
          simpa only [β', if_pos hlt] using this
        · have : β t = 0 := hsupp t (by omega)
          simp only [this, Nat.cast_zero]
          exact Nat.zero_le _
  obtain ⟨B, hB⟩ := key j le_rfl
  have hsub : {β : Fin P.count → ℕ | P.Matches j hj α β} ⊆
      ↑(Fintype.piFinset fun t => Finset.range (B t + 1)) := by
    intro β hβ
    obtain ⟨hsupp, hrows⟩ := hβ
    have hsupp' : ∀ t, j ≤ flagFirstIndex (P.exponent t) → β t = 0 := by
      intro t ht
      exact hsupp t (by
        show ¬ flagFirstIndex (P.exponent t) < j
        omega)
    refine Fintype.mem_piFinset.mpr fun t => ?_
    have hbt : β t ≤ B t := hB β hsupp' (fun l' _ => hrows l') t
    simp only [Finset.mem_range]
    omega
  exact (Fintype.piFinset fun t => Finset.range (B t + 1)).finite_toSet.subset hsub

/-- The extracted label function is the finite sum over the matching multi-indices. -/
private theorem FlagPresentation.extract_eq_sum' (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = ∑ β ∈ (P.matches_finite' j hj α).toFinset,
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t := by
  classical
  have hfin := P.matches_finite' j hj α
  rw [FlagPresentation.extract]
  rw [finsum_eq_sum_of_support_subset _
    (s := hfin.toFinset) (f := fun β => if P.Matches j hj α β then
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0)]
  · apply Finset.sum_congr rfl
    intro β hβ
    have hmem : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    simp only [hmem, if_true]
  · intro β hβ
    simp only [Function.mem_support] at hβ
    by_contra hmem
    have hnot : ¬ P.Matches j hj α β := fun h => hmem ((Set.Finite.mem_toFinset hfin).mpr h)
    simp only [hnot, if_false] at hβ
    exact hβ rfl

/-! ### Taylor coefficients in the small arguments (private copy)

The coefficient of a small-argument multi-index is computed by freezing the ordinary
part and differentiating in the small arguments only. -/

/-- Directions of a profile word, viewed in the product of small arguments and ordinary inputs. -/
private def sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem sliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    sliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [sliceDirs]

private theorem sliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (sliceDirs (n := n) (i :: w)) = sliceDirs w := by
  funext r
  change sliceDirs (n := n) (i :: w) r.succ = sliceDirs (n := n) w r
  simp [sliceDirs]

/-- A profile jet in the small arguments is the iterated derivative in those directions. -/
private theorem profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (sliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[𝓝 X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (sliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (sliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (sliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := sliceDirs (n := n) (i :: rest))
    rw [sliceDirs_cons_zero, sliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

/-- The small-argument Taylor coefficient is the profile jet of the frozen ordinary slice. -/
private theorem smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := profileJet_slice_eq_iterated hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  unfold sliceDirs at h
  rw [← h]

/-- Profile jets commute with translation. -/
private theorem complexProfileJet_translate {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) = fun x => complexProfileJet word f (a + x) := by
  induction word with
  | nil => rfl
  | cons i rest ih =>
    funext x
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.complexProfileJet_cons,
      Hilbert16.AdditivePrimitives.coordDeriv, Hilbert16.AdditivePrimitives.coordDeriv]
    apply congrArg (fun L : ComplexSpace p →L[ℂ] ℂ => L (Pi.single i (1 : ℂ)))
    have h := congrArg (fun g : ComplexSpace p → ℂ => fderiv ℂ g x) ih
    rw [h, fderiv_comp_add_left]

/-- Profile jets commute with translation, pointwise. -/
private theorem complexProfileJet_translate_apply {p : ℕ} (word : List (Fin p))
    (f : ComplexSpace p → ℂ) (a x : ComplexSpace p) :
    complexProfileJet word (fun z => f (a + z)) x = complexProfileJet word f (a + x) :=
  congrFun (complexProfileJet_translate word f a) x

/-- The small-argument Taylor coefficient is a multi-index coefficient of the translated slice. -/
private theorem smallTaylorCoeff_eq_multiTaylorCoefficient {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      multiTaylorCoefficient (fun X : ComplexSpace p => v (y.1 + X, y.2)) β := by
  rw [smallTaylorCoeff_eq_slice_jet hroom hv hy β]
  show complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
      (∏ t, ((β t).factorial : ℂ)) =
    complexProfileJet (multiIndexList β) (fun X => v (y.1 + X, y.2)) 0 /
      (∏ t, ((β t).factorial : ℂ))
  have key : complexProfileJet (multiIndexList β) (fun X : ComplexSpace p =>
        v (y.1 + X, y.2)) 0 =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 := by
    simpa using complexProfileJet_translate_apply (multiIndexList β) (fun X => v (X, y.2)) y.1 0
  rw [key]

/-! ### Coefficients of a coordinate power times an analytic factor vanish below its degree -/

/-- Below the degree of a coordinate power factor, the Taylor coefficients of the product
with an analytic factor vanish. -/
private theorem multiTaylorCoefficient_pow_mul_eq_zero {p : ℕ} {t : Fin p} {d : ℕ}
    {G : ComplexSpace p → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ'))
    {β : Fin p → ℕ} (hβ : β t < d) :
    multiTaylorCoefficient (fun z => z t ^ d * G z) β = 0 := by
  classical
  set s : ℕ := ∑ i, β i with hs
  set w : Fin p → ℕ := fun i => if i = t then s + 1 else 1 with hw
  set K : ℕ := s + s * β t with hK
  have hd : 1 ≤ d := by omega
  -- the bound of the factor on the closed polydisc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ComplexSpace p) ρ).exists_bound_of_continuousOn
    (hG.continuousOn.mono (fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hx hρρ'))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_closedBall_self hρ.le))
  have hfun_an : AnalyticOnNhd ℂ (fun z : ComplexSpace p => z t ^ d * G z) (Metric.ball 0 ρ') := by
    intro z hz
    exact (((ContinuousLinearMap.proj t : ComplexSpace p →L[ℂ] ℂ).analyticAt z).pow d).mul
      (hG z hz)
  refine multiTaylorCoefficient_eq_zero_of_weighted (g := fun z : ComplexSpace p => z t ^ d * G z)
    (C := M * ρ ^ d) hfun_an w K hρ ?_ ?_
  · intro ε hε hε1 y hy
    have hyle : ∀ i, ‖y i‖ ≤ ρ := by
      intro i
      refine le_trans (hy i) ?_
      exact mul_le_of_le_one_left hρ.le (pow_le_one₀ hε.le hε1)
    have hyball : y ∈ Metric.ball 0 ρ' := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ hρρ'
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle
    refine ⟨hyball, ?_⟩
    have hGbound : ‖G y‖ ≤ M := hM y (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hρ.le).mpr hyle)
    have hyt : ‖y t‖ ≤ ε ^ (s + 1) * ρ := by
      have := hy t
      simpa [hw] using this
    have hexp : K + 1 ≤ (s + 1) * d := by
      have hβle : β t + 1 ≤ d := hβ
      have hsum : β t ≤ s := by
        rw [hs]
        exact Finset.single_le_sum (f := fun i => β i) (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
      have : (s + 1) * (β t + 1) ≤ (s + 1) * d := Nat.mul_le_mul_left _ hβle
      have : s + s * β t + 1 ≤ (s + 1) * (β t + 1) := by
        rw [Nat.mul_succ]
        nlinarith
      omega
    calc ‖(fun z : ComplexSpace p => z t ^ d * G z) y‖
        = ‖y t‖ ^ d * ‖G y‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (ε ^ (s + 1) * ρ) ^ d * M := by
          apply mul_le_mul _ hGbound (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) hyt d
      _ = (M * ρ ^ d) * ε ^ ((s + 1) * d) := by
          rw [mul_pow, ← pow_mul]
          ring
      _ ≤ (M * ρ ^ d) * ε ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hε.le hε1 hexp
  · -- the weighted degree of `β` is `K`
    have hwsum : ∑ i, w i * β i = K := by
      have hstep : ∀ i, w i * β i = β i + (if i = t then s * β t else 0) := by
        intro i
        have hw' : w i = if i = t then s + 1 else 1 := by simp only [hw]
        rw [hw']
        split_ifs with h
        · rw [h]; ring
        · ring
      calc ∑ i, w i * β i = ∑ i, (β i + (if i = t then s * β t else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep i
        _ = (∑ i, β i) + ∑ i, (if i = t then s * β t else 0) := Finset.sum_add_distrib
        _ = s + s * β t := by
            rw [hs]
            simp
        _ = K := hK.symm
    rw [hwsum]

/-! ### Analyticity of the stable value on the wide room (private copy) -/

private theorem stableChargeDerivative_analyticOnNhd {U : Set (StableBoundedPoint S)}
    (hU : IsOpen U) (v : StableArguments S.ordinaryDimension)
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ)
    (hc : ∀ k j, AnalyticOnNhd ℂ (c k j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (stableChargeDerivative v c k j) U := by
  intro w hw
  have hck := hc k j w hw
  have hprevious : AnalyticAt ℂ (fun x =>
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    by_cases hj : j = 0
    · simp only [hj]
      exact analyticAt_const
    · simp only [hj]
      exact analyticAt_const.mul (hc k (j - 1) w hw)
  have hsum : AnalyticAt ℂ (fun x =>
      -(k : ℂ) * c k j x +
        (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) w := by
    exact (analyticAt_const.mul hck).add hprevious
  have hderiv : AnalyticAt ℂ (fun x =>
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w := by
    exact ((ContinuousLinearMap.apply ℂ ℂ (stableBoundedDirection v)).analyticAt _).comp
      ((hc k j).fderiv_of_isOpen hU w hw)
  change AnalyticAt ℂ (fun x =>
    (v.1 : ℂ) * (-(k : ℂ) * c k j x +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) x)) +
      fderiv ℂ (c k j) x (stableBoundedDirection v)) w
  exact (analyticAt_const.mul hsum).add hderiv

private theorem stableJetCoefficient_analyticOnNhd (X : StableChargeDescription Φ)
    (word : List (Fin a)) :
    ∀ i j, AnalyticOnNhd ℂ (stableJetCoefficient C word X.coefficient i j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  let U := stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)
  have hU : IsOpen U := isOpen_stableBoundedBox S _ _
  induction word with
  | nil =>
      intro i j
      exact X.analytic i j
  | cons r rest ih =>
      intro i j
      exact stableChargeDerivative_analyticOnNhd hU (C.layout (Pi.single r 1))
        (stableJetCoefficient C rest X.coefficient) ih i j

private theorem analyticAt_stableTheta {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hy : y.2 ∈ Y.ordinaryDomain) : AnalyticAt ℂ (stableTheta Y) y := by
  have hclockDom : y.2 ∈ Y.clock.domain := by
    change y.2 ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hy
    exact hy.1.2
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (stableRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hclockDom).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorrection : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
        Y.clock.value z.2 * z.1 2) y :=
    hclock.mul hcoord
  change AnalyticAt ℂ (fun z =>
    (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z.1 (stableRatioIndex l)) +
      Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorrection

private theorem analyticAt_stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => stableBoundedPointAt Y z) w := by
  change w ∈ (E.domain ∩ Y.clock.domain) ∩ ⋂ j, (Y.bounded j).domain at hw
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : w ∈ (Y.bounded j).domain := Set.mem_iInter.mp hw.2 j
    exact (Y.bounded j).analytic _ hj
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × StableBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := stableComplexLayout C
        map_add' := by
          intro x z
          simp [stableComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [stableComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        stableComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hpart : AnalyticAt ℂ
      (fun z : ComplexSpace n =>
        (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ (fun z =>
    (stableComplexLayout C (fun j => (Y.bounded j).value z)).2) w
  exact hpart

private theorem analyticOnNhd_stableValue_wide' (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ) :
    AnalyticOnNhd ℂ (stableValue X C word Y κ d) (stableWideRoom (B := B) Y) := by
  intro y hy
  have htheta := analyticAt_stableTheta Y y hy.1
  have hsmall : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y := analyticAt_fst
  have hcoord0 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 0) y :=
    (analyticAt_pi_iff.mp hsmall) 0
  have hcoord1 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 1) y :=
    (analyticAt_pi_iff.mp hsmall) 1
  have hcoord2 : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hunit : AnalyticAt ℂ (fun z => 1 + stableTheta Y z) y :=
    analyticAt_const.add htheta
  have hunit_ne : 1 + stableTheta Y y ≠ 0 := by
    intro hz
    have htheta_eq : stableTheta Y y = -1 := by linear_combination hz
    have htheta_bound := hy.2.2
    rw [htheta_eq, norm_neg, norm_one] at htheta_bound
    norm_num at htheta_bound
  have hinv : AnalyticAt ℂ (fun z => (1 + stableTheta Y z)⁻¹) y :=
    hunit.inv hunit_ne
  have hcoeffAll := stableJetCoefficient_analyticOnNhd (C := C) X word
  have hcoeff : ∀ ℓ ∈ Finset.range (κ + 1),
      AnalyticAt ℂ
        (fun z => stableTripleJetCoefficient C word X.coefficient κ ℓ d
          (stableBoundedPointAt Y z.2)) y := by
    intro ℓ _
    by_cases hl : ℓ = 0
    · subst hl
      simp only [stableTripleJetCoefficient, if_pos rfl]
      have hcoeffAt : AnalyticAt ℂ
          (stableJetCoefficient C word X.coefficient κ d)
          (stableBoundedPointAt Y y.2) :=
        hcoeffAll κ d (stableBoundedPointAt Y y.2) hy.2.1
      have hcoeffOrdinary : AnalyticAt ℂ
          (fun w : ComplexSpace n =>
            stableJetCoefficient C word X.coefficient κ d (stableBoundedPointAt Y w)) y.2 :=
        hcoeffAt.comp (analyticAt_stableBoundedPointAt Y y.2 hy.1)
      exact hcoeffOrdinary.comp analyticAt_snd
    · simp only [stableTripleJetCoefficient, if_neg hl]
      exact analyticAt_const
  have hterm : ∀ ℓ ∈ Finset.range (κ + 1), AnalyticAt ℂ
      (fun z =>
        stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y z.2) *
          z.1 0 ^ (κ - ℓ) *
          ((stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) ^ ℓ *
          (z.1 2 * (1 + stableTheta Y z)⁻¹) ^ d) y := by
    intro ℓ hℓ
    have hc := hcoeff ℓ hℓ
    have hbase : AnalyticAt ℂ
        (fun z => (stableLeadCoeff A : ℂ) * z.1 1 * (1 + stableTheta Y z)) y := by
      exact (analyticAt_const.mul hcoord1).mul hunit
    have hden : AnalyticAt ℂ (fun z => z.1 2 * (1 + stableTheta Y z)⁻¹) y :=
      hcoord2.mul hinv
    exact ((hc.mul (hcoord0.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul (hden.pow d)
  unfold stableValue
  exact Finset.analyticAt_fun_sum _ fun ℓ hℓ => hterm ℓ hℓ

/-! ### The stable value as a coordinate power times an analytic factor -/

/-- The analytic factor of the stable value after removing the `d`-th power of the
inverse leading clock. -/
private def stableLateFactor (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (κ d : ℕ) (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.range (κ + 1),
    stableTripleJetCoefficient C word X.coefficient κ ℓ d (stableBoundedPointAt Y w) *
      z 0 ^ (κ - ℓ) * ((stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) ^ ℓ *
      (1 + stableTheta Y (z, w))⁻¹ ^ d

private theorem stableValue_eq_pow_mul_lateFactor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ) :
    stableValue X C word Y κ d (z, w) = z 2 ^ d * stableLateFactor X C word Y κ d w z := by
  unfold stableValue stableLateFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_pow]
  ring

private theorem analyticAt_stableLateFactor (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z : Fin (m + 3) → ℂ)
    (hz : 1 + stableTheta Y (z, w) ≠ 0) :
    AnalyticAt ℂ (stableLateFactor X C word Y κ d w) z := by
  have hsmall : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z) z := analyticAt_id
  have hcoord : ∀ t : Fin (m + 3), AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => z t) z :=
    fun t => (analyticAt_pi_iff.mp hsmall) t
  have htheta : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) z := by
    have hratio : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          ∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) z :=
      Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (hcoord _)
    have hcorr : AnalyticAt ℂ
        (fun z : Fin (m + 3) → ℂ =>
          Y.clock.value w * z 2) z :=
      analyticAt_const.mul (hcoord 2)
    have heq : (fun z : Fin (m + 3) → ℂ => stableTheta Y (z, w)) = fun z =>
        (∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2 := rfl
    rw [heq]
    exact hratio.add hcorr
  have hunit : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) z :=
    analyticAt_const.add htheta
  have hinv : AnalyticAt ℂ (fun z : Fin (m + 3) → ℂ => (1 + stableTheta Y (z, w))⁻¹) z :=
    hunit.inv hz
  unfold stableLateFactor
  refine Finset.analyticAt_fun_sum _ fun ℓ _ => ?_
  have hbase : AnalyticAt ℂ
      (fun z : Fin (m + 3) → ℂ => (stableLeadCoeff A : ℂ) * z 1 * (1 + stableTheta Y (z, w))) z :=
    (analyticAt_const.mul (hcoord 1)).mul hunit
  exact ((analyticAt_const.mul (hcoord 0 |>.pow (κ - ℓ))).mul (hbase.pow ℓ)).mul
    (hinv.pow d)

private theorem isOpen_stableTheta_slice_ne {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (w : ComplexSpace n) :
    IsOpen {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
  have hcont : Continuous (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) := by
    have heq : (fun z : Fin (m + 3) → ℂ => 1 + stableTheta Y (z, w)) = fun z =>
        1 + ((∑ l : Fin m, (stableRatioCoeff A l : ℂ) * z (stableRatioIndex l)) +
          Y.clock.value w * z 2) := rfl
    rw [heq]
    fun_prop
  exact isOpen_ne.preimage hcont

private theorem exists_ball_analyticOnNhd_lateFactor_comp (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (z₀ : Fin (m + 3) → ℂ)
    (hz₀ : 1 + stableTheta Y (z₀, w) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ AnalyticOnNhd ℂ
      (fun X' : Fin (m + 3) → ℂ => stableLateFactor X C word Y κ d w (z₀ + X'))
      (Metric.ball 0 ρ) := by
  have hopen := isOpen_stableTheta_slice_ne (A := A) Y w
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨ρ, hρ, fun X' hX' => ?_⟩
  have hXρ : ‖X'‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hX'
  have hmem : z₀ + X' ∈ {z : Fin (m + 3) → ℂ | 1 + stableTheta Y (z, w) ≠ 0} := by
    apply hball
    rw [Metric.mem_ball]
    simpa [dist_eq_norm] using hXρ
  have hAt := analyticAt_stableLateFactor X C word Y κ d w (z₀ + X') hmem
  have hcomp := hAt.comp (analyticAt_const.add analyticAt_id :
    AnalyticAt ℂ (fun X' : Fin (m + 3) → ℂ => z₀ + X') X')
  simpa [Function.comp_def] using hcomp

/-! ### The wide room is open (private copy) -/

private lemma ordinaryDomain_isOpen {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : IsOpen Y.ordinaryDomain :=
  (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

private lemma ordinaryDomain_subset_clock {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : Y.ordinaryDomain ⊆ Y.clock.domain := by
  intro w hw
  exact mem_of_mem_inter_right (mem_of_mem_inter_left hw)

private lemma ordinaryDomain_subset_bounded {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (j : Fin a) : Y.ordinaryDomain ⊆ (Y.bounded j).domain := by
  intro w hw
  exact (mem_iInter.mp (mem_of_mem_inter_right hw)) j

private lemma continuous_stableComplexLayout : Continuous (stableComplexLayout C) := by
  unfold stableComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

private lemma continuousOn_stableBoundedPointAt {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : ContinuousOn (stableBoundedPointAt Y) Y.ordinaryDomain := by
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j => (Y.bounded j).value w)
      Y.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact ((Y.bounded j).analytic.continuousOn).mono (ordinaryDomain_subset_bounded Y j)
  unfold stableBoundedPointAt
  exact continuous_snd.comp_continuousOn'
    (continuous_stableComplexLayout.comp_continuousOn' hvalues)

private lemma continuousOn_stableTheta {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) :
    ContinuousOn (stableTheta Y)
      (Prod.snd ⁻¹' Y.ordinaryDomain : Set ((Fin (m + 3) → ℂ) × ComplexSpace n)) := by
  unfold stableTheta
  refine (continuousOn_finsetSum Finset.univ fun l _ => ?_).add ?_
  · exact continuousOn_const.mul
      ((continuous_apply (stableRatioIndex l)).comp_continuousOn' continuousOn_fst)
  · exact (((Y.clock.analytic.continuousOn).comp' continuousOn_snd
        (fun _ hy => ordinaryDomain_subset_clock Y hy))).mul
      ((continuous_apply (2 : Fin (m + 3))).comp_continuousOn' continuousOn_fst)

/-- The wide room of the stable presentation is open. -/
private theorem isOpen_stableWideRoom' {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) : IsOpen (stableWideRoom (B := B) Y) := by
  let s : Set ((Fin (m + 3) → ℂ) × ComplexSpace n) := Prod.snd ⁻¹' Y.ordinaryDomain
  have hs : IsOpen s :=
    continuous_snd.isOpen_preimage Y.ordinaryDomain (ordinaryDomain_isOpen Y)
  have hbp : ContinuousOn (fun y => stableBoundedPointAt Y y.2) s :=
    (continuousOn_stableBoundedPointAt Y).comp' continuousOn_snd fun _ hy => hy
  have hpair : ContinuousOn (fun y => (stableBoundedPointAt Y y.2, stableTheta Y y)) s :=
    hbp.prodMk (continuousOn_stableTheta Y)
  have htarget : IsOpen
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) ×ˢ
        {z : ℂ | ‖z‖ < 1 / 2}) :=
    (isOpen_stableBoundedBox S (2 * B.inputRadius)
      (2 * B.parameterRadius)).prod (isOpen_lt continuous_norm continuous_const)
  exact hpair.isOpen_inter_preimage hs htarget

/- Proof sketch. For `stableInverseIndex A < j` the band weight is `1` (`stableBandWeight`, `if_neg`), so the value is `∑' d, extract_d`. The matching set `M := {β | (stablePresentation X C word Y κ d).Matches j hj α β}` does not depend on `κ, d` (same exponents) and is finite (`FlagPresentation.matches_finite`); let `Dd := M.toFinset.sup (fun β => β 2)`. The argument `h₀` (index 2, exponent `F.coefficient (stableLeadNode A)`, first index `stableInverseIndex A < j`) is early, so `y.1 2 = 0` at `pointAt j x`. Every summand of `stableValue … κ d` has the factor `(y.1 2 * (1 + Θ)⁻¹) ^ d = y.1 2 ^ d * g y` with `g` analytic on the wide room (`analyticOnNhd_stableValue_wide`, `1 + Θ ≠ 0`); for `d > Dd` every matching `β` has `β 2 < d`, and the Taylor coefficient of order `β` of `y.1 2 ^ d * g` at a point with `y.1 2 = 0` vanishes (Leibniz rule for `iteratedFDeriv` along the coordinate directions of `multiIndexList β`: each term differentiates `y.1 2 ^ d` fewer than `d` times in its only variable, which vanishes at `y.1 2 = 0`; or restrict to the polydisc and compare power series). So `extract_d x = 0` for `d > Dd` (`FlagPresentation.extract_eq_sum`, `Finset.sum_eq_zero`), and `tsum_eq_sum` gives the finite sum over `Finset.range (Dd + 1)`. -/
/-- After the first index of the inverse leading clock the prefix function is a finite sum over inverse-clock degrees of the extractions, on the wide extraction domain. Source: `07-regular.tex:478–509`. -/
theorem stablePrefixValue_late_eq_sum (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hσ : stableInverseIndex A < j) :
    ∃ Dd : ℕ, ∀ x ∈ stableWideDomain X C word Y j,
      stablePrefixValue X C word Y j hj α x =
        ∑ d ∈ Finset.range (Dd + 1), (stablePresentation X C word Y (stableCharge A α) d).extract j hj α x := by
  classical
  have hm3 : 2 < m + 3 := by omega
  let t₀ : Fin (m + 3) := ⟨2, hm3⟩
  -- the matching set of the prefix is finite and bounds the `h₀` slot
  have hfin : {β : Fin (m + 3) → ℕ |
      (stablePresentation X C word Y (stableCharge A α) 0).Matches j hj α β}.Finite :=
    FlagPresentation.matches_finite' (stablePresentation X C word Y (stableCharge A α) 0) j hj α
  set Dd : ℕ := hfin.toFinset.sup (fun β => β t₀) with hDddef
  refine ⟨Dd, ?_⟩
  have hsup : ∀ β : Fin (m + 3) → ℕ,
      (stablePresentation X C word Y (stableCharge A α) 0).Matches j hj α β → β t₀ ≤ Dd := by
    intro β hβ
    exact Finset.le_sup (s := hfin.toFinset) (f := fun β => β t₀)
      ((Set.Finite.mem_toFinset hfin).mpr hβ)
  -- neither the matching relation nor the evaluation point depend on charge or degree
  have hmatch : ∀ (κ κ' d d' : ℕ) (β : Fin (m + 3) → ℕ),
      (stablePresentation X C word Y κ d).Matches j hj α β ↔
        (stablePresentation X C word Y κ' d').Matches j hj α β := fun _ _ _ _ _ => Iff.rfl
  intro x hx
  have hxroom : (stablePresentation X C word Y 0 0).pointAt j x ∈ stableWideRoom (B := B) Y := hx.2
  have hpoint : ∀ (κ d : ℕ), (stablePresentation X C word Y κ d).pointAt j x =
      (stablePresentation X C word Y 0 0).pointAt j x := fun _ _ => rfl
  -- the inverse leading clock is early, so its slot is zero at the evaluation point
  have hexp : stableExponent A t₀ = F.coefficient (stableLeadNode A) := by
    unfold stableExponent
    simp [t₀]
  have hearly : (stablePresentation X C word Y 0 0).Early j t₀ := by
    show flagFirstIndex (stableExponent A t₀) < j
    rw [hexp]
    exact hσ
  have hzero : ((stablePresentation X C word Y 0 0).pointAt j x).1 t₀ = 0 := by
    simp only [FlagPresentation.pointAt]
    simp [hearly]
  -- the band weight is one after the first index of the inverse clock
  have hweight : ∀ d : ℕ,
      stableBandWeight X C word A E j (stableCharge A α) d x = 1 := by
    intro d
    unfold stableBandWeight
    rw [if_neg (by omega : ¬ j ≤ stableInverseIndex A)]
  unfold stablePrefixValue
  simp only [hweight, one_mul]
  refine tsum_eq_sum (s := Finset.range (Dd + 1)) ?_
  intro d hd
  have hdlt : Dd < d := by
    simp only [Finset.mem_range, not_lt] at hd
    omega
  rw [FlagPresentation.extract_eq_sum']
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hm : (stablePresentation X C word Y (stableCharge A α) d).Matches j hj α β :=
    (Set.Finite.mem_toFinset
      (FlagPresentation.matches_finite' (stablePresentation X C word Y (stableCharge A α) d)
        j hj α)).mp hβ
  have hle : β t₀ ≤ Dd := hsup β ((hmatch _ _ _ _ β).mp hm)
  -- every remaining coefficient vanishes below the degree of the inverse clock
  have hcoef : smallTaylorCoeff (stablePresentation X C word Y (stableCharge A α) d).value
      ((stablePresentation X C word Y (stableCharge A α) d).pointAt j x) β = 0 := by
    change smallTaylorCoeff (stableValue X C word Y (stableCharge A α) d)
      ((stablePresentation X C word Y (stableCharge A α) d).pointAt j x) β = 0
    set y : (Fin (m + 3) → ℂ) × ComplexSpace n :=
      (stablePresentation X C word Y (stableCharge A α) d).pointAt j x with hydef
    have hyroom : y ∈ stableWideRoom (B := B) Y := by
      rw [hydef, hpoint]
      exact hxroom
    have hy2 : y.1 2 = 0 := by
      rw [hydef, hpoint]
      exact hzero
    have hz₀ : 1 + stableTheta Y y ≠ 0 := by
      intro h
      have hΘ : stableTheta Y y = -1 := by linear_combination h
      have hb := hyroom.2.2
      rw [hΘ, norm_neg, norm_one] at hb
      norm_num at hb
    have hana := analyticOnNhd_stableValue_wide' X C word Y (stableCharge A α) d
    have hroomopen := isOpen_stableWideRoom' (B := B) (A := A) Y
    rw [smallTaylorCoeff_eq_multiTaylorCoefficient hroomopen hana hyroom β]
    obtain ⟨ρ, hρ, hGan⟩ :=
      exists_ball_analyticOnNhd_lateFactor_comp X C word Y (stableCharge A α) d y.2 y.1 hz₀
    have hslice : ∀ X' : Fin (m + 3) → ℂ,
        stableValue X C word Y (stableCharge A α) d (y.1 + X', y.2) =
          X' 2 ^ d * stableLateFactor X C word Y (stableCharge A α) d y.2 (y.1 + X') := by
      intro X'
      rw [stableValue_eq_pow_mul_lateFactor]
      have hpt : (y.1 + X') 2 = X' 2 := by
        rw [Pi.add_apply, hy2, zero_add]
      rw [hpt]
    rw [multiTaylorCoefficient_congr (ρ := 1) one_pos (fun X' _ => hslice X') β]
    exact multiTaylorCoefficient_pow_mul_eq_zero (t := t₀) (d := d)
      (G := fun X' => stableLateFactor X C word Y (stableCharge A α) d y.2 (y.1 + X'))
      (ρ := ρ / 2) (ρ' := ρ) (by linarith) (by linarith) hGan (by omega)
  rw [hcoef, zero_mul]

end Hilbert16.OneRateLayers
