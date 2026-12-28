import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Degree bounds of matched multi-indices -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exponent_pos_at_flagFirstIndex {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) {u : ℕ} (hum : u < m) (hfi : flagFirstIndex ν = u) :
    0 < ν ⟨u, hum⟩ := by
  have hidx : (⟨u, hum⟩ : Fin m) = ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos_local hpos⟩ :=
    Fin.ext hfi.symm
  rw [hidx]
  exact flagFirstIndex_pos_local hpos

/-- For a multi-index matching `α` at band `j`, the total degree on a set of slots with the same first
index `u < j` and the same `u`-th exponent `e > 0` is below `matchesBoundAux P j hj α (u + 1)`.

Proof sketch: as in the proof of `matches_le_boundAux` (`PrefixShifts.lean:1814`) at the step `u + 1`:
with `prev := matchesBoundAux P j hj α u` and `numer := |α_u| + Σ_t prev |ν_t,u|`, the matching equation at
`u` (`hβ.2 ⟨u, hu⟩`), the vanishing of `ν_t,u` for first index `> u` and `β_t ≤ prev` for first index `< u`
(`matches_le_boundAux … u`) give `Σ_{fi t = u} β_t ν_t,u ≤ numer`; restricted to `S` it is
`e Σ_S β_t ≤ numer`. Pick `t₀ ∈ S` (`hS`); `matchesBoundAux P j hj α (u + 1) ≥ ⌈numer / ν_{t₀,u}⌉₊ + 1 >
numer / e ≥ Σ_S β_t` (`Finset.le_sup` at `t₀`, `le_max_right`, `Nat.le_ceil`). Source: `07-regular.tex:436–447`. -/
theorem sum_matched_lt_matchesBoundAux {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {β : Fin P.count → ℕ}
    (hβ : P.Matches j hj α β) (u : ℕ) (hu : u < j) (S : Finset (Fin P.count)) (hS : S.Nonempty)
    (e : ℝ) (he : 0 < e)
    (hSu : ∀ t ∈ S, flagFirstIndex (P.exponent t) = u ∧
      P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩ = e) :
    ∑ t ∈ S, β t < matchesBoundAux P j hj α (u + 1) := by
  have hum : u < m := lt_of_lt_of_le hu hj
  obtain ⟨s₀, hs₀⟩ := hS
  -- the matching equation at the coordinate `u`
  have hsum_eq : ∑ t : Fin P.count, (β t : ℝ) * P.exponent t ⟨u, hum⟩ = α ⟨u, hu⟩ :=
    hβ.2 ⟨u, hu⟩
  -- split each term into its part with first index `u` and its part with first index `< u`
  have hpt : ∀ s : Fin P.count, (β s : ℝ) * P.exponent s ⟨u, hum⟩ =
      (if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) +
      (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    intro s
    rcases lt_trichotomy (flagFirstIndex (P.exponent s)) u with hlt | heq | hgt
    · rw [if_neg (show ¬ flagFirstIndex (P.exponent s) = u by omega), if_pos hlt, zero_add]
    · rw [if_pos heq, if_neg (show ¬ flagFirstIndex (P.exponent s) < u by omega), add_zero]
    · rw [flagFirstIndex_zero_of_lt_local hum hgt,
        if_neg (show ¬ flagFirstIndex (P.exponent s) = u by omega),
        if_neg (show ¬ flagFirstIndex (P.exponent s) < u by omega), mul_zero, add_zero]
  have hsplit : ∑ s : Fin P.count, (β s : ℝ) * P.exponent s ⟨u, hum⟩ =
      ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) = u then
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) +
      ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) < u then
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => hpt s)
  -- the lower-index part is bounded below by the previous bound times the absolute exponent
  have hlow : ∀ s : Fin P.count,
      -((matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) ≤
        (if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    intro s
    by_cases hs : flagFirstIndex (P.exponent s) < u
    · rw [if_pos hs]
      have hb : (β s : ℝ) ≤ (matchesBoundAux P j hj α u : ℝ) :=
        Nat.cast_le.mpr (matches_le_boundAux P j hj α hp hβ u (le_of_lt hu) s hs)
      have h1 : (β s : ℝ) * (-|P.exponent s ⟨u, hum⟩|) ≤ (β s : ℝ) * P.exponent s ⟨u, hum⟩ :=
        mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg _)
      have h2 : (β s : ℝ) * |P.exponent s ⟨u, hum⟩| ≤
          (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      linarith
    · rw [if_neg hs]
      have h0 : (0 : ℝ) ≤ (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| :=
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      linarith
  have hH : -(∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) ≤
      ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) < u then
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun s _ => hlow s)
  -- the part with first index `u` is nonnegative termwise
  have hG_nonneg : ∀ s : Fin P.count, 0 ≤ (if flagFirstIndex (P.exponent s) = u then
      (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    intro s
    by_cases hs : flagFirstIndex (P.exponent s) = u
    · rw [if_pos hs]
      exact mul_nonneg (Nat.cast_nonneg _)
        (le_of_lt (exponent_pos_at_flagFirstIndex (P.exponent_positive s) hum hs))
    · simp [hs]
  have hnumer : ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) = u then
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) ≤
      |α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
    have h1 := le_abs_self (α ⟨u, hu⟩)
    linarith
  -- on `S` the first-index-`u` part equals `e` times the multiplicities
  have hS_le : ∑ s ∈ S, (β s : ℝ) * e ≤ ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) = u then
          (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
    calc ∑ s ∈ S, (β s : ℝ) * e
        = ∑ s ∈ S, (if flagFirstIndex (P.exponent s) = u then
            (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
          apply Finset.sum_congr rfl
          intro s hs
          have hfs : flagFirstIndex (P.exponent s) = u := (hSu s hs).1
          have hν : P.exponent s ⟨u, hum⟩ = e := (hSu s hs).2
          rw [if_pos hfs, hν]
      _ ≤ ∑ s : Fin P.count, (if flagFirstIndex (P.exponent s) = u then
            (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun s _ _ => hG_nonneg s)
  have hmul : (∑ s ∈ S, (β s : ℝ)) * e ≤
      |α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
    rw [Finset.sum_mul]
    linarith
  have hdiv : ∑ s ∈ S, (β s : ℝ) ≤
      (|α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) / e :=
    (le_div_iff₀ he).mpr hmul
  have hN : ∑ s ∈ S, β s ≤
      ⌈(|α ⟨u, hu⟩| + ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) / e⌉₊ := by
    have hc := hdiv.trans (Nat.le_ceil _)
    exact_mod_cast hc
  have hN' : ∑ s ∈ S, β s < ⌈(|α ⟨u, hu⟩| + ∑ s : Fin P.count,
      (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) / e⌉₊ + 1 :=
    Nat.lt_succ_of_le hN
  refine lt_of_lt_of_le hN' ?_
  simp only [matchesBoundAux, dite_eq_left hu]
  refine le_trans ?_ (Finset.le_sup (f := fun t : Fin P.count =>
    if flagFirstIndex (P.exponent t) = u then
      max (matchesBoundAux P j hj α u)
        (⌈(|α ⟨u, hu⟩| + ∑ t' : Fin P.count,
          (matchesBoundAux P j hj α u : ℝ) * |P.exponent t' ⟨u, hum⟩|) /
          P.exponent t ⟨u, hum⟩⌉₊ + 1)
    else matchesBoundAux P j hj α u) (Finset.mem_univ s₀))
  simp only [if_pos (hSu s₀ hs₀).1]
  refine le_trans ?_ (le_max_right _ _)
  rw [show P.exponent s₀ ⟨u, hum⟩ = e from (hSu s₀ hs₀).2]

/-- The bounds of `matchesBoundAux` up to an index `u ≤ j` depend only on the first `j`
coordinates of the label: extending the label by one coordinate does not change them.

Proof sketch: induction on `u` (`matchesBoundAux`, `PrefixShifts.lean:1781`): at `u + 1 ≤ j`, both sides
take the `u < j`, resp. `u < j + 1`, branch (`dif_pos`), the label coordinate `(Fin.snoc α a) ⟨u, _⟩ =
α ⟨u, _⟩` (`Fin.snoc_castSucc` after `Fin.ext`), and the exponents at `⟨u, _⟩` agree (`Fin.ext`); use the
induction hypothesis for the previous bound. Source: `07-regular.tex:436–447`. -/
theorem matchesBoundAux_snoc {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j + 1 ≤ m) (α : Space j) (a : ℝ) (u : ℕ) (hu : u ≤ j) :
    matchesBoundAux P (j + 1) hj (Fin.snoc α a : Space (j + 1)) u =
      matchesBoundAux P j (by omega) α u := by
  suffices h : ∀ u, u ≤ j → matchesBoundAux P (j + 1) hj (Fin.snoc α a : Space (j + 1)) u =
      matchesBoundAux P j (by omega) α u from h u hu
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro huj
    have hu' : u < j := Nat.lt_of_succ_le huj
    have hsucc : u < j + 1 := by omega
    have ih' := ih (by omega)
    have hcoord : (Fin.snoc α a : Space (j + 1)) ⟨u, hsucc⟩ = α ⟨u, hu'⟩ := by
      have h : (⟨u, hsucc⟩ : Fin (j + 1)) = Fin.castSucc ⟨u, hu'⟩ := rfl
      rw [h, Fin.snoc_castSucc]
    simp only [matchesBoundAux, hsucc, hu', ↓reduceDIte]
    rw [ih', hcoord]

end Hilbert16.AdditiveA
