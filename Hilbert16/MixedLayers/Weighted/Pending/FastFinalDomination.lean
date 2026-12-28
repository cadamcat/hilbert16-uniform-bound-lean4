import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# Matching multi-indices of the late bands have bounded inverse-ratio degree
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {x : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex x = Nat.find h := by
  classical
  simp [flagFirstIndex, h]

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {x : Space m}
    (hpos : 0 < exponentOfCoordinates m x) : flagFirstIndex x < m := by
  have hx : x ≠ 0 := by
    intro hzero
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext l
    exact h l.val l.isLt
  rw [flagFirstIndex_eq_of_exists hex]
  exact (Nat.find_spec hex).1

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {x : Space m} {l : ℕ}
    (hl : l < m) (h : l < flagFirstIndex x) : x ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ q : ℕ, ∃ hq : q < m, x ⟨q, hq⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {x : Space m} {i : Fin m}
    (hi : x i < 0) (hzero : ∀ l : Fin m, l < i → x l = 0) :
    exponentOfCoordinates m x < 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      rw [← exponentOfCoordinates_zero (m + 1)]
      change toLex (x 0, exponentOfCoordinates m (Fin.tail x)) <
        toLex (0, exponentOfCoordinates m 0)
      apply Prod.Lex.toLex_lt_toLex.mpr
      by_cases hi0 : i = 0
      · exact Or.inl (by simpa [hi0] using hi)
      · have hiPos : 0 < i.val := by
          have hine : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        have hzeroHead : x 0 = 0 := hzero 0 (by exact hiPos)
        let i' : Fin m := ⟨i.val - 1, by omega⟩
        have hi' : i'.succ = i := by
          apply Fin.ext
          dsimp [i']
          omega
        refine Or.inr ⟨?_, ?_⟩
        · simpa [hzeroHead]
        · rw [exponentOfCoordinates_zero m]
          have hiTail : (Fin.tail x) i' < 0 := by
            change x i'.succ < 0
            rw [hi']
            exact hi
          exact ih hiTail (by
            intro l hl
            apply hzero l.succ
            rw [← hi']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_pos {m : ℕ} {x : Space m}
    (hpos : 0 < exponentOfCoordinates m x) {hf : flagFirstIndex x < m} :
    0 < x ⟨flagFirstIndex x, hf⟩ := by
  have hx : x ≠ 0 := by
    intro hzero
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext l
    exact h l.val l.isLt
  have hidx : (⟨flagFirstIndex x, hf⟩ : Fin m) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists hex
  have hne : x ⟨flagFirstIndex x, hf⟩ ≠ 0 := by
    intro hz
    exact (Nat.find_spec hex).2 (by simpa [hidx] using hz)
  rcases lt_trichotomy (x ⟨flagFirstIndex x, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l : Fin m, l < ⟨flagFirstIndex x, hf⟩ → x l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have hlex := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact ((not_lt_of_ge hpos.le) hlex).elim
  · exact (hne heq).elim
  · exact hpos'

private theorem flag_index_eq_of_lt {m : ℕ} {x : Space m} {i : ℕ}
    (hi : i < m) (h : flagFirstIndex x = i) :
    (⟨flagFirstIndex x, by omega⟩ : Fin m) = ⟨i, hi⟩ := by
  apply Fin.ext
  exact h

private theorem matched_inverse_domination
    {count j r : ℕ} (e : Fin count → Space m)
    (hepos : ∀ t, 0 < exponentOfCoordinates m (e t))
    (hj : j ≤ m) (hrj : r + 1 ≤ j) (α : Space j) (β : Fin count → ℕ)
    (X : ℝ) (hX : 1 ≤ X) (tInv : Fin count)
    (hInvFirst : flagFirstIndex (e tInv) = r)
    (hMatches : (∀ t, ¬ flagFirstIndex (e t) < j → β t = 0) ∧
      ∀ l : Fin j, ∑ t : Fin count,
        (β t : ℝ) * e t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l)
    (hCoeff : ∀ t (ht : flagFirstIndex (e t) < m) (l : Fin m),
      flagFirstIndex (e t) < l.val →
        |e t l| ≤ X * e t ⟨flagFirstIndex (e t), ht⟩)
    (hInvPos : 0 < e tInv ⟨r, by omega⟩) :
    (β tInv : ℝ) + 1 ≤
      (1 + (1 + X) ^ m / e tInv ⟨r, by omega⟩) *
        (1 + ∑ l : Fin j, if l.val < r + 1 then |α l| else 0) := by
  classical
  let f : Fin count → ℕ := fun t => flagFirstIndex (e t)
  let hf : ∀ t, f t < m := fun t => flagFirstIndex_lt_of_pos (hepos t)
  let lead : Fin count → ℝ := fun t => e t ⟨f t, hf t⟩
  let mass : ℕ → ℝ := fun q =>
    ∑ t : Fin count, if f t < q then (β t : ℝ) * lead t else 0
  let A : ℝ := ∑ l : Fin j, if l.val < r + 1 then |α l| else 0
  let b₀ : ℝ := 1 + X
  have hb₀ : 1 ≤ b₀ := by dsimp [b₀]; linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro l hl
    split_ifs <;> positivity
  have hmass_nonneg : ∀ q, 0 ≤ mass q := by
    intro q
    dsimp [mass]
    apply Finset.sum_nonneg
    intro t ht
    split_ifs with hq
    · have hlead : 0 < lead t := flagFirstIndex_pos (hepos t)
      positivity
    · exact le_rfl
  have hcoord_step : ∀ (i : ℕ) (hi : i < r + 1),
      mass (i + 1) ≤ |α ⟨i, Nat.lt_of_lt_of_le hi hrj⟩| + b₀ * mass i := by
    intro i hi
    have hij : i < j := by omega
    have him : i < m := lt_of_lt_of_le hij hj
    let ij : Fin j := ⟨i, hij⟩
    let im : Fin m := ⟨i, him⟩
    let slice : ℝ := ∑ t : Fin count,
      if f t = i then (β t : ℝ) * lead t else 0
    let old : ℝ := ∑ t : Fin count,
      if f t < i then (β t : ℝ) * e t im else 0
    have hmatch := hMatches.2 ij
    have hcoordIndex : (⟨ij.val, lt_of_lt_of_le ij.isLt hj⟩ : Fin m) = im := by
      apply Fin.ext
      rfl
    have hcoord : α ij = slice + old := by
      rw [← hmatch]
      dsimp [slice, old]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hlt : f t < i
      · have hne : f t ≠ i := by omega
        simp only [if_neg hne, if_pos hlt, zero_add]
        rw [hcoordIndex]
      · by_cases heq : f t = i
        · have hleadcoord : lead t = e t im := by
            dsimp [lead, f]
            congr 1
            apply Fin.ext
            exact heq
          have hnotlt : ¬ f t < i := by omega
          simp only [if_pos heq, if_neg hnotlt, add_zero]
          rw [hcoordIndex, hleadcoord]
        · have hgt : i < f t := by omega
          have hzero : e t im = 0 := by
            dsimp [f] at hgt
            exact flagFirstIndex_zero_of_lt him hgt
          have hne : f t ≠ i := by omega
          simp only [if_neg hne, if_neg hlt, zero_add]
          rw [hcoordIndex, hzero, mul_zero]
    have hmass_split : mass (i + 1) = mass i + slice := by
      dsimp [mass, slice]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hlt : f t < i
      · have hlt' : f t < i + 1 := by omega
        have hne : f t ≠ i := by omega
        simp only [if_pos hlt, if_pos hlt', if_neg hne, add_zero]
      · by_cases heq : f t = i
        · have hlt' : f t < i + 1 := by omega
          simp only [if_pos hlt', if_neg hlt, if_pos heq, zero_add]
        · have hgt : i < f t := by omega
          have hlt' : ¬ f t < i + 1 := by omega
          have hne : f t ≠ i := by omega
          simp only [if_neg hlt', if_neg hlt, if_neg hne, zero_add, add_zero]
    have hOldAbs : |old| ≤ X * mass i := by
      dsimp [old, mass]
      calc
        |∑ t : Fin count, if f t < i then (β t : ℝ) * e t im else 0|
            ≤ ∑ t : Fin count, |if f t < i then (β t : ℝ) * e t im else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin count, X * (if f t < i then (β t : ℝ) * lead t else 0) := by
              apply Finset.sum_le_sum
              intro t ht
              by_cases hlt : f t < i
              · have hcoef := hCoeff t (hf t) im (by omega)
                have hbeta : 0 ≤ (β t : ℝ) := Nat.cast_nonneg _
                have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
                have hterm :
                    |(β t : ℝ) * e t im| ≤
                      X * ((β t : ℝ) * lead t) := by
                  rw [abs_mul, abs_of_nonneg hbeta]
                  calc
                    (β t : ℝ) * |e t im|
                        ≤ (β t : ℝ) * (X * lead t) := mul_le_mul_of_nonneg_left hcoef hbeta
                    _ = X * ((β t : ℝ) * lead t) := by ring
                simpa [hlt] using hterm
              · simp [hlt]
        _ = X * mass i := by rw [Finset.mul_sum]
    have hslice_nonneg : 0 ≤ slice := by
      dsimp [slice]
      apply Finset.sum_nonneg
      intro t ht
      split_ifs with heq
      · have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
        positivity
      · exact le_rfl
    have hslice_bound : slice ≤ |α ij| + X * mass i := by
      have hα : α ij ≤ |α ij| := le_abs_self _
      have hold : -old ≤ |old| := neg_le_abs _
      linarith
    have hstep : mass (i + 1) ≤ |α ij| + b₀ * mass i := by
      rw [hmass_split]
      dsimp [b₀]
      linarith
    simpa [ij] using hstep
  let geom : ℕ → ℝ := fun q => ∑ i ∈ Finset.range q, b₀ ^ i
  have hmass_geom : ∀ q, q ≤ r + 1 → mass q ≤ geom q * A := by
    intro q
    induction q with
    | zero =>
        intro hq
        simp [mass, geom]
    | succ q ih =>
        intro hq
        have hqlt : q < r + 1 := by omega
        have hstep := hcoord_step q hqlt
        have hαA : |α ⟨q, by omega⟩| ≤ A := by
          dsimp [A]
          have hsingle := Finset.single_le_sum
            (s := Finset.univ)
            (f := fun l : Fin j => if l.val < r + 1 then |α l| else 0)
            (fun l hl => by split_ifs <;> positivity)
            (Finset.mem_univ (⟨q, by omega⟩ : Fin j))
          simpa [Nat.le_of_lt_succ hqlt] using hsingle
        have hih := ih (by omega)
        have hpow_nonneg : 0 ≤ b₀ ^ q := pow_nonneg (by linarith) _
        have hgeom_succ : geom (q + 1) = geom q + b₀ ^ q := by
          simp [geom, Finset.sum_range_succ]
        calc
          mass (q + 1) ≤ |α ⟨q, by omega⟩| + b₀ * mass q := hstep
          _ ≤ A + b₀ * (geom q * A) := add_le_add hαA (mul_le_mul_of_nonneg_left hih (by linarith))
          _ = geom (q + 1) * A := by
            have hgeom_alg : 1 + b₀ * geom q = geom (q + 1) := by
              have hformula := geom_sum_mul_add X q
              have hformula' : geom q * X + 1 = b₀ ^ q := by
                simpa [geom, b₀, add_comm, add_left_comm, add_assoc] using hformula
              rw [hgeom_succ]
              dsimp [b₀]
              nlinarith [hformula']
            calc
              A + b₀ * (geom q * A) = (1 + b₀ * geom q) * A := by ring
              _ = geom (q + 1) * A := by rw [hgeom_alg]
  have hmass_final := hmass_geom (r + 1) le_rfl
  have hgeom_nonneg : 0 ≤ geom (r + 1) := by
    dsimp [geom]
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hgeom_mul : geom (r + 1) * X = b₀ ^ (r + 1) - 1 := by
    have h := geom_sum_mul_of_one_le hb₀ (r + 1)
    simpa [geom, b₀, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hgeom_le : geom (r + 1) ≤ b₀ ^ (r + 1) := by
    have hle : geom (r + 1) ≤ geom (r + 1) * X := by nlinarith
    nlinarith [hgeom_mul]
  have hpow : b₀ ^ (r + 1) ≤ b₀ ^ m := pow_le_pow_right₀ hb₀ (by omega)
  have hmass_le : mass (r + 1) ≤ b₀ ^ m * A := by
    calc
      mass (r + 1) ≤ geom (r + 1) * A := hmass_final
      _ ≤ b₀ ^ (r + 1) * A := mul_le_mul_of_nonneg_right hgeom_le hA_nonneg
      _ ≤ b₀ ^ m * A := mul_le_mul_of_nonneg_right hpow hA_nonneg
  have hfInv : f tInv = r := hInvFirst
  have hleadInv : lead tInv = e tInv ⟨r, by omega⟩ := by
    dsimp [lead, f]
    congr 1
    apply Fin.ext
    exact hInvFirst
  have hInvTerm :
      (β tInv : ℝ) * e tInv ⟨r, by omega⟩ ≤ mass (r + 1) := by
    dsimp [mass]
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun t : Fin count =>
        if f t < r + 1 then (β t : ℝ) * lead t else 0)
      (fun t ht => by
        split_ifs with hq
        · have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
          positivity
        · exact le_rfl)
      (Finset.mem_univ tInv)
    have hval :
      (if f tInv < r + 1 then (β tInv : ℝ) * lead tInv else 0) =
        (β tInv : ℝ) * e tInv ⟨r, by omega⟩ := by
      simp [hfInv, hleadInv]
    rw [hval] at hsingle
    exact hsingle
  have hbeta_le : (β tInv : ℝ) ≤ (b₀ ^ m / e tInv ⟨r, by omega⟩) * A := by
    calc
      (β tInv : ℝ)
          ≤ (b₀ ^ m * A) / e tInv ⟨r, by omega⟩ :=
            (le_div_iff₀ hInvPos).2 (hInvTerm.trans hmass_le)
      _ = (b₀ ^ m / e tInv ⟨r, by omega⟩) * A := by ring
  have hB : 0 ≤ b₀ ^ m / e tInv ⟨r, by omega⟩ :=
    div_nonneg (pow_nonneg (by linarith) _) hInvPos.le
  have hAcoord : 0 ≤ A := hA_nonneg
  dsimp [A, b₀] at hbeta_le hB
  nlinarith [hbeta_le, hB, hAcoord]

private theorem flagFirstIndex_eq_of_first_nonzero {m : ℕ} {x : Space m} (i : Fin m)
    (hne : x i ≠ 0) (hzero : ∀ l : Fin m, l < i → x l = 0) :
    flagFirstIndex x = i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hne⟩
  rw [flagFirstIndex_eq_of_exists hex]
  apply Nat.le_antisymm
  · exact Nat.find_min' hex ⟨i.isLt, hne⟩
  · by_contra hlt
    have hlt' : Nat.find hex < i.val := by omega
    have hspec := Nat.find_spec hex
    let l : Fin m := ⟨Nat.find hex, hspec.1⟩
    have hli : l.val < i.val := by
      change Nat.find hex < i.val
      exact hlt'
    have hz := hzero l (Fin.lt_iff_val_lt_val.mpr hli)
    exact hspec.2 (by simpa [l] using hz)

private theorem fastInverseExponent_raw {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) :
    fastSlotExponent g (fastOmega S) ν FastSlot.inverse = F.coefficient g.ratioNode := by
  rfl

private theorem fastPoleInverseFirst_direct {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) :
    flagFirstIndex (fastSlotExponent g (fastOmega S) ν FastSlot.inverse) =
      g.retirementNode.val := by
  rw [fastInverseExponent_raw]
  apply flagFirstIndex_eq_of_first_nonzero g.retirementNode
  · exact g.retirement_pos.ne'
  · intro l hl
    exact g.retirement_before l hl

private theorem fastSlotExponent_eq_of_ne_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (s : FastSlot m)
    (hs : s ≠ FastSlot.charge) :
    fastSlotExponent g ω ν s = fastSlotExponent g ω 1 s := by
  cases s <;> simp_all [fastSlotExponent]

private theorem fastExtraWeight_bound_direct {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν)
    (t : Fin (Fintype.card (FastSlotIndex g)))
    (hfirst : flagFirstIndex
      (fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1) < m) :
    4 * ∑ l : Fin m, |if l = ⟨flagFirstIndex
          (fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1), hfirst⟩ then 0
        else (fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1) l /
          (fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1)
            ⟨flagFirstIndex
              (fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1), hfirst⟩| ≤
      fastExtraWeight g := by
  classical
  let s : FastSlotIndex g := (fastSlotEquiv g).symm t
  let e : Space m := fastSlotExponent g (fastOmega S) ν s.1
  let f : ℕ := flagFirstIndex e
  let i : Fin m := ⟨f, hfirst⟩
  let eOne : Space m := fastSlotExponent g (fastOmega S) 1 s.1
  let globalTerm : FastSlotIndex g → Fin m → Fin m → ℝ := fun s l l' =>
    |fastSlotExponent g (fastOmega S) 1 s.1 l| /
      |fastSlotExponent g (fastOmega S) 1 s.1 l'|
  have hexponent_pos : 0 < exponentOfCoordinates m e := by
    exact fastSlot_exponent_pos g (fastOmega_pos S) hν s
  have hpos : 0 < e i := flagFirstIndex_pos hexponent_pos
  have hden : e i ≠ 0 := ne_of_gt hpos
  have hratio : ∀ l : Fin m, e l / e i = eOne l / eOne i := by
    intro l
    by_cases hcharge : s.1 = FastSlot.charge
    · have hw : fastChargeWeight ν ≠ 0 := by
        unfold fastChargeWeight
        by_cases hν0 : ν = 0
        · simp [hν0]
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          simp [hν0, ne_of_gt hνpos]
      have hEl : e l = fastChargeWeight ν * g.clockRow 1 l := by
        simp [e, fastSlotExponent, hcharge]
      have hEi : e i = fastChargeWeight ν * g.clockRow 1 i := by
        simp [e, fastSlotExponent, hcharge]
      have hEOneL : eOne l = g.clockRow 1 l := by
        simp [eOne, fastSlotExponent, fastChargeWeight, hcharge]
      have hEOneI : eOne i = g.clockRow 1 i := by
        simp [eOne, fastSlotExponent, fastChargeWeight, hcharge]
      have hrow : g.clockRow 1 i ≠ 0 := by
        intro hzero
        have hz : e i = 0 := by rw [hEi, hzero]; simp
        exact hden hz
      rw [hEl, hEi, hEOneL, hEOneI]
      field_simp [hw, hrow]
    · have heq : e = eOne :=
        fastSlotExponent_eq_of_ne_charge g (fastOmega S) ν s.1 hcharge
      rw [heq]
  let v : Fin m → ℝ := fun l => |if l = i then 0 else e l / e i|
  have hterm : ∀ l : Fin m, v l ≤ ∑ l' : Fin m, |eOne l| / |eOne l'| := by
    intro l
    by_cases hli : l = i
    · simp [v, hli]
      positivity
    · have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun l' : Fin m => |eOne l| / |eOne l'|)
        (fun l' hl' => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ i)
      calc
        v l = |e l / e i| := by simp [v, hli]
        _ = |eOne l / eOne i| := by rw [hratio l]
        _ = |eOne l| / |eOne i| := abs_div _ _
        _ ≤ ∑ l' : Fin m, |eOne l| / |eOne l'| := hsingle
  have hsum : ∑ l : Fin m, v l ≤ ∑ l : Fin m, ∑ l' : Fin m, globalTerm s l l' := by
    calc
      ∑ l : Fin m, v l ≤ ∑ l : Fin m, ∑ l' : Fin m, |eOne l| / |eOne l'| :=
        Finset.sum_le_sum (fun l hl => hterm l)
      _ = ∑ l : Fin m, ∑ l' : Fin m, globalTerm s l l' := by
        simp [globalTerm, eOne]
  have hslot :
      (∑ l : Fin m, ∑ l' : Fin m, globalTerm s l l') ≤
        ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m, globalTerm s' l l' := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m, globalTerm s' l l')
      (fun s' hs' => by
        apply Finset.sum_nonneg
        intro l hl
        apply Finset.sum_nonneg
        intro l' hl'
        exact div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ s)
    simpa using hsingle
  have hEW := calc
      4 * ∑ l : Fin m, v l ≤ 4 * ∑ l : Fin m, ∑ l' : Fin m, globalTerm s l l' :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 4 * ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m, globalTerm s' l l' :=
        mul_le_mul_of_nonneg_left hslot (by norm_num)
      _ = fastExtraWeight g := by simp [fastExtraWeight, globalTerm]
  simpa [s, i, f, e, v] using hEW

private theorem fastExtraWeight_one_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) : 1 ≤ fastExtraWeight g := by
  classical
  let s : FastSlotIndex g := ⟨FastSlot.inverse, trivial⟩
  let term : FastSlotIndex g → Fin m → Fin m → ℝ := fun s l l' =>
    |fastSlotExponent g (fastOmega S) 1 s.1 l| /
      |fastSlotExponent g (fastOmega S) 1 s.1 l'|
  have hdiag : term s g.retirementNode g.retirementNode = 1 := by
    simp only [term, fastSlotExponent]
    rw [div_self (abs_ne_zero.mpr g.retirement_pos.ne')]
  have hlast : 1 ≤ ∑ l' : Fin m, term s g.retirementNode l' := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (f := fun l' : Fin m => term s g.retirementNode l')
      (fun l' hl' => by positivity) (Finset.mem_univ g.retirementNode)
    simpa [hdiag] using hsingle
  have hrow : 1 ≤ ∑ l : Fin m, ∑ l' : Fin m, term s l l' := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (f := fun l : Fin m => ∑ l' : Fin m, term s l l')
      (fun l hl => by apply Finset.sum_nonneg; intro l' hl'; positivity)
      (Finset.mem_univ g.retirementNode)
    exact hlast.trans (by simpa using hsingle)
  have hall : 1 ≤ ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m, term s' l l' := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m, term s' l l')
      (fun s' hs' => by apply Finset.sum_nonneg; intro l hl; apply Finset.sum_nonneg; intro l' hl'; positivity)
      (Finset.mem_univ s)
    exact hrow.trans (by simpa using hsingle)
  unfold fastExtraWeight
  dsimp [term] at hall
  nlinarith

/-- From the first band without bins on, a multi-index matching a label has inverse-ratio degree below a constant
times the size of the label's entries before that band. Source: `08-mixed.tex:1170–1183,1366–1408`. -/
theorem exists_fastFinal_domination {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ∃ Kf : ℝ, 0 < Kf ∧
      ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j)
        (β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℕ),
        g.retirementNode.val + 1 ≤ j →
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches j hj α β →
        (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
          Kf * (1 + ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0) := by
  classical
  let X : ℝ := fastExtraWeight g
  let c : ℝ := F.coefficient g.ratioNode g.retirementNode
  let r : ℕ := g.retirementNode.val
  let Kf : ℝ := 1 + (1 + X) ^ m / c
  have hX : 1 ≤ X := fastExtraWeight_one_le g
  have hc : 0 < c := g.retirement_pos
  refine ⟨Kf, ?_, ?_⟩
  · dsimp [Kf, X]
    positivity
  · intro ν hν j hj α β hrj hmatches
    let tInv := (fastPoleRatio g (fastExtension D)).inverseSlot
    let invSlot : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
    let e : Fin (Fintype.card (FastSlotIndex g)) → Space m := fun t =>
      fastSlotExponent g (fastOmega S) ν ((fastSlotEquiv g).symm t).1
    have hfirst : flagFirstIndex (e tInv) = r := by
      change flagFirstIndex (fastSlotExponent g (fastOmega S) ν
        ((fastSlotEquiv g).symm ((fastSlotEquiv g) invSlot)).1) = r
      rw [Equiv.symm_apply_apply]
      exact fastPoleInverseFirst_direct g ν
    have hInvPos : 0 < e tInv ⟨r, by omega⟩ := by
      change 0 < fastSlotExponent g (fastOmega S) ν
        ((fastSlotEquiv g).symm ((fastSlotEquiv g) invSlot)).1
        ⟨r, by omega⟩
      rw [Equiv.symm_apply_apply]
      change 0 < F.coefficient g.ratioNode ⟨r, by omega⟩
      simpa [r] using g.retirement_pos
    have hCoeff : ∀ t (ht : flagFirstIndex (e t) < m) (l : Fin m),
        flagFirstIndex (e t) < l.val →
          |e t l| ≤ X * e t ⟨flagFirstIndex (e t), ht⟩ := by
      intro t ht l hfl
      let f := flagFirstIndex (e t)
      let i : Fin m := ⟨f, ht⟩
      have hexpPos : 0 < exponentOfCoordinates m (e t) :=
        fastSlot_exponent_pos g (fastOmega_pos S) hν ((fastSlotEquiv g).symm t)
      have hfpos : 0 < e t i := flagFirstIndex_pos hexpPos
      have hEW : 4 * ∑ q : Fin m,
          |if q = i then 0 else e t q / e t i| ≤ X := by
        simpa [X, e, f, i] using fastExtraWeight_bound_direct g ν hν t ht
      have hnot : l ≠ i := by
        intro heq
        have hval : l.val = f := by simpa [i] using congrArg Fin.val heq
        have hfl' : f < l.val := hfl
        omega
      have hsingle := Finset.single_le_sum
        (s := Finset.univ)
        (f := fun q : Fin m => |if q = i then 0 else e t q / e t i|)
        (fun q hq => abs_nonneg _)
        (Finset.mem_univ l)
      have hterm : |e t l / e t i| ≤
          ∑ q : Fin m, |if q = i then 0 else e t q / e t i| := by
        simpa [hnot] using hsingle
      have hfour : 4 * |e t l / e t i| ≤ X := by
        calc
          4 * |e t l / e t i| ≤ 4 *
              ∑ q : Fin m, |if q = i then 0 else e t q / e t i| :=
                mul_le_mul_of_nonneg_left hterm (by norm_num)
          _ ≤ X := hEW
      have hratio : |e t l / e t i| ≤ X := by nlinarith
      have hratio' : |e t l| / e t i ≤ X := by
        simpa [abs_div, abs_of_pos hfpos] using hratio
      have hscaled := (div_le_iff₀ hfpos).1 hratio'
      simpa [e, i] using hscaled
    have hmatchesRaw :
        (∀ t, ¬ flagFirstIndex (e t) < j → β t = 0) ∧
        ∀ l : Fin j, ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          (β t : ℝ) * e t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l := by
      change (∀ t, ¬ flagFirstIndex (e t) < j → β t = 0) ∧
        ∀ l : Fin j, ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          (β t : ℝ) * e t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l
      exact hmatches
    have hden : e tInv ⟨r, by omega⟩ = c := by
      change fastSlotExponent g (fastOmega S) ν
        ((fastSlotEquiv g).symm ((fastSlotEquiv g) invSlot)).1
        ⟨r, by omega⟩ = c
      rw [Equiv.symm_apply_apply]
      change F.coefficient g.ratioNode g.retirementNode =
        F.coefficient g.ratioNode g.retirementNode
      rfl
    have htri := matched_inverse_domination e
      (fun t => fastSlot_exponent_pos g (fastOmega_pos S) hν ((fastSlotEquiv g).symm t))
      hj hrj α β X hX tInv hfirst hmatchesRaw hCoeff hInvPos
    rw [hden] at htri
    simpa [Kf, X, r] using htri

end Hilbert16.MixedLayers
