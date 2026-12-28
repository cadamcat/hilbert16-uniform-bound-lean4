import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
/-!
# Exponent bounds of the band expansion

Every exponent of a band expansion is at least the extracted exponent plus a
lower bound of the background-atlas children that occur, independently of the
cutoff. The child exponents of a fixed list of terms are therefore finite
below every ceiling.
Source: 04-calculus.tex:245–277 (finite coefficient rules).
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m : ℕ}

namespace TaylorSeries

variable {d : ℕ}

/-- Every exponent is at least `L`. -/
def LowerBound (L : ℝ) (x : TaylorSeries m d) : Prop := ∀ p ∈ x, L ≤ p.1

theorem LowerBound.mono {L L' : ℝ} {x : TaylorSeries m d} (h : L' ≤ L) (hx : LowerBound L x) :
    LowerBound L' x := fun p hp => h.trans (hx p hp)

theorem lowerBound_nil (L : ℝ) : LowerBound L ([] : TaylorSeries m d) := fun _ h => by cases h

theorem lowerBound_one : LowerBound 0 (one : TaylorSeries m d) := by
  intro p hp
  simp only [one, List.mem_singleton] at hp
  subst hp
  exact le_rfl

theorem lowerBound_append {L : ℝ} {x y : TaylorSeries m d} (hx : LowerBound L x)
    (hy : LowerBound L y) : LowerBound L (x ++ y) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem lowerBound_flatMap {α : Type} {L : ℝ} (l : List α) (f : α → TaylorSeries m d)
    (hf : ∀ a ∈ l, LowerBound L (f a)) : LowerBound L (l.flatMap f) := by
  intro p hp
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
  exact hf a ha p hp

theorem mem_mul {x y : TaylorSeries m d} {p : ℝ × TaylorTerm m d} (hp : p ∈ mul x y) :
    ∃ p₁ ∈ x, ∃ p₂ ∈ y, p.1 = p₁.1 + p₂.1 := by
  obtain ⟨p₁, h₁, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨p₂, h₂, rfl⟩ := List.mem_map.mp hp
  exact ⟨p₁, h₁, p₂, h₂, rfl⟩

theorem lowerBound_mul {L L' : ℝ} {x y : TaylorSeries m d} (hx : LowerBound L x)
    (hy : LowerBound L' y) : LowerBound (L + L') (mul x y) := by
  intro p hp
  obtain ⟨p₁, h₁, p₂, h₂, he⟩ := mem_mul hp
  rw [he]
  exact add_le_add (hx p₁ h₁) (hy p₂ h₂)

theorem lowerBound_truncate {L M : ℝ} {x : TaylorSeries m d} (hx : LowerBound L x) :
    LowerBound L (truncate M x) := fun p hp => hx p (List.mem_of_mem_filter hp)

theorem lowerBound_mulTrunc {L L' M : ℝ} {x y : TaylorSeries m d} (hx : LowerBound L x)
    (hy : LowerBound L' y) : LowerBound (L + L') (mulTrunc M x y) :=
  lowerBound_truncate (lowerBound_mul hx hy)

theorem lowerBound_smul {L : ℝ} (c : ℂ) {x : TaylorSeries m d} (hx : LowerBound L x) :
    LowerBound L (smul c x) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hx q hq

theorem lowerBound_shift {L : ℝ} (e : ℝ) {x : TaylorSeries m d} (hx : LowerBound L x) :
    LowerBound (L + e) (shift e x) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  show L + e ≤ q.1 + e
  linarith [hx q hq]

theorem lowerBound_powTrunc {M : ℝ} {x : TaylorSeries m d} (hx : LowerBound 0 x) :
    ∀ n, LowerBound 0 (powTrunc M x n)
  | 0 => lowerBound_one
  | n + 1 => by
    have h := lowerBound_mulTrunc (M := M) (lowerBound_powTrunc (M := M) hx n) hx
    rw [zero_add] at h
    exact h

theorem lowerBound_expSubOne {M : ℝ} {x : TaylorSeries m d} (hx : LowerBound 0 x) :
    LowerBound 0 (expSubOne M x) :=
  lowerBound_flatMap _ _ fun n _ => lowerBound_smul _ (lowerBound_powTrunc hx (n + 1))

theorem lowerBound_expTrunc {M : ℝ} {x : TaylorSeries m d} (hx : LowerBound 0 x) :
    LowerBound 0 (expTrunc M x) :=
  lowerBound_append lowerBound_one (lowerBound_expSubOne hx)

end TaylorSeries

namespace BandExpansion

open TaylorSeries

variable {k : ℕ} (F : FlagSignature m k) {d : ℕ}

theorem backgroundIncrement_lowerBound (K : BandChildren m d) (l : Fin m) :
    LowerBound 0 (backgroundIncrement K l) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  have := (List.mem_filter.mp ha).2
  simp only [decide_eq_true_eq] at this
  exact this.le

theorem rateDifference_lowerBound (K : BandChildren m d) (M : ℝ) :
    ∀ l : Fin m, LowerBound 0 (rateDifference F K M l) := by
  intro l
  induction hl : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference]
    split_ifs with hfree
    · exact lowerBound_nil 0
    · have hinner : LowerBound 0
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then
              TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
            else []) ++ backgroundIncrement K l) := by
        refine lowerBound_append (lowerBound_flatMap _ _ fun q _ => ?_)
          (backgroundIncrement_lowerBound K l)
        split_ifs with hq
        · exact lowerBound_smul _ (ih (m - q.1.val) (by omega) q.1 rfl)
        · exact lowerBound_nil 0
      have hZ : LowerBound 0 ([(0, dependentScale F l)] : TaylorSeries m (d + 1)) := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact le_rfl
      simpa using lowerBound_mulTrunc (M := M) hZ (lowerBound_expSubOne hinner)

theorem factorSeries_lowerBound (K : BandChildren m d) (l : Fin m) (α : Space d) (L : ℝ)
    (hL : ∀ c ∈ K.kids l α, L ≤ c) : LowerBound L (factorSeries K l α) := by
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact hL c (Finset.mem_toList.mp hc)

/-- The factors product of one term is bounded below by the sum of the bounds of its
factors. -/
theorem factors_lowerBound (K : BandChildren m d) (bound : Fin m → Space d → ℝ)
    (hbound : ∀ l α, ∀ c ∈ K.kids l α, bound l α ≤ c) :
    ∀ fs : List (Fin m × Space d),
      LowerBound ((fs.map fun f => bound f.1 f.2).sum)
        (fs.foldr (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc) TaylorSeries.one)
  | [] => by simpa using lowerBound_one
  | f :: fs => by
    simpa only [List.foldr_cons, List.map_cons, List.sum_cons] using
      lowerBound_mul (factorSeries_lowerBound K f.1 f.2 _ (hbound f.1 f.2))
        (factors_lowerBound K bound hbound fs)

theorem backgroundFactor_lowerBound (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (l : Fin m) : LowerBound 0 (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split_ifs
  · exact lowerBound_one
  · exact lowerBound_expTrunc (lowerBound_smul _ (backgroundIncrement_lowerBound K l))

theorem backgrounds_lowerBound (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d) :
    ∀ ls : List (Fin m), LowerBound 0 (ls.foldr
      (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc)
      TaylorSeries.one)
  | [] => lowerBound_one
  | l :: ls => by
    simpa only [List.foldr_cons, add_zero] using
      lowerBound_mulTrunc (M := M) (backgroundFactor_lowerBound K M τ l)
        (backgrounds_lowerBound K M τ ls)

/-- Every exponent of a band expansion is at least the extracted exponent plus
the sum of the children bounds of the term's factors. -/
theorem expandTerm_lowerBound (K : BandChildren m d) (hd : d < m) (M : ℝ)
    (τ : TaylorTerm m d) (bound : Fin m → Space d → ℝ)
    (hbound : ∀ l α, ∀ c ∈ K.kids l α, bound l α ≤ c) :
    LowerBound ((τ.factors.map fun f => bound f.1 f.2).sum + τ.rate ⟨d, hd⟩)
      (expandTerm F K hd M τ) := by
  unfold expandTerm
  refine lowerBound_truncate (lowerBound_shift _ ?_)
  have hbase : LowerBound 0 ([(0, baseTerm τ)] : TaylorSeries m (d + 1)) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  have hrates : LowerBound 0 (TaylorSeries.expTrunc
      (M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent
        (τ.factors.foldr (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc)
          TaylorSeries.one)))
      ((List.finRange m).flatMap fun l =>
        if d < l.val then
          TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K
            (M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent
              (τ.factors.foldr (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc)
                TaylorSeries.one))) l)
        else [])) := by
    refine lowerBound_expTrunc (lowerBound_flatMap _ _ fun l _ => ?_)
    split_ifs
    · exact lowerBound_smul _ (rateDifference_lowerBound F K _ l)
    · exact lowerBound_nil 0
  simpa using lowerBound_mul hbase (lowerBound_mul (factors_lowerBound K bound hbound τ.factors)
    (lowerBound_mulTrunc (backgrounds_lowerBound K _ τ (List.finRange m)) hrates))

end BandExpansion

end Hilbert16.ExponentialMonomial
