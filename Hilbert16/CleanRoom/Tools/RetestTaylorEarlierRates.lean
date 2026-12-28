import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The discarded earlier rates of the actual displayed Taylor tree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Hilbert16.Blueprint
variable {m d : ℕ}

/-- A Taylor term has no rate at the already extracted nodes. -/
def TaylorTerm.EarlierRatesZero (s : ℕ) (τ : TaylorTerm m d) : Prop :=
  ∀ j : Fin m, j.val < s → τ.rate j = 0

namespace TaylorSeries

def EarlierRatesZero (s : ℕ) (X : TaylorSeries m d) : Prop := ∀ p ∈ X, TaylorTerm.EarlierRatesZero s p.2

theorem earlierRatesZero_one (s : ℕ) : EarlierRatesZero s (one : TaylorSeries m d) := by
  intro p hp j hj
  rw [one,List.mem_singleton] at hp
  subst p
  rfl

theorem EarlierRatesZero.mono {s t : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero t X) (le : s ≤ t) : EarlierRatesZero s X :=
  fun p hp j hj => h p hp j (lt_of_lt_of_le hj le)

theorem EarlierRatesZero.mul {s : ℕ} {X Y : TaylorSeries m d} (hX : EarlierRatesZero s X) (hY : EarlierRatesZero s Y) :
    EarlierRatesZero s (mul X Y) := by
  intro p hp j hj
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  change x.2.rate j + y.2.rate j = 0
  rw [hX x hx j hj,hY y hy j hj,zero_add]

theorem EarlierRatesZero.truncate {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (M : ℝ) :
    EarlierRatesZero s (truncate M X) := fun p hp => h p (List.mem_of_mem_filter hp)

theorem EarlierRatesZero.mulTrunc {s : ℕ} {X Y : TaylorSeries m d} (hX : EarlierRatesZero s X) (hY : EarlierRatesZero s Y) (M : ℝ) :
    EarlierRatesZero s (mulTrunc M X Y) := (hX.mul hY).truncate M

theorem EarlierRatesZero.smul {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (c : ℂ) :
    EarlierRatesZero s (smul c X) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem EarlierRatesZero.shift {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (a : ℝ) :
    EarlierRatesZero s (shift a X) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem EarlierRatesZero.append {s : ℕ} {X Y : TaylorSeries m d} (hX : EarlierRatesZero s X) (hY : EarlierRatesZero s Y) :
    EarlierRatesZero s (X++Y) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hX p h
  · exact hY p h

theorem EarlierRatesZero.powTrunc {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (M : ℝ) (j : ℕ) :
    EarlierRatesZero s (powTrunc M X j) := by
  induction j with
  | zero => exact earlierRatesZero_one s
  | succ j ih => exact ih.mulTrunc h M

theorem EarlierRatesZero.expSubOne {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (M : ℝ) :
    EarlierRatesZero s (expSubOne M X) := by
  intro p hp
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  exact ((h.powTrunc M (j+1)).smul _) p hj

theorem EarlierRatesZero.expTrunc {s : ℕ} {X : TaylorSeries m d} (h : EarlierRatesZero s X) (M : ℝ) :
    EarlierRatesZero s (expTrunc M X) := (earlierRatesZero_one s).append (h.expSubOne M)

end TaylorSeries

namespace BandExpansion
open TaylorSeries
variable {k : ℕ} (F : FlagSignature m k) (K : BandChildren m d)

theorem factorSeries_earlierRatesZero (s : ℕ) (l : Fin m) (α : Space d) : EarlierRatesZero s (factorSeries K l α) := by
  intro p hp j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  rfl

theorem backgroundIncrement_earlierRatesZero (s : ℕ) (l : Fin m) : EarlierRatesZero s (backgroundIncrement K l) := by
  intro p hp j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  rfl

theorem rateDifference_earlierRatesZero (M : ℝ) (l : Fin m) :
    EarlierRatesZero (l.val+1) (rateDifference F K M l) := by
  induction h : m-l.val using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    rw [rateDifference]
    split_ifs with free
    · intro p hp; exact False.elim (List.not_mem_nil hp)
    · apply EarlierRatesZero.mulTrunc
      · intro p hp j hj
        rw [List.mem_singleton] at hp
        subst p
        change -F.coefficient l j = 0
        rw [F.triangular l j (Nat.le_of_lt_succ hj),neg_zero]
      · apply EarlierRatesZero.expSubOne
        apply EarlierRatesZero.append
        · intro p hp
          obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hp
          split_ifs at hq with lt
          · have smaller : m-q.1.val < s := by rw [← h]; have := q.1.isLt; omega
            exact (((ih _ smaller q.1 rfl).smul _).mono (by omega)) p hq
          · exact False.elim (List.not_mem_nil hq)
        · exact backgroundIncrement_earlierRatesZero K _ _

theorem backgroundFactor_earlierRatesZero (s : ℕ) (M : ℝ) (τ : TaylorTerm m d) (l : Fin m) :
    EarlierRatesZero s (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split_ifs
  · exact earlierRatesZero_one s
  · exact ((backgroundIncrement_earlierRatesZero K s l).smul _).expTrunc M

private theorem factorFold_earlierRatesZero (s : ℕ) : ∀ fs : List (Fin m × Space d),
    EarlierRatesZero s (fs.foldr (fun f acc => mul (factorSeries K f.1 f.2) acc) one) := by
  intro fs
  induction fs with
  | nil => exact earlierRatesZero_one s
  | cons f fs ih => exact (factorSeries_earlierRatesZero K s f.1 f.2).mul ih

private theorem backgroundFold_earlierRatesZero (s : ℕ) (M : ℝ) (τ : TaylorTerm m d) : ∀ js : List (Fin m),
    EarlierRatesZero s (js.foldr (fun l acc => mulTrunc M (backgroundFactor K M τ l) acc) one) := by
  intro js
  induction js with
  | nil => exact earlierRatesZero_one s
  | cons j js ih => exact (backgroundFactor_earlierRatesZero K s M τ j).mulTrunc ih M

/-- Each new term forgets all rates through the extracted band. Its
new dependent scale factors use only strictly later triangular rows. -/
theorem expandTerm_earlierRatesZero (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) :
    EarlierRatesZero (d+1) (expandTerm F K hd M τ) := by
  unfold expandTerm
  apply EarlierRatesZero.truncate
  apply EarlierRatesZero.shift
  apply EarlierRatesZero.mul
  · intro p hp j hj
    rw [List.mem_singleton] at hp
    subst p
    change (if d < j.val then τ.rate j else 0) = 0
    rw [if_neg (by omega)]
  · apply EarlierRatesZero.mul
    · exact factorFold_earlierRatesZero K _ _
    · apply EarlierRatesZero.mulTrunc
      · exact backgroundFold_earlierRatesZero K _ _ τ _
      · apply EarlierRatesZero.expTrunc
        intro p hp
        obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hp
        split_ifs at hl with later
        · exact (((rateDifference_earlierRatesZero F K _ l).smul _).mono (by omega)) p hl
        · exact False.elim (List.not_mem_nil hl)

theorem childTerms_earlierRatesZero (K : ℝ → BandChildren m d) (kidShift : TaylorTerm m d → ℝ)
    (hd : d < m) (a : ℝ) (terms : List (TaylorTerm m d)) :
    ∀ τ ∈ childTerms F K kidShift hd a terms, TaylorTerm.EarlierRatesZero (d+1) τ := by
  intro τ hτ
  obtain ⟨old,_,ht⟩ := List.mem_flatMap.mp hτ
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact expandTerm_earlierRatesZero F (K _) hd _ old p (List.mem_of_mem_filter hp)

end BandExpansion

variable {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b)

/-- Every actual term in a depth-d prefix has zero rates at all
already extracted original nodes. -/
theorem labelTerms_earlierRatesZero (γ : Space m) (sign : Bool) (d : ℕ) (hd : d ≤ m) (α : Space d) :
    ∀ τ ∈ labelTerms C γ sign d hd α, TaylorTerm.EarlierRatesZero d τ := by
  cases d with
  | zero => intro τ h j hj; omega
  | succ d =>
    exact BandExpansion.childTerms_earlierRatesZero F (fun M => coreChildren C sign d hd M)
      (coreKidShift C sign d hd) hd (α (Fin.last d)) (labelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α))

#print axioms BandExpansion.expandTerm_earlierRatesZero
#print axioms labelTerms_earlierRatesZero

end Hilbert16.ExponentialMonomial
