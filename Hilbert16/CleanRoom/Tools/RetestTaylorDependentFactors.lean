import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Background factors of the displayed monomial involve only dependent nodes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Set Hilbert16.Blueprint

variable {m k : ℕ} (F : FlagSignature m k)

/-- A term uses free scales as rates, while its background factors and
background exponential powers refer only to dependent scales. -/
def TaylorTerm.DependentFactors {d : ℕ} (τ : TaylorTerm m d) : Prop :=
  (∀ f ∈ τ.factors, f.1 ∉ range F.freeNode) ∧
  ∀ l, τ.background l ≠ 0 → l ∉ range F.freeNode

namespace TaylorTerm
variable {d : ℕ} {τ σ : TaylorTerm m d}

theorem dependentFactors_one : DependentFactors F (one : TaylorTerm m d) := by
  simp [DependentFactors,one]

theorem dependentFactors_monomial (γ : Space m) : DependentFactors F (monomial (d := d) γ) := by
  simp [DependentFactors,monomial]

theorem dependentFactors_factor {l : Fin m} (dep : l ∉ range F.freeNode) (α : Space d) :
    DependentFactors F (factor l α) := by
  constructor
  · intro f hf
    have eq : f = (l,α) := List.mem_singleton.mp hf
    rw [eq]
    exact dep
  · simp [factor]

theorem DependentFactors.mul (hτ : DependentFactors F τ) (hσ : DependentFactors F σ) :
    DependentFactors F (τ.mul σ) := by
  constructor
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hτ.1 l h
    · exact hσ.1 l h
  · intro l h
    by_contra free
    have zτ : τ.background l = 0 := by by_contra h; exact hτ.2 l h free
    have zσ : σ.background l = 0 := by by_contra h; exact hσ.2 l h free
    exact h (show τ.background l + σ.background l = 0 from by rw [zτ,zσ,zero_add])

theorem DependentFactors.smul (h : DependentFactors F τ) (c : ℂ) : DependentFactors F (τ.smul c) := h

end TaylorTerm

namespace TaylorSeries
variable {d : ℕ}

def DependentFactors (X : TaylorSeries m d) : Prop := ∀ p ∈ X, TaylorTerm.DependentFactors F p.2

theorem dependentFactors_one : DependentFactors F (one : TaylorSeries m d) := by
  intro p hp
  rw [one,List.mem_singleton] at hp
  subst p
  exact TaylorTerm.dependentFactors_one F

theorem DependentFactors.mul {X Y : TaylorSeries m d} (hX : DependentFactors F X) (hY : DependentFactors F Y) :
    DependentFactors F (mul X Y) := by
  intro p hp
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact (hX x hx).mul F (hY y hy)

theorem DependentFactors.truncate {X : TaylorSeries m d} (h : DependentFactors F X) (M : ℝ) :
    DependentFactors F (truncate M X) := fun p hp => h p (List.mem_of_mem_filter hp)

theorem DependentFactors.mulTrunc {X Y : TaylorSeries m d} (hX : DependentFactors F X) (hY : DependentFactors F Y) (M : ℝ) :
    DependentFactors F (mulTrunc M X Y) := (hX.mul F hY).truncate F M

theorem DependentFactors.smul {X : TaylorSeries m d} (h : DependentFactors F X) (c : ℂ) :
    DependentFactors F (smul c X) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact (h q hq).smul F c

theorem DependentFactors.shift {X : TaylorSeries m d} (h : DependentFactors F X) (a : ℝ) :
    DependentFactors F (shift a X) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem DependentFactors.append {X Y : TaylorSeries m d} (hX : DependentFactors F X) (hY : DependentFactors F Y) :
    DependentFactors F (X++Y) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hX p h
  · exact hY p h

theorem DependentFactors.powTrunc {X : TaylorSeries m d} (h : DependentFactors F X) (M : ℝ) (j : ℕ) :
    DependentFactors F (powTrunc M X j) := by
  induction j with
  | zero => exact dependentFactors_one F
  | succ j ih => exact ih.mulTrunc F h M

theorem DependentFactors.expSubOne {X : TaylorSeries m d} (h : DependentFactors F X) (M : ℝ) :
    DependentFactors F (expSubOne M X) := by
  intro p hp
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  exact ((h.powTrunc F M (j+1)).smul F _) p hj

theorem DependentFactors.expTrunc {X : TaylorSeries m d} (h : DependentFactors F X) (M : ℝ) :
    DependentFactors F (expTrunc M X) := (dependentFactors_one F).append F (h.expSubOne F M)

end TaylorSeries

namespace BandExpansion
open TaylorSeries
variable {d : ℕ} (K : BandChildren m d)

theorem factorSeries_dependentFactors {l : Fin m} (dep : l ∉ range F.freeNode) (α : Space d) :
    DependentFactors F (factorSeries K l α) := by
  intro p hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.dependentFactors_factor F dep _

theorem backgroundIncrement_dependentFactors {l : Fin m} (dep : l ∉ range F.freeNode) :
    DependentFactors F (backgroundIncrement K l) := by
  intro p hp
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  exact TaylorTerm.dependentFactors_factor F dep _

theorem dependentScale_dependentFactors {l : Fin m} (dep : l ∉ range F.freeNode) :
    TaylorTerm.DependentFactors F (dependentScale F (d := d) l) := by
  constructor
  · simp [dependentScale]
  · intro j h
    have eq : j = l := by by_contra ne; exact h (by simp [dependentScale,Pi.single_apply,ne])
    rwa [eq]

/-- The actual triangular recursion can create dependent background
powers and factors only at dependent nodes. -/
theorem rateDifference_dependentFactors (M : ℝ) (l : Fin m) : DependentFactors F (rateDifference F K M l) := by
  induction h : m-l.val using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    rw [rateDifference]
    split_ifs with free
    · intro p hp; exact False.elim (List.not_mem_nil hp)
    · apply DependentFactors.mulTrunc F
      · intro p hp
        rw [List.mem_singleton] at hp
        subst p
        exact dependentScale_dependentFactors F free
      · apply DependentFactors.expSubOne F
        apply DependentFactors.append F
        · intro p hp
          obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hp
          split_ifs at hq with lt
          · have smaller : m-q.1.val < s := by rw [← h]; have := q.1.isLt; omega
            exact ((ih _ smaller q.1 rfl).smul F _) p hq
          · exact False.elim (List.not_mem_nil hq)
        · exact backgroundIncrement_dependentFactors F K free

theorem backgroundFactor_dependentFactors (M : ℝ) {τ : TaylorTerm m d}
    (h : TaylorTerm.DependentFactors F τ) (l : Fin m) : DependentFactors F (backgroundFactor K M τ l) := by
  unfold backgroundFactor
  split_ifs with hz
  · exact dependentFactors_one F
  · exact ((backgroundIncrement_dependentFactors F K (h.2 l hz)).smul F _).expTrunc F M

private theorem factorFold_dependentFactors : ∀ fs : List (Fin m × Space d),
    (∀ f ∈ fs, f.1 ∉ range F.freeNode) → DependentFactors F
      (fs.foldr (fun f acc => mul (factorSeries K f.1 f.2) acc) one) := by
  intro fs
  induction fs with
  | nil => intro _; exact dependentFactors_one F
  | cons f fs ih =>
    intro h
    exact (factorSeries_dependentFactors F K (h f (List.mem_cons_self ..)) f.2).mul F
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private theorem backgroundFold_dependentFactors (M : ℝ) {τ : TaylorTerm m d}
    (h : TaylorTerm.DependentFactors F τ) : ∀ js : List (Fin m),
      DependentFactors F (js.foldr (fun l acc => mulTrunc M (backgroundFactor K M τ l) acc) one) := by
  intro js
  induction js with
  | nil => exact dependentFactors_one F
  | cons j js ih => exact (backgroundFactor_dependentFactors F K M h j).mulTrunc F ih M

/-- The actual next-band expansion preserves dependent-only factors,
including each contribution at a negative extracted exponent. -/
theorem expandTerm_dependentFactors (hd : d < m) (M : ℝ) {τ : TaylorTerm m d}
    (h : TaylorTerm.DependentFactors F τ) : DependentFactors F (expandTerm F K hd M τ) := by
  unfold expandTerm
  apply DependentFactors.truncate F
  apply DependentFactors.shift F
  apply DependentFactors.mul F
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨by simp [baseTerm], h.2⟩
  · apply DependentFactors.mul F
    · exact factorFold_dependentFactors F K τ.factors h.1
    · apply DependentFactors.mulTrunc F
      · exact backgroundFold_dependentFactors F K _ h _
      · apply DependentFactors.expTrunc F
        intro p hp
        obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hp
        split_ifs at hl with later
        · exact ((rateDifference_dependentFactors F K _ l).smul F _) p hl
        · exact False.elim (List.not_mem_nil hl)

/-- Extracting one coefficient keeps this term invariant. -/
theorem childTerms_dependentFactors (K : ℝ → BandChildren m d) (kidShift : TaylorTerm m d → ℝ)
    (hd : d < m) (c : ℝ) (terms : List (TaylorTerm m d))
    (h : ∀ τ ∈ terms, TaylorTerm.DependentFactors F τ) :
    ∀ τ ∈ childTerms F K kidShift hd c terms, TaylorTerm.DependentFactors F τ := by
  intro τ hτ
  obtain ⟨old,ho,ht⟩ := List.mem_flatMap.mp hτ
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  exact expandTerm_dependentFactors F (K _) hd _ (h old ho) a (List.mem_of_mem_filter ha)

end BandExpansion

variable {Tag : Type} {n : ℕ} {b : Space n} (C : PacketCore Tag F n b)

/-- Every term of the actual displayed monomial tree uses only
dependent background factors and background exponential powers. -/
theorem labelTerms_dependentFactors (γ : Space m) (sign : Bool) :
    ∀ (d : ℕ) (hd : d ≤ m) (α : Space d) τ, τ ∈ labelTerms C γ sign d hd α → TaylorTerm.DependentFactors F τ := by
  intro d
  induction d with
  | zero =>
    intro hd α τ h
    change τ ∈ [TaylorTerm.monomial γ] at h
    rw [List.mem_singleton] at h
    subst τ
    exact TaylorTerm.dependentFactors_monomial F γ
  | succ d ih =>
    intro hd α τ h
    exact BandExpansion.childTerms_dependentFactors F (fun M => coreChildren C sign d hd M)
      (coreKidShift C sign d hd) hd (α (Fin.last d)) (labelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α))
      (fun t ht => ih _ _ _ ht) τ h

#print axioms BandExpansion.rateDifference_dependentFactors
#print axioms labelTerms_dependentFactors

end Hilbert16.ExponentialMonomial
