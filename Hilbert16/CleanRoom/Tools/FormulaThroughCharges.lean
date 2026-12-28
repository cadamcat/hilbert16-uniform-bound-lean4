import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.WidthTerms
import Hilbert16.Retest.PrefixSupport
/-! # Collected divisors under ordinary coordinate transport

A transported coordinate or inverse differential coefficient has
only nonnegative-order factors. Distributing each arithmetic product
therefore adds only nonnegative exponents to its original collected
monomial. Analytic arguments and independent jets retain their own
arithmetic boundaries. Source: `05-elimination.tex:264–281,283–316,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Filter Set

open private coordinates_add from Hilbert16.CleanRoom.Calculus.RetestSeries

variable {d n m k : ℕ}

private theorem mem_outer_mul {f g : PacketFormula d n m k} {γ : Space m} :
    γ ∈ (f.mul g).outerTerms ↔ ∃ α ∈ f.outerTerms, ∃ β ∈ g.outerTerms, γ = α+β := by
  simp only [outerTerms,products,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨a.1,⟨a,ha,rfl⟩,b.1,⟨b,hb,rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨joinTerm a b,⟨a,ha, b,hb,rfl⟩,rfl⟩

private theorem outer_add (f g : PacketFormula d n m k) :
    (f.add g).outerTerms = f.outerTerms ++ g.outerTerms := by simp [outerTerms,products]

private theorem nn_add {α β : Space m} (ha : 0 ≤ exponentOfCoordinates m α) (hb : 0 ≤ exponentOfCoordinates m β) :
    0 ≤ exponentOfCoordinates m (α+β) := by
  have read : exponentOfCoordinates m (α+β) = exponentOfCoordinates m α + exponentOfCoordinates m β := by
    apply (exponentCoordinateEquiv m).symm.injective
    change exponentCoordinates m (exponentOfCoordinates m (α+β)) =
      exponentCoordinates m (exponentOfCoordinates m α + exponentOfCoordinates m β)
    simp only [coordinates_add,exponentCoordinates_ofCoordinates]
  rw [read]
  exact add_nonneg ha hb

/-- The extra differential coefficients add no negative outer
exponents. Their inner expressions are nonnegative or belong to
the differentiated operand's own boundary. -/
theorem inverseDirectional_exponents (coef : Fin (n+k) → PacketFormula d n m k)
    (f : PacketFormula d n m k)
    (positive : ∀ i γ, γ ∈ (coef i).exponents → 0 ≤ exponentOfCoordinates m γ) :
    (∀ γ ∈ (inverseDirectional coef f).outerTerms, 0 ≤ exponentOfCoordinates m γ) ∧
    (∀ γ ∈ (inverseDirectional coef f).innerExponents,
      0 ≤ exponentOfCoordinates m γ ∨ γ ∈ f.exponents) := by
  have derivative (i : Fin (n+k)) : (inputDerivative i f).outerTerms = [0] ∧
      (inputDerivative i f).innerExponents = f.exponents := by
    induction i using Fin.addCases <;>
      simp only [inputDerivative,Fin.addCases_left,Fin.addCases_right,outerTerms,products,List.map_singleton,innerExponents,exponents, and_true]
  have fold (l : List (PacketFormula d n m k))
      (all : ∀ term ∈ l, (∀ γ ∈ term.outerTerms, 0 ≤ exponentOfCoordinates m γ) ∧
        (∀ γ ∈ term.innerExponents, 0 ≤ exponentOfCoordinates m γ ∨ γ ∈ f.exponents)) :
      (∀ γ ∈ (l.foldr PacketFormula.add (.const 0)).outerTerms, 0 ≤ exponentOfCoordinates m γ) ∧
      (∀ γ ∈ (l.foldr PacketFormula.add (.const 0)).innerExponents,
        0 ≤ exponentOfCoordinates m γ ∨ γ ∈ f.exponents) := by
    induction l with
    | nil => simp [outerTerms,products,innerExponents,exponentOfCoordinates_zero]
    | cons h t ih =>
      obtain ⟨out,inner⟩ := all h List.mem_cons_self
      obtain ⟨out',inner'⟩ := ih (fun g hg => all g (List.mem_cons_of_mem _ hg))
      constructor
      · intro γ mem
        rw [List.foldr_cons,outer_add] at mem
        exact (List.mem_append.mp mem).elim (out γ) (out' γ)
      · intro γ mem
        rw [List.foldr_cons,innerExponents] at mem
        exact (List.mem_append.mp mem).elim (inner γ) (inner' γ)
  apply fold
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  constructor
  · intro γ mem
    obtain ⟨α,ha,β,hb,rfl⟩ := mem_outer_mul.mp mem
    rw [(derivative i).1] at hb
    obtain rfl := List.mem_singleton.mp hb
    rw [add_zero]
    exact positive i α (List.mem_append_left _ ha)
  · intro γ mem
    rw [innerExponents,(derivative i).2] at mem
    exact (List.mem_append.mp mem).elim
      (fun h => Or.inl (positive i γ (List.mem_append_right _ h))) Or.inr

variable {d' n' k' : ℕ}

/-- Every outer term of the transported expression is a collected
old outer term plus a nonnegative-order exponent. Every new inner
term is either nonnegative or has the same relation to an old inner
term. -/
theorem through_exponent_dominance (base : Fin d → PacketFormula d' n' m k')
    (ord : Fin n → PacketFormula d' n' m k') (inverse : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k')
    (basePos : ∀ i γ, γ ∈ (base i).exponents → 0 ≤ exponentOfCoordinates m γ)
    (ordPos : ∀ i γ, γ ∈ (ord i).exponents → 0 ≤ exponentOfCoordinates m γ)
    (invPos : ∀ i j γ, γ ∈ (inverse i j).exponents → 0 ≤ exponentOfCoordinates m γ)
    (f : PacketFormula d n m k) :
    (∀ γ ∈ (through base ord inverse f).outerTerms,
      ∃ δ ∈ f.outerTerms, ∃ ε : Space m, γ = δ+ε ∧ 0 ≤ exponentOfCoordinates m ε) ∧
    (∀ γ ∈ (through base ord inverse f).innerExponents,
      0 ≤ exponentOfCoordinates m γ ∨
        ∃ δ ∈ f.innerExponents, ∃ ε : Space m, γ = δ+ε ∧ 0 ≤ exponentOfCoordinates m ε) := by
  induction f with
  | base i =>
    exact ⟨fun γ h => ⟨0,by simp [outerTerms,products],γ,by simp,basePos i γ (List.mem_append_left _ h)⟩,
      fun γ h => Or.inl (basePos i γ (List.mem_append_right _ h))⟩
  | ordinary i =>
    exact ⟨fun γ h => ⟨0,by simp [outerTerms,products],γ,by simp,ordPos i γ (List.mem_append_left _ h)⟩,
      fun γ h => Or.inl (ordPos i γ (List.mem_append_right _ h))⟩
  | const _ | monomial _ =>
    refine ⟨fun γ h => ⟨γ,h,0,by simp,by rw [exponentOfCoordinates_zero]⟩,?_⟩
    simp [through,innerExponents]
  | add f g hf hg =>
    refine ⟨?_,?_⟩
    · intro γ mem
      change γ ∈ ((through base ord inverse f).add (through base ord inverse g)).outerTerms at mem
      rw [outer_add] at mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨δ,hd,ε,hε,pos⟩ := hf.1 γ left
        rw [outer_add]
        exact ⟨δ,List.mem_append_left _ hd,ε,hε,pos⟩
      · obtain ⟨δ,hd,ε,hε,pos⟩ := hg.1 γ right
        rw [outer_add]
        exact ⟨δ,List.mem_append_right _ hd,ε,hε,pos⟩
    · intro γ mem
      rcases List.mem_append.mp mem with left | right
      · rcases hf.2 γ left with pos | ⟨δ,hd,ε,hε,pos⟩
        · exact Or.inl pos
        · exact Or.inr ⟨δ,List.mem_append_left _ hd,ε,hε,pos⟩
      · rcases hg.2 γ right with pos | ⟨δ,hd,ε,hε,pos⟩
        · exact Or.inl pos
        · exact Or.inr ⟨δ,List.mem_append_right _ hd,ε,hε,pos⟩
  | mul f g hf hg =>
    refine ⟨?_,?_⟩
    · intro γ mem
      obtain ⟨α,ha,β,hb,rfl⟩ := mem_outer_mul.mp mem
      obtain ⟨δ,dmem,ε,he,pos⟩ := hf.1 α ha
      obtain ⟨δ',dmem',ε',he',pos'⟩ := hg.1 β hb
      refine ⟨δ+δ',mem_outer_mul.mpr ⟨δ,dmem,δ',dmem',rfl⟩,ε+ε',?_,nn_add pos pos'⟩
      rw [he,he']
      abel
    · intro γ mem
      rcases List.mem_append.mp mem with left | right
      · rcases hf.2 γ left with pos | ⟨δ,hd,ε,hε,pos⟩
        · exact Or.inl pos
        · exact Or.inr ⟨δ,List.mem_append_left _ hd,ε,hε,pos⟩
      · rcases hg.2 γ right with pos | ⟨δ,hd,ε,hε,pos⟩
        · exact Or.inl pos
        · exact Or.inr ⟨δ,List.mem_append_right _ hd,ε,hε,pos⟩
  | deriv i f hf | freeDeriv i f hf =>
    all_goals
      let slot : Fin (n+k) := by first | exact Fin.castAdd k i | exact Fin.natAdd n i
      have aux := inverseDirectional_exponents (inverse slot) (through base ord inverse f) (invPos slot)
      refine ⟨fun γ h => ⟨0,by simp [outerTerms,products],γ,by simp,aux.1 γ h⟩,?_⟩
      intro γ h
      rcases aux.2 γ h with pos | mem
      · exact Or.inl pos
      · rcases List.mem_append.mp mem with out | inner
        · obtain ⟨δ,hd,ε,hε,pos⟩ := hf.1 γ out
          exact Or.inr ⟨δ,List.mem_append_left _ hd,ε,hε,pos⟩
        · rcases hf.2 γ inner with pos | ⟨δ,hd,ε,hε,pos⟩
          · exact Or.inl pos
          · exact Or.inr ⟨δ,List.mem_append_right _ hd,ε,hε,pos⟩
  | analytic s G U fs ih =>
    refine ⟨fun γ h => ⟨γ,h,0,by simp,by rw [exponentOfCoordinates_zero]⟩,?_⟩
    intro γ mem
    obtain ⟨ls,hl,seen⟩ := List.mem_flatten.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    rcases List.mem_append.mp seen with out | inner
    · obtain ⟨δ,hd,ε,hε,pos⟩ := (ih i).1 γ out
      exact Or.inr ⟨δ,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_append_left _ hd⟩,ε,hε,pos⟩
    · rcases (ih i).2 γ inner with pos | ⟨δ,hd,ε,hε,pos⟩
      · exact Or.inl pos
      · exact Or.inr ⟨δ,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_append_right _ hd⟩,ε,hε,pos⟩

/-- Exposing named slots commutes with the finite differential sum. -/
theorem expose_inverseDirectional (known : ℕ → Option (Space m))
    (coef : Fin (n+k) → PacketFormula d n m k) (f : PacketFormula d n m k) :
    (inverseDirectional coef f).expose known =
      inverseDirectional (fun i => (coef i).expose known) (f.expose known) := by
  have fold (l : List (PacketFormula d n m k)) : (l.foldr PacketFormula.add (.const 0)).expose known =
      (l.map (fun g => g.expose known)).foldr PacketFormula.add (.const 0) := by
    induction l with
    | nil => rfl
    | cons h t ih => simp only [List.foldr_cons,List.map_cons,expose,ih]
  rw [inverseDirectional,fold,inverseDirectional,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  induction i using Fin.addCases <;>
    simp only [Function.comp_apply,PacketFormula.inputDerivative,Fin.addCases_left,Fin.addCases_right,expose]

/-- The actual monomial names are read before collection. If a
retained old name is preserved, exposing names commutes with the
ordinary coordinate transport. -/
theorem expose_through (old new : ℕ → Option (Space m))
    (base : Fin d → PacketFormula d' n' m k') (ord : Fin n → PacketFormula d' n' m k')
    (inv : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k')
    (named : ∀ i γ, old i.val = some γ → (base i).expose new = .monomial γ)
    (f : PacketFormula d n m k) :
    (through base ord inv f).expose new =
      through (fun i => (base i).expose new) (fun j => (ord j).expose new)
        (fun i j => (inv i j).expose new) (f.expose old) := by
  induction f with
  | base i =>
    simp only [through,expose]
    split
    · rename_i γ eq
      exact named i γ eq
    · rfl
  | ordinary _ | const _ | monomial _ => rfl
  | add f g hf hg | mul f g hf hg => simp only [through,expose,hf,hg]
  | deriv i f hf | freeDeriv i f hf => simp only [through,expose,expose_inverseDirectional,hf]
  | analytic s G U fs ih =>
    simp only [through,expose]
    congr 1
    exact funext ih

variable {M K : ℕ} {F : FlagSignature M K} {a : ℕ → Space m} {ρ : ℕ → ℝ}

/-- A common power bound for the collected original expression
also pays the transported expression after its ordinary and inverse
column readings are supplied. -/
theorem through_exponent_upper (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j)) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i)
    (base : Fin d → PacketFormula d' n' m k') (ord : Fin n → PacketFormula d' n' m k')
    (inverse : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k')
    (basePos : ∀ i γ, γ ∈ (base i).exponents → 0 ≤ exponentOfCoordinates m γ)
    (ordPos : ∀ i γ, γ ∈ (ord i).exponents → 0 ≤ exponentOfCoordinates m γ)
    (invPos : ∀ i j γ, γ ∈ (inverse i j).exponents → 0 ≤ exponentOfCoordinates m γ)
    (f : PacketFormula d n m k) (old : ∀ γ ∈ f.exponents, Factors.upper γ a ρ) :
    ∀ γ ∈ (through base ord inverse f).exponents, Factors.upper γ a ρ := by
  obtain ⟨outer,inner⟩ := through_exponent_dominance base ord inverse basePos ordPos invPos f
  intro γ mem
  rcases List.mem_append.mp mem with hout | hin
  · obtain ⟨δ,hd,ε,rfl,pos⟩ := outer γ hout
    exact (old δ (List.mem_append_left _ hd)).add (Factors.upper.of_nonnegative A same read pos) unit
  · rcases inner γ hin with pos | ⟨δ,hd,ε,rfl,pos⟩
    · exact Factors.upper.of_nonnegative A same read pos
    · exact (old δ (List.mem_append_right _ hd)).add (Factors.upper.of_nonnegative A same read pos) unit

/-- The permitted moderate divisors give upper powers for each
collected exponent, including the nonnegative ones. -/
theorem moderateDivisors.exponent_upper (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (f : PacketFormula d n m k) (ps : List Instruction)
    (paid : f.moderateDivisors ps a ρ) :
    ∀ γ ∈ (f.exposed ps).exponents, Factors.upper γ a ρ := by
  intro γ mem
  by_cases negative : exponentOfCoordinates m γ < 0
  · simpa only [neg_neg] using (paid γ mem negative).neg.upper_bound
  · exact Factors.upper.of_nonnegative A same read (le_of_not_gt negative)

#print axioms inverseDirectional_exponents
#print axioms through_exponent_dominance
#print axioms expose_through
#print axioms through_exponent_upper
#print axioms moderateDivisors.exponent_upper

end Hilbert16.CleanRoom.PacketFormula
