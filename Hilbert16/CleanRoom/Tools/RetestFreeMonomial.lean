import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Taylor series of monomials supported on free scales -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical Hilbert16.Blueprint

namespace TaylorSeries

variable {m d : ℕ}

private theorem mem_mul_full {x y : TaylorSeries m d} {p : ℝ × TaylorTerm m d}
    (hp : p ∈ mul x y) :
    ∃ a ∈ x, ∃ b ∈ y, p = (a.1 + b.1, a.2.mul b.2) := by
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  exact ⟨a,ha,b,hb,rfl⟩

private theorem mem_mul_nonzero {x y : TaylorSeries m d} {p : ℝ × TaylorTerm m d}
    (hp : p ∈ mul x y) (hn : p.2.coeff ≠ 0) :
    ∃ a ∈ x, ∃ b ∈ y, a.2.coeff ≠ 0 ∧ b.2.coeff ≠ 0 ∧
      p.1 = a.1 + b.1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul_full hp
  exact ⟨a,ha,b,hb,fun h => hn (by simp [TaylorTerm.mul,h]),
    fun h => hn (by simp [TaylorTerm.mul,h]),rfl⟩

private theorem powTrunc_coeff_zero (M : ℝ) {x : TaylorSeries m d}
    (zero : ∀ p ∈ x, p.2.coeff = 0) (n : ℕ) {p : ℝ × TaylorTerm m d}
    (hp : p ∈ powTrunc M x (n+1)) : p.2.coeff = 0 := by
  by_contra hn
  obtain ⟨a,ha,b,hb,_,hbn,_⟩ := mem_mul_nonzero (List.mem_of_mem_filter hp) hn
  exact hbn (zero b hb)

private theorem expTrunc_nonzero_exp (M : ℝ) {x : TaylorSeries m d}
    (zero : ∀ p ∈ x, p.2.coeff = 0) {p : ℝ × TaylorTerm m d}
    (hp : p ∈ expTrunc M x) (hn : p.2.coeff ≠ 0) : p.1 = 0 := by
  rcases List.mem_append.mp hp with h | h
  · rw [one,List.mem_singleton] at h
    rw [h]
  · obtain ⟨n,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact False.elim (hn (by simp [TaylorTerm.smul,powTrunc_coeff_zero M zero n ha]))

end TaylorSeries

namespace BandExpansion

open TaylorSeries

variable {m k d : ℕ} (F : FlagSignature m k)

/-- A zero scalar coefficient cannot contribute a nonzero next-band term. -/
theorem expandTerm_coeff_zero (K : BandChildren m d) (hd : d < m) (M : ℝ)
    {τ : TaylorTerm m d} (zero : τ.coeff = 0) {p : ℝ × TaylorTerm m (d+1)}
    (hp : p ∈ expandTerm F K hd M τ) : p.2.coeff = 0 := by
  by_contra hn
  unfold expandTerm at hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hp)
  obtain ⟨b,hb,c,hc,hbn,_,_⟩ := mem_mul_nonzero ha hn
  rw [List.mem_singleton] at hb
  exact hbn (by simp [hb,baseTerm,zero])

private theorem main_backgrounds_exponent (K : BandChildren m d) (M : ℝ) (γ : Space m) :
    ∀ (ls : List (Fin m)) (p : ℝ × TaylorTerm m (d+1)),
      p ∈ ls.foldr (fun l acc => mulTrunc M (backgroundFactor K M (mainTerm γ d) l) acc) one →
      p.1 = 0 := by
  intro ls
  induction ls with
  | nil =>
    intro p hp
    simp only [List.foldr_nil,one,List.mem_singleton] at hp
    rw [hp]
  | cons l ls ih =>
    intro p hp
    rw [List.foldr_cons,show backgroundFactor K M (mainTerm γ d) l = one by
      simp [backgroundFactor,mainTerm]] at hp
    obtain ⟨a,ha,b,hb,eq⟩ := mem_mul (List.mem_of_mem_filter hp)
    rw [one,List.mem_singleton] at ha
    rw [eq,ha,ih b hb]
    exact zero_add 0

/-- A pure-free tail has no nonzero coefficient at any other next-band exponent. -/
theorem expandTerm_main_free (K : BandChildren m d) (hd : d < m) (M : ℝ)
    (γ : Space m) (free : ∀ l ∉ Set.range F.freeNode, γ l = 0)
    {p : ℝ × TaylorTerm m (d+1)}
    (hp : p ∈ expandTerm F K hd M (mainTerm γ d)) (hn : p.2.coeff ≠ 0) :
    p.1 = γ ⟨d,hd⟩ := by
  have rates (M' : ℝ) : ∀ p ∈ (List.finRange m).flatMap (fun l =>
      if d < l.val then smul (-((mainTerm γ d).rate l : ℂ)) (rateDifference F K M' l)
      else []), p.2.coeff = 0 := by
    intro p hp
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hp
    split_ifs at hl with hdl
    · by_cases hf : l ∈ Set.range F.freeNode
      · rw [rateDifference,if_pos hf] at hl
        cases hl
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        simp [TaylorTerm.smul,mainTerm,hdl.le,free l hf]
    · cases hl
  unfold expandTerm at hp
  simp only [mainTerm, List.foldr_nil] at hp
  -- Keep the cutoff used in the actual finite expansion.
  change p ∈ truncate M (shift (if d ≤ d then γ ⟨d,hd⟩ else 0) _) at hp
  simp only [if_pos le_rfl] at hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hp)
  obtain ⟨b,hb,c,hc,_,hcn,eq⟩ := mem_mul_nonzero ha hn
  rw [List.mem_singleton] at hb
  obtain ⟨v,hv,w,hw,_,hwn,eq'⟩ := mem_mul_nonzero hc hcn
  rw [one,List.mem_singleton] at hv
  obtain ⟨l,hl,r,hr,_,hrn,eq''⟩ := mem_mul_nonzero (List.mem_of_mem_filter hw) hwn
  have left : l.1 = 0 := main_backgrounds_exponent K _ γ _ l hl
  have right : r.1 = 0 := expTrunc_nonzero_exp _ (rates _) hr hrn
  change a.1 + γ ⟨d,hd⟩ = γ ⟨d,hd⟩
  rw [eq,hb,eq',hv,eq'',left,right]
  simp

end BandExpansion

open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Nonzero coefficients of a pure-free monomial remain on its unique
exponent path, even if a finite Taylor list contains zero-weight terms. -/
theorem labelTerms_free_nonzero (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (free : ∀ l ∉ Set.range F.freeNode, γ l = 0) (ν : Space m) :
    ∀ d (hd : d ≤ m) (τ : TaylorTerm m d),
      τ ∈ labelTerms C γ sign d hd (prefixOf ν d hd) → τ.coeff ≠ 0 →
      prefixOf ν d hd = prefixOf γ d hd
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | d+1, hd, τ, ht, hn => by
    rw [labelTerms_succ,prefixOf_init,prefixOf_last] at ht
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨c,t⟩,hp,rfl⟩ := List.mem_map.mp h
    have step := List.mem_filter.mp hp
    have eq : c = ν ⟨d,hd⟩ := by simpa using step.2
    have an : a.coeff ≠ 0 := fun h => hn (BandExpansion.expandTerm_coeff_zero F _ hd _ h step.1)
    have samePrefix := labelTerms_free_nonzero C γ sign free ν d (Nat.le_of_succ_le hd) a ha an
    rw [samePrefix,labelTerms_onPath] at ha
    rw [List.mem_singleton] at ha
    subst a
    have next := BandExpansion.expandTerm_main_free F _ hd _ γ free step.1 hn
    funext j
    induction j using Fin.lastCases with
    | last => exact eq.symm.trans next
    | cast j => exact congrFun samePrefix j

/-- The actual terminal array of a pure-free exponential monomial is a
single Hahn monomial, for either sign of the central sector. -/
theorem taylorTree_free (C : PacketCore Tag F n b) (γ : Space m)
    (free : ∀ l ∉ Set.range F.freeNode, γ l = 0) (sign : Bool) :
    ((taylorTree C γ).array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) := by
  apply HahnSeries.ext
  funext μ
  rw [HahnSeries.coeff_single]
  by_cases eq : μ = exponentOfCoordinates m γ
  · subst μ
    simp only [if_pos rfl]
    change leafGerm C sign (leafTerms C γ sign (exponentCoordinates m (exponentOfCoordinates m γ))) = 1
    rw [exponentCoordinates_ofCoordinates,leafGerm_onPath]
  · rw [if_neg eq]
    change leafGerm C sign (leafTerms C γ sign (exponentCoordinates m μ)) = 0
    have zero : ∀ τ ∈ leafTerms C γ sign (exponentCoordinates m μ), τ.coeff = 0 := by
      intro τ ht
      by_contra hn
      have path := labelTerms_free_nonzero C γ sign free (exponentCoordinates m μ) m le_rfl τ ht hn
      exact eq (by rw [prefixOf_full,prefixOf_full] at path; rw [← path,exponentOfCoordinates_coordinates])
    apply Subtype.ext
    change ((fun t : Space n => leafValue C sign (leafTerms C γ sign (exponentCoordinates m μ))
      (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = 0
    have value (t : Space n) : leafValue C sign (leafTerms C γ sign (exponentCoordinates m μ))
        (fun j => (t j : ℂ)) = 0 := by
      unfold leafValue
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨τ,hτ,rfl⟩ := List.mem_map.mp hx
      simp [leafTermValue,zero τ hτ]
    have function_eq : (fun t : Space n => leafValue C sign (leafTerms C γ sign (exponentCoordinates m μ))
      (fun j => (t j : ℂ))) = fun _ => 0 := funext value
    rw [function_eq]
    rfl

#print axioms taylorTree_free

end Hilbert16.ExponentialMonomial
