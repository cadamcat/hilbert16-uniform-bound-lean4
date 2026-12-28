import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestFreeMonomial
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
/-! # Eliminating zero-weight terms from the actual displayed monomial tree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Set Classical Filter Hilbert16.Blueprint
open scoped Topology

namespace TaylorTerm
variable {m d : ℕ}

/-- A Taylor term has a zero terminal value whenever its scalar weight
vanishes or one of its original background prefixes has no nonzero
terminal descendant. -/
def Dead (live : Fin m → Space d → Prop) (τ : TaylorTerm m d) : Prop :=
  τ.coeff = 0 ∨ ∃ f ∈ τ.factors, ¬ live f.1 f.2

theorem dead_mul_left {live : Fin m → Space d → Prop} {τ σ : TaylorTerm m d}
    (h : Dead live τ) : Dead live (τ.mul σ) := by
  rcases h with hz | ⟨f,hf,hn⟩
  · exact Or.inl (by simp [mul,hz])
  · exact Or.inr ⟨f,List.mem_append_left _ hf,hn⟩

theorem dead_mul_right {live : Fin m → Space d → Prop} {τ σ : TaylorTerm m d}
    (h : Dead live σ) : Dead live (τ.mul σ) := by
  rcases h with hz | ⟨f,hf,hn⟩
  · exact Or.inl (by simp [mul,hz])
  · exact Or.inr ⟨f,List.mem_append_right _ hf,hn⟩

theorem dead_smul {live : Fin m → Space d → Prop} {τ : TaylorTerm m d}
    (h : Dead live τ) (c : ℂ) : Dead live (τ.smul c) := by
  rcases h with hz | ⟨f,hf,hn⟩
  · exact Or.inl (by simp [smul,hz])
  · exact Or.inr ⟨f,hf,hn⟩

/-- Products of live terms are live, and a product with a dead factor
is dead. This is the exact Boolean rule used when pruning products. -/
theorem dead_mul_iff (live : Fin m → Space d → Prop) (τ σ : TaylorTerm m d) :
    Dead live (τ.mul σ) ↔ Dead live τ ∨ Dead live σ := by
  constructor
  · rintro (zero | ⟨f,hf,hn⟩)
    · exact (mul_eq_zero.mp zero).imp Or.inl Or.inl
    · rcases List.mem_append.mp hf with h | h
      · exact Or.inl (Or.inr ⟨f,h,hn⟩)
      · exact Or.inr (Or.inr ⟨f,h,hn⟩)
  · rintro (h | h)
    · exact TaylorTerm.dead_mul_left h
    · exact TaylorTerm.dead_mul_right h

end TaylorTerm

namespace BandExpansion
open TaylorSeries
variable {m k d : ℕ} (F : FlagSignature m k)

private theorem mul_mem_weights {X Y : TaylorSeries m (d+1)} {p : ℝ × TaylorTerm m (d+1)} (hp : p ∈ mul X Y) :
    ∃ a ∈ X, ∃ b ∈ Y, p = (a.1+b.1,a.2.mul b.2) := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact ⟨a,ha,b,hb,rfl⟩

private theorem factorSeries_dead (K : BandChildren m d) {live : Fin m → Space d → Prop}
    {next : Fin m → Space (d+1) → Prop}
    (earlier : ∀ l α a, next l (Fin.snoc α a) → live l α) (f : Fin m × Space d)
    (bad : ¬ live f.1 f.2) : ∀ p ∈ factorSeries K f.1 f.2, TaylorTerm.Dead next p.2 := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact Or.inr ⟨(f.1,Fin.snoc f.2 a),List.mem_singleton_self _,fun h => bad (earlier _ _ _ h)⟩

private theorem factorProduct_dead (K : BandChildren m d) {live : Fin m → Space d → Prop}
    {next : Fin m → Space (d+1) → Prop} (earlier : ∀ l α a, next l (Fin.snoc α a) → live l α) :
    ∀ (fs : List (Fin m × Space d)), (∃ f ∈ fs, ¬ live f.1 f.2) →
      ∀ p ∈ fs.foldr (fun f acc => mul (factorSeries K f.1 f.2) acc) one,
        TaylorTerm.Dead next p.2 := by
  intro fs
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro dead p hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mul_mem_weights hp
    obtain ⟨g,hg,hbad⟩ := dead
    rcases List.mem_cons.mp hg with rfl | later
    · exact TaylorTerm.dead_mul_left (factorSeries_dead K earlier g hbad a ha)
    · exact TaylorTerm.dead_mul_right (ih ⟨g,later,hbad⟩ b hb)

/-- Every actual descendant of a dead term is still dead. The finite
cutoffs, rate corrections and negative child exponents do not affect
this semantic inheritance. -/
theorem expandTerm_dead (K : BandChildren m d) (hd : d < m) (M : ℝ)
    {live : Fin m → Space d → Prop} {next : Fin m → Space (d+1) → Prop}
    (earlier : ∀ l α a, next l (Fin.snoc α a) → live l α)
    {τ : TaylorTerm m d} (bad : TaylorTerm.Dead live τ) {p : ℝ × TaylorTerm m (d+1)}
    (hp : p ∈ expandTerm F K hd M τ) : TaylorTerm.Dead next p.2 := by
  rcases bad with hz | hf
  · exact Or.inl (expandTerm_coeff_zero F K hd M hz hp)
  · unfold expandTerm at hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hp)
    obtain ⟨l,hl,r,hr,rfl⟩ := mul_mem_weights ha
    obtain ⟨u,hu,v,hv,rfl⟩ := mul_mem_weights hr
    have bad : TaylorTerm.Dead next (u.2.mul v.2) := TaylorTerm.dead_mul_left (factorProduct_dead K earlier τ.factors hf u hu)
    exact TaylorTerm.dead_mul_right bad

end BandExpansion

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (sign : Bool)

/-- A semantic background prefix of a child always has a semantic
background prefix before the extraction. -/
theorem backgroundPrefixLive_snoc {d : ℕ} (hd : d+1 ≤ m) (l : Fin m) (α : Space d) (a : ℝ)
    (live : BackgroundPrefixLive C sign (d+1) hd l (Fin.snoc α a)) :
    BackgroundPrefixLive C sign d (Nat.le_of_succ_le hd) l α := by
  have h := live.init C sign
  rwa [Fin.init_snoc] at h

/-- Deleting all dead terms before an extraction does not change any
live next-band term of the actual finite tree. -/
theorem childTerms_prune {d : ℕ} (hd : d < m) (c : ℝ) (terms : List (TaylorTerm m d)) :
    (BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd c terms).filter
      (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd) τ)) =
    (BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd c
      (terms.filter fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd.le) τ))).filter
      (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd) τ)) := by
  classical
  induction terms with
  | nil => rfl
  | cons τ ts ih =>
    by_cases dead : TaylorTerm.Dead (BackgroundPrefixLive C sign d hd.le) τ
    · have hnil : ((BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd c [τ]).filter
          (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd) τ))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht
        have mem := List.mem_flatMap.mp ht
        obtain ⟨s,hs,h⟩ := mem
        rw [List.mem_singleton] at hs
        subst s
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        have bad := BandExpansion.expandTerm_dead F _ hd _ (backgroundPrefixLive_snoc C sign hd) dead (List.mem_filter.mp hp).1
        simp [bad]
      have split (xs : List (TaylorTerm m d)) : BandExpansion.childTerms F (fun M => coreChildren C sign d hd M)
          (coreKidShift C sign d hd) hd c (τ :: xs) =
        BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd c [τ] ++
          BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd c xs := by
            simp [BandExpansion.childTerms]
      rw [split,List.filter_append,hnil,List.nil_append]
      simpa only [List.filter_cons,dead,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] using ih
    · simp only [BandExpansion.childTerms,List.flatMap_cons,List.filter_append,List.filter_cons,dead,not_false_eq_true,decide_true,if_true] at ih ⊢
      rw [ih]

/-- A terminal dead term has zero ordinary germ on the actual background
coefficient representatives. -/
theorem leafTermValue_dead (τ : TaylorTerm m m)
    (dead : TaylorTerm.Dead (BackgroundPrefixLive C sign m le_rfl) τ) :
    (fun t : Space n => leafTermValue C sign τ (fun j => (t j : ℂ))) =ᶠ[𝓝 b] (0 : Space n → ℂ) := by
  rcases dead with hz | ⟨f,hf,absent⟩
  · exact Eventually.of_forall fun t => by simp [leafTermValue,hz]
  · have zero : ((C.backgroundAtlas f.1).tree.array sign).coeff (exponentOfCoordinates m f.2) = 0 := by
      by_contra hn
      exact absent ((backgroundPrefixLive_full C sign f.1 f.2).mpr hn)
    have eq := (C.backgroundAtlas f.1).coefficient sign f.2 |>.coefficient_germ
    have zeroGerm := eq.trans (congrArg Subtype.val zero)
    have near : (fun t : Space n => ((C.backgroundAtlas f.1).coefficient sign f.2).value (fun j => (t j : ℂ))) =ᶠ[𝓝 b] (0 : Space n → ℂ) := Germ.coe_eq.mp zeroGerm
    filter_upwards [near] with t ht
    have vanished : (τ.factors.map fun f => ((C.backgroundAtlas f.1).coefficient sign f.2).value
        (fun j => (t j : ℂ))).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨f,hf,ht⟩
    simp [leafTermValue,vanished]

/-- The selected leaf germ is unchanged when dead terminal terms are
deleted, keeping all multiplicities of its live factors. -/
theorem leafGerm_prune (terms : List (TaylorTerm m m)) :
    leafGerm C sign terms = leafGerm C sign
      (terms.filter fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign m le_rfl) τ)) := by
  classical
  apply Subtype.ext
  change ((fun t : Space n => leafValue C sign terms (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
  apply Germ.coe_eq.mpr
  induction terms with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons τ ts ih =>
    by_cases dead : TaylorTerm.Dead (BackgroundPrefixLive C sign m le_rfl) τ
    · filter_upwards [leafTermValue_dead C sign τ dead,ih] with t z eq
      change leafTermValue C sign τ (fun j => (t j : ℂ)) = 0 at z
      simpa only [leafValue,List.map_cons,List.sum_cons,List.filter_cons,dead,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,z,zero_add] using eq
    · filter_upwards [ih] with t eq
      simpa only [leafValue,List.filter_cons,dead,not_false_eq_true,decide_true,if_true,List.map_cons,List.sum_cons] using
        congrArg (fun w => leafTermValue C sign τ (fun j => (t j : ℂ)) + w) eq

#print axioms leafGerm_prune

#print axioms BandExpansion.expandTerm_dead
#print axioms childTerms_prune

end Hilbert16.ExponentialMonomial
