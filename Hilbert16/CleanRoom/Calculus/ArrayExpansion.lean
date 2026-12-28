import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Expansions of arrays at two adjacent depths

An array of depth `p` expands in an array of depth `p + 1` when each of its coefficients is, up to every order, the
finite sum of the coefficients at the node `p` with powers of the current symbol. The pairs of an array and its
expansion form a ring. A derivation keeps them, with the logarithmic derivative of the symbol as an expanded array;
the slices at earlier nodes keep them; and when the leading coefficient is invertible, an inverse at depth `p` expands
in an inverse at depth `p + 1`.
Source: `04-calculus.tex:95–109,245–313,356–402,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {A : Type*} [CommRing A] (Q : ScaleRing A)

namespace ScaleRing

/-- The elements of every order. -/
def null : AddSubgroup A := ⨅ B, Q.order B

theorem mem_null {x : A} : x ∈ Q.null ↔ ∀ B, x ∈ Q.order B := AddSubgroup.mem_iInf

theorem null_mul {x y : A} {M : ℝ} (hx : x ∈ Q.null) (hy : y ∈ Q.order M) : x * y ∈ Q.null :=
  Q.mem_null.mpr fun B => by
    have := Q.mul_mem (Q.mem_null.mp hx (B - M)) hy
    rwa [sub_add_cancel] at this

theorem symbol_mul_mem {a : ℝ} {y : A} (hy : y ∈ Q.order 0) : Q.symbol a * y ∈ Q.order a :=
  Q.mul_zero_mem (Q.symbol_mem a) hy

theorem symbol_mul_mem_of_le {a B : ℝ} {y : A} (hy : y ∈ Q.order 0) (h : B ≤ a) : Q.symbol a * y ∈ Q.order B :=
  Q.anti h (Q.symbol_mul_mem hy)

/-- A finite sum in the symbol has an order. -/
theorem sum_order (G : Finset ℝ) {c : ℝ → A} (hc : ∀ a, c a ∈ Q.order 0) :
    ∃ M, ∑ a ∈ G, Q.symbol a * c a ∈ Q.order M := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ G, M ≤ a := by
    obtain ⟨M, h⟩ := G.finite_toSet.bddBelow
    exact ⟨M, fun a ha => h (Finset.mem_coe.mpr ha)⟩
  exact ⟨M, (Q.order M).sum_mem fun a ha => Q.symbol_mul_mem_of_le (hc a) (hM a ha)⟩

/-- Two finite sums with the same terms below an order agree up to that order. -/
theorem sum_agree {G G' : Finset ℝ} {c c' : ℝ → A} (hc : ∀ a, c a ∈ Q.order 0) (hc' : ∀ a, c' a ∈ Q.order 0) {B : ℝ}
    (same : ∀ a < B, c a = c' a) (inG : ∀ a < B, c a ≠ 0 → a ∈ G) (inG' : ∀ a < B, c a ≠ 0 → a ∈ G') :
    ∑ a ∈ G, Q.symbol a * c a - ∑ a ∈ G', Q.symbol a * c' a ∈ Q.order B := by
  classical
  have cutoff (H : Finset ℝ) (d : ℝ → A) (hd : ∀ a, d a ∈ Q.order 0) :
      ∑ a ∈ H, Q.symbol a * d a - ∑ a ∈ H with a < B, Q.symbol a * d a ∈ Q.order B := by
    rw [← Finset.sum_filter_add_sum_filter_not H (· < B), add_sub_cancel_left]
    exact (Q.order B).sum_mem fun a ha => Q.symbol_mul_mem_of_le (hd a) (not_lt.mp (Finset.mem_filter.mp ha).2)
  have equal : ∑ a ∈ G with a < B, Q.symbol a * c a = ∑ a ∈ G' with a < B, Q.symbol a * c' a := by
    refine (Finset.sum_subset_zero_on_sdiff (s₂ := {a ∈ G ∪ G' | a < B}) ?_ ?_ fun _ _ => rfl).trans
      (Finset.sum_subset_zero_on_sdiff (s₁ := {a ∈ G' | a < B}) ?_ ?_ ?_).symm
    · exact Finset.filter_subset_filter _ Finset.subset_union_left
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
      have lt := (Finset.mem_filter.mp h1).2
      have : c a = 0 := by
        by_contra nz
        exact h2 (Finset.mem_filter.mpr ⟨inG a lt nz, lt⟩)
      rw [this, mul_zero]
    · exact Finset.filter_subset_filter _ Finset.subset_union_right
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
      have lt := (Finset.mem_filter.mp h1).2
      have : c a = 0 := by
        by_contra nz
        exact h2 (Finset.mem_filter.mpr ⟨inG' a lt nz, lt⟩)
      rw [this, mul_zero]
    · intro a ha
      rw [same a (Finset.mem_filter.mp ha).2]
  have := (Q.order B).sub_mem (cutoff G c hc) (cutoff G' c' hc')
  convert this using 1
  rw [equal]
  ring

end ScaleRing

/-- An array of depth `p` expands in an array of depth `p + 1`: up to every order, each coefficient is every large
finite sum over the node `p`. Source: `04-calculus.tex:95–109,291–313`. -/
structure Expands (p : Fin m) (X X' : CoefficientArray m A) : Prop where
  outer : Depth p.val X
  inner : Depth (p.val + 1) X'
  bounded : ∀ μ, X'.coeff μ ∈ Q.order 0
  series : ∀ ν, cut p.val ν = ν → ∀ B, ∀ᶠ G : Finset ℝ in atTop,
    X.coeff ν - ∑ a ∈ G, Q.symbol a * X'.coeff (ν + unit p a) ∈ Q.order B

variable {Q} {p : Fin m}

theorem Depth.mul {n : ℕ} {X Y : CoefficientArray m A} (hX : Depth n X) (hY : Depth n Y) : Depth n (X * Y) := by
  intro ν hν
  obtain ⟨α, β, e, hα, hβ⟩ := coeff_mul_ne hν
  rw [← e, cut_add, hX α hα, hY β hβ]

/-- A finite set of exponents which holds all nonzero terms below an order suffices. -/
theorem Expands.of_finite {X X' : CoefficientArray m A} (outer : Depth p.val X) (inner : Depth (p.val + 1) X')
    (bounded : ∀ μ, X'.coeff μ ∈ Q.order 0)
    (series : ∀ ν, cut p.val ν = ν → ∀ B, ∃ G : Finset ℝ, (∀ a < B, X'.coeff (ν + unit p a) ≠ 0 → a ∈ G) ∧
      X.coeff ν - ∑ a ∈ G, Q.symbol a * X'.coeff (ν + unit p a) ∈ Q.order B) : Expands Q p X X' where
  outer := outer
  inner := inner
  bounded := bounded
  series ν hν B := by
    obtain ⟨G, all, near⟩ := series ν hν B
    filter_upwards [eventually_ge_atTop G] with G' hG'
    have := (Q.order B).add_mem near (Q.sum_agree (G := G) (G' := G') (c := fun a => X'.coeff (ν + unit p a))
      (fun a => bounded _) (fun a => bounded _) (fun _ _ => rfl) all fun a ha nz => hG' (all a ha nz))
    convert this using 1
    ring

/-- The expansion holds with every finite set which holds all nonzero terms below the order. -/
theorem Expands.on {X X' : CoefficientArray m A} (E : Expands Q p X X') {ν : FlagExponent m} (hν : cut p.val ν = ν) {B : ℝ}
    {G : Finset ℝ} (all : ∀ a < B, X'.coeff (ν + unit p a) ≠ 0 → a ∈ G) :
    X.coeff ν - ∑ a ∈ G, Q.symbol a * X'.coeff (ν + unit p a) ∈ Q.order B := by
  obtain ⟨G₀, h⟩ := eventually_atTop.mp (E.series ν hν B)
  have near := h (G₀ ∪ G) Finset.subset_union_left
  have := (Q.order B).add_mem near (Q.sum_agree (G := G₀ ∪ G) (G' := G) (c := fun a => X'.coeff (ν + unit p a))
    (fun a => E.bounded _) (fun a => E.bounded _) (fun _ _ => rfl)
    (fun a ha nz => Finset.mem_union_right _ (all a ha nz)) all)
  convert this using 1
  ring

theorem Expands.has_order {X X' : CoefficientArray m A} (E : Expands Q p X X') (ν : FlagExponent m) :
    ∃ M, X.coeff ν ∈ Q.order M := by
  by_cases hν : cut p.val ν = ν
  · obtain ⟨G, h⟩ := eventually_atTop.mp (E.series ν hν 0)
    obtain ⟨M, hM⟩ := Q.sum_order G (c := fun a => X'.coeff (ν + unit p a)) fun a => E.bounded _
    refine ⟨min M 0, ?_⟩
    have := (Q.order (min M 0)).add_mem (Q.anti (min_le_right M 0) (h G le_rfl)) (Q.anti (min_le_left M 0) hM)
    rwa [sub_add_cancel] at this
  · refine ⟨0, ?_⟩
    have : X.coeff ν = 0 := by
      by_contra nz
      exact hν (E.outer ν nz)
    rw [this]
    exact (Q.order 0).zero_mem

/-- One monomial. -/
theorem monomial_expands {ν : FlagExponent m} (hν : cut p.val ν = ν) (a : ℝ) {y : A} (hy : y ∈ Q.order 0) :
    Expands Q p (monomial ν (Q.symbol a * y)) (monomial (ν + unit p a) y) := by
  have cutν : cut p.val (ν + unit p a) = ν := by rw [cut_add, hν, cut_unit_ge le_rfl, add_zero]
  refine Expands.of_finite (fun μ hμ => ?_) (fun μ hμ => ?_) (fun μ => ?_) fun μ hμ B => ⟨{a}, fun a' _ nz => ?_, ?_⟩
  · have e : μ = ν := by
      by_contra ne
      exact hμ (monomial_ne _ ne)
    rw [e, hν]
  · have e : μ = ν + unit p a := by
      by_contra ne
      exact hμ (monomial_ne _ ne)
    rw [e, cut_add, cut_of_cut_succ hν, cut_unit_lt (Nat.lt_succ_self _)]
  · by_cases e : μ = ν + unit p a
    · rw [e, monomial_self]
      exact hy
    · rw [monomial_ne _ e]
      exact (Q.order 0).zero_mem
  · have e : μ + unit p a' = ν + unit p a := by
      by_contra ne
      exact nz (monomial_ne _ ne)
    have e0 : μ = ν := by
      have := congrArg (cut p.val) e
      rwa [cutν, cut_add, hμ, cut_unit_ge le_rfl, add_zero] at this
    rw [e0] at e
    exact Finset.mem_singleton.mpr (unit_injective p (add_left_cancel e))
  · rw [Finset.sum_singleton]
    by_cases e : μ = ν
    · rw [e, monomial_self, monomial_self, sub_self]
      exact (Q.order B).zero_mem
    · rw [monomial_ne _ e, monomial_ne _ fun h => e (add_right_cancel h), mul_zero, sub_self]
      exact (Q.order B).zero_mem

theorem Expands.add {X X' Y Y' : CoefficientArray m A} (E : Expands Q p X X') (F : Expands Q p Y Y') :
    Expands Q p (X + Y) (X' + Y') where
  outer ν hν := by
    by_cases h : X.coeff ν = 0
    · refine F.outer ν fun h' => hν ?_
      rw [CoefficientArray.coeff_add, Pi.add_apply, h, h', add_zero]
    · exact E.outer ν h
  inner ν hν := by
    by_cases h : X'.coeff ν = 0
    · refine F.inner ν fun h' => hν ?_
      rw [CoefficientArray.coeff_add, Pi.add_apply, h, h', add_zero]
    · exact E.inner ν h
  bounded μ := by
    rw [CoefficientArray.coeff_add]
    exact (Q.order 0).add_mem (E.bounded μ) (F.bounded μ)
  series ν hν B := by
    filter_upwards [E.series ν hν B, F.series ν hν B] with G h1 h2
    have := (Q.order B).add_mem h1 h2
    convert this using 1
    simp only [CoefficientArray.coeff_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

theorem Expands.neg {X X' : CoefficientArray m A} (E : Expands Q p X X') : Expands Q p (-X) (-X') where
  outer ν hν := E.outer ν fun h => hν (by rw [CoefficientArray.coeff_neg, Pi.neg_apply, h, neg_zero])
  inner ν hν := E.inner ν fun h => hν (by rw [CoefficientArray.coeff_neg, Pi.neg_apply, h, neg_zero])
  bounded μ := by
    rw [CoefficientArray.coeff_neg]
    exact (Q.order 0).neg_mem (E.bounded μ)
  series ν hν B := by
    filter_upwards [E.series ν hν B] with G h
    have := (Q.order B).neg_mem h
    convert this using 1
    simp only [CoefficientArray.coeff_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring

theorem zero_expands : Expands Q p (0 : CoefficientArray m A) 0 where
  outer _ h := (h rfl).elim
  inner _ h := (h rfl).elim
  bounded _ := (Q.order 0).zero_mem
  series ν _ B := Eventually.of_forall fun G => by
    simp only [CoefficientArray.coeff_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    exact (Q.order B).zero_mem

theorem coeff_mul_order {X Y : CoefficientArray m A} (hX : ∀ μ, X.coeff μ ∈ Q.order 0) (hY : ∀ μ, Y.coeff μ ∈ Q.order 0)
    (μ : FlagExponent m) : (X * Y).coeff μ ∈ Q.order 0 := by
  rw [CoefficientArray.coeff_mul]
  exact (Q.order 0).sum_mem fun p _ => Q.mul_zero_mem (hX _) (hY _)

/-- Products of two finite sums. -/
theorem product_near {x y : A} {c d : ℝ → A} (hc : ∀ a, c a ∈ Q.order 0) (hd : ∀ a, d a ∈ Q.order 0)
    (hx : ∀ B, ∀ᶠ G : Finset ℝ in atTop, x - ∑ a ∈ G, Q.symbol a * c a ∈ Q.order B)
    (hy : ∀ B, ∀ᶠ G : Finset ℝ in atTop, y - ∑ a ∈ G, Q.symbol a * d a ∈ Q.order B) (B : ℝ) :
    ∀ᶠ G : Finset ℝ in atTop, x * y - ∑ a ∈ G, ∑ b ∈ G, Q.symbol (a + b) * (c a * d b) ∈ Q.order B := by
  have low {z : A} {e : ℝ → A} (he : ∀ a, e a ∈ Q.order 0)
      (hz : ∀ B, ∀ᶠ G : Finset ℝ in atTop, z - ∑ a ∈ G, Q.symbol a * e a ∈ Q.order B) : ∃ M, z ∈ Q.order M := by
    obtain ⟨G, h⟩ := eventually_atTop.mp (hz 0)
    obtain ⟨M, hM⟩ := Q.sum_order G he
    refine ⟨min M 0, ?_⟩
    have := (Q.order (min M 0)).add_mem (Q.anti (min_le_right M 0) (h G le_rfl)) (Q.anti (min_le_left M 0) hM)
    rwa [sub_add_cancel] at this
  obtain ⟨M, hM⟩ := low hc hx
  obtain ⟨N, hN⟩ := low hd hy
  filter_upwards [hx (max M (B - N)), hy (B - M)] with G h1 h2
  have s : ∑ a ∈ G, Q.symbol a * c a ∈ Q.order M := by
    have := (Q.order M).sub_mem hM (Q.anti (le_max_left _ _) h1)
    rwa [sub_sub_cancel] at this
  have t1 := Q.mul_mem (Q.anti (le_max_right _ _) h1) hN
  have t2 := Q.mul_mem s h2
  rw [sub_add_cancel] at t1
  rw [add_sub_cancel] at t2
  have := (Q.order B).add_mem t1 t2
  convert this using 1
  have split : ∑ a ∈ G, ∑ b ∈ G, Q.symbol (a + b) * (c a * d b) =
      (∑ a ∈ G, Q.symbol a * c a) * ∑ b ∈ G, Q.symbol b * d b := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Q.symbol_add]
    ring
  rw [split]
  ring

/-- The exponents over a fixed exponent whose translates lie in a left finite set, below a budget. -/
theorem line_finite {S : Set (FlagExponent m)} (hS : PrefixLeftFinite S) (p : Fin m) (ν : FlagExponent m) (B : ℝ) :
    {a : ℝ | a < B ∧ ν + unit p a ∈ S}.Finite := by
  classical
  let X : CoefficientArray m ℤ :=
    { coeff := fun μ => if μ ∈ S then 1 else 0
      prefixLeftFinite := hS.mono fun μ hμ => by
        by_contra h
        exact hμ (ite_eq_right h) }
  refine (fiber_finite X p ν B).subset fun a ha => ⟨ha.1, ?_⟩
  change (if ν + unit p a ∈ S then (1 : ℤ) else 0) ≠ 0
  rw [ite_eq_left ha.2]
  exact one_ne_zero

/-- Products of expanded arrays. Source: `04-calculus.tex:291–313`. -/
theorem Expands.mul {X X' Y Y' : CoefficientArray m A} (E : Expands Q p X X') (F : Expands Q p Y Y') :
    Expands Q p (X * Y) (X' * Y') := by
  classical
  refine Expands.of_finite (E.outer.mul F.outer) (E.inner.mul F.inner) (coeff_mul_order E.bounded F.bounded) fun ν hν B => ?_
  -- the exponents below the budget with a pair of nonzero factors
  let W : Finset ℝ := (line_finite (X'.prefixLeftFinite.add Y'.prefixLeftFinite) p ν B).toFinset
  have memW {g : ℝ} {α β : FlagExponent m} (lt : g < B) (e : α + β = ν + unit p g) (hα : X'.coeff α ≠ 0)
      (hβ : Y'.coeff β ≠ 0) : g ∈ W := (Set.Finite.mem_toFinset _).mpr ⟨lt, by rw [← e]; exact Set.add_mem_add hα hβ⟩
  have ltW {g : ℝ} (h : g ∈ W) : g < B := ((Set.Finite.mem_toFinset _).mp h).1
  refine ⟨W, fun g hg nz => ?_, ?_⟩
  · obtain ⟨α, β, e, hα, hβ⟩ := coeff_mul_ne nz
    exact memW hg e hα hβ
  -- the pairs of exponents of depth `p + 1` below the budget, and their parts of depth `p`
  let P : Finset (FlagExponent m × FlagExponent m) :=
    W.biUnion fun g => Finset.antidiagonal X'.toHahnSeries.isPWO_support Y'.toHahnSeries.isPWO_support (ν + unit p g)
  have memP {g : ℝ} (hg : g ∈ W) {α β : FlagExponent m} (e : α + β = ν + unit p g) (hα : X'.coeff α ≠ 0)
      (hβ : Y'.coeff β ≠ 0) : (α, β) ∈ P := Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_antidiagonal.mpr ⟨hα, hβ, e⟩⟩
  let D : Finset (FlagExponent m × FlagExponent m) :=
    Finset.antidiagonal X.toHahnSeries.isPWO_support Y.toHahnSeries.isPWO_support ν ∪
      P.image fun x => (cut p.val x.1, cut p.val x.2)
  have hD (x : FlagExponent m × FlagExponent m) (hx : x ∈ D) :
      x.1 + x.2 = ν ∧ cut p.val x.1 = x.1 ∧ cut p.val x.2 = x.2 := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp h
      exact ⟨h3, E.outer _ h1, F.outer _ h2⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hy
      refine ⟨?_, cut_cut _ _, cut_cut _ _⟩
      change cut p.val y.1 + cut p.val y.2 = ν
      rw [← cut_add, (Finset.mem_antidiagonal.mp hg).2.2, cut_add, hν, cut_unit_ge le_rfl, add_zero]
  -- one finite set for all pairs
  obtain ⟨G, contains, near⟩ : ∃ G : Finset ℝ, (∀ x ∈ P, exponentCoordinates m x.1 p ∈ G ∧ exponentCoordinates m x.2 p ∈ G) ∧
      ∀ x ∈ D, X.coeff x.1 * Y.coeff x.2 - ∑ a ∈ G, ∑ b ∈ G, Q.symbol (a + b) *
        (X'.coeff (x.1 + unit p a) * Y'.coeff (x.2 + unit p b)) ∈ Q.order B := by
    have h1 : ∀ᶠ G : Finset ℝ in atTop, ∀ x ∈ D, X.coeff x.1 * Y.coeff x.2 - ∑ a ∈ G, ∑ b ∈ G, Q.symbol (a + b) *
        (X'.coeff (x.1 + unit p a) * Y'.coeff (x.2 + unit p b)) ∈ Q.order B :=
      (Finset.eventually_all D).mpr fun x hx => product_near (fun a => E.bounded _) (fun a => F.bounded _)
        (E.series x.1 (hD x hx).2.1) (F.series x.2 (hD x hx).2.2) B
    have h2 := eventually_ge_atTop
      ((P.image fun x => exponentCoordinates m x.1 p) ∪ P.image fun x => exponentCoordinates m x.2 p)
    obtain ⟨G, h1, h2⟩ := (h1.and h2).exists
    exact ⟨G, fun x hx => ⟨h2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
      h2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩, h1⟩
  -- the terms by parts
  let T := D ×ˢ (G ×ˢ G)
  let t : (FlagExponent m × FlagExponent m) × (ℝ × ℝ) → A := fun x =>
    X'.coeff (x.1.1 + unit p x.2.1) * Y'.coeff (x.1.2 + unit p x.2.2)
  have left : (X * Y).coeff ν = ∑ x ∈ D, X.coeff x.1 * Y.coeff x.2 :=
    coeff_mul_on X Y ν D (fun x hx => (hD x hx).1) fun α β e hα hβ =>
      Finset.mem_union_left _ (Finset.mem_antidiagonal.mpr ⟨hα, hβ, e⟩)
  have right (g : ℝ) (hg : g ∈ W) : (X' * Y').coeff (ν + unit p g) = ∑ x ∈ T with x.2.1 + x.2.2 = g, t x := by
    let φ : (FlagExponent m × FlagExponent m) × (ℝ × ℝ) → FlagExponent m × FlagExponent m := fun x =>
      (x.1.1 + unit p x.2.1, x.1.2 + unit p x.2.2)
    have inj : Set.InjOn φ ({x ∈ T | x.2.1 + x.2.2 = g} : Finset _) := by
      intro x hx y hy e
      have hx' := hD x.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      have hy' := hD y.1 (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have c1 := congrArg (cut p.val) e1
      have c2 := congrArg (cut p.val) e2
      simp only [φ, cut_add, cut_unit_ge le_rfl, add_zero, hx'.2.1, hx'.2.2, hy'.2.1, hy'.2.2] at e1 e2 c1 c2
      rw [c1] at e1
      rw [c2] at e2
      exact Prod.ext (Prod.ext c1 c2) (Prod.ext (unit_injective p (add_left_cancel e1)) (unit_injective p (add_left_cancel e2)))
    rw [coeff_mul_on X' Y' (ν + unit p g) ({x ∈ T | x.2.1 + x.2.2 = g}.image φ) ?_ ?_, Finset.sum_image inj]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      have e := (hD x.1 (Finset.mem_product.mp h1).1).1
      change x.1.1 + unit p x.2.1 + (x.1.2 + unit p x.2.2) = _
      rw [← h2, unit_add, ← e]
      abel
    · intro α β e hα hβ
      have hP := memP hg e hα hβ
      have sα := cut_split p (E.inner α hα)
      have sβ := cut_split p (F.inner β hβ)
      refine Finset.mem_image.mpr ⟨((cut p.val α, cut p.val β), (exponentCoordinates m α p, exponentCoordinates m β p)),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hP, rfl⟩),
          Finset.mem_product.mpr (contains _ hP)⟩, ?_⟩, Prod.ext sα sβ⟩
      have := congrArg (fun μ => exponentCoordinates m μ p) e
      simp only [coordinates_add, unit_coordinates, ite_true] at this
      rw [coordinate_of_cut hν le_rfl, zero_add] at this
      exact this
  have grouped : ∑ g ∈ W, Q.symbol g * (X' * Y').coeff (ν + unit p g) =
      ∑ x ∈ T with x.2.1 + x.2.2 ∈ W, Q.symbol (x.2.1 + x.2.2) * t x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := {x ∈ T | x.2.1 + x.2.2 ∈ W}) (t := W) (g := fun x => x.2.1 + x.2.2)
      fun x hx => (Finset.mem_filter.mp hx).2]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [right g hg, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hg⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  have rest : ∑ x ∈ T with ¬(x.2.1 + x.2.2 ∈ W), Q.symbol (x.2.1 + x.2.2) * t x ∈ Q.order B := by
    refine (Q.order B).sum_mem fun x hx => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    by_cases lt : x.2.1 + x.2.2 < B
    · have zero : t x = 0 := by
        by_contra nz
        refine h2 (memW lt ?_ (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz))
        have e := (hD x.1 (Finset.mem_product.mp h1).1).1
        rw [unit_add, ← e]
        abel
      rw [zero, mul_zero]
      exact (Q.order B).zero_mem
    · exact Q.symbol_mul_mem_of_le (Q.mul_zero_mem (E.bounded _) (F.bounded _)) (not_lt.mp lt)
  have total : ∑ x ∈ D, ∑ a ∈ G, ∑ b ∈ G, Q.symbol (a + b) * (X'.coeff (x.1 + unit p a) * Y'.coeff (x.2 + unit p b)) =
      ∑ x ∈ T, Q.symbol (x.2.1 + x.2.2) * t x := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_product G G fun y : ℝ × ℝ => Q.symbol (y.1 + y.2) *
      (X'.coeff (x.1 + unit p y.1) * Y'.coeff (x.2 + unit p y.2))).symm
  have sum := (Q.order B).add_mem ((Q.order B).sum_mem near) rest
  convert sum using 1
  rw [left, grouped, Finset.sum_sub_distrib, total, ← Finset.sum_filter_add_sum_filter_not T (fun x => x.2.1 + x.2.2 ∈ W)]
  ring

#print axioms Expands.mul

end Hilbert16.CleanRoom.Series
