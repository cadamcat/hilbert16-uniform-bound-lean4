import Hilbert16.Retest.Support
import Hilbert16.Retest.WordSeries
/-!
# Finite coefficient words grouped into nonempty blocks

Splitting a coefficient word along a composition records precisely a list
of nonempty coefficient blocks. Flattening recovers the word, and the block
lengths recover the composition. The resulting finite-sum identities retain
all positions, including repeated exponents and the empty outer word.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v w

variable {Γ : Type u}

/-- Lists of nonempty blocks contributing to one output exponent. -/
def coefficientBlocks [AddMonoid Γ] (B : Set Γ) (g : Γ) : Set (List (List Γ)) :=
  {L | (∀ word ∈ L, word ≠ []) ∧ L.flatten ∈ coefficientWords B g}

/-- The positive block lengths give the composition of the flattened word. -/
def blockComposition (L : List (List Γ)) (hL : ∀ word ∈ L, word ≠ []) :
    Composition L.flatten.length where
  blocks := L.map List.length
  blocks_pos := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨word, hw, rfl⟩
    exact List.length_pos_iff.mpr (hL word hw)
  blocks_sum := by simp

/-- Splitting and recording the block lengths loses neither the word
nor its composition. -/
theorem splitComposition_injective :
    Function.Injective (fun a : (Σ word : List Γ, Composition word.length) =>
      a.1.splitWrtComposition a.2) := by
  rintro ⟨word, C⟩ ⟨word', D⟩ h
  have hw : word = word' := by simpa using congrArg List.flatten h
  subst word'
  have hC : C = D := by
    apply Composition.ext
    simpa only [List.map_length_splitWrtComposition] using
      congrArg (List.map List.length) h
  subst D
  rfl

/-- Every split of an actual coefficient word is an actual coefficient
block decomposition. -/
theorem split_mem_coefficientBlocks [AddMonoid Γ] {B : Set Γ} {g : Γ}
    {word : List Γ} (hw : word ∈ coefficientWords B g) (C : Composition word.length) :
    word.splitWrtComposition C ∈ coefficientBlocks B g := by
  refine ⟨?_, by simpa using hw⟩
  intro block hb
  exact List.length_pos_iff.mp (List.length_pos_of_mem_splitWrtComposition hb)

/-- All nonempty coefficient blocks are obtained by splitting their
flattened coefficient word along their own lengths. -/
theorem coefficientBlocks_eq_split [AddMonoid Γ] {B : Set Γ} {g : Γ}
    {L : List (List Γ)} (hL : L ∈ coefficientBlocks B g) :
    L.flatten.splitWrtComposition (blockComposition L hL.1) = L :=
  List.splitWrtComposition_flatten L _ rfl

/-- The complete block fiber is finite even for an infinite alphabet. -/
theorem finite_coefficientBlocks [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (g : Γ) : (coefficientBlocks B g).Finite := by
  have hpieces : ∀ word ∈ coefficientWords B g,
      (Set.range (fun C : Composition word.length => word.splitWrtComposition C)).Finite :=
    fun word _ => Set.finite_range _
  refine ((finite_coefficientWords hB hpos g).biUnion hpieces).subset ?_
  intro L hL
  exact Set.mem_biUnion hL.2 ⟨blockComposition L hL.1, coefficientBlocks_eq_split hL⟩

/-- Summing over a word and all its compositions is exactly summing
over the actual finite block fiber, with multiplicity one per splitting. -/
theorem sum_coefficientWords_compositions [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (g : Γ)
    {R : Type v} [AddCommMonoid R] (F : List (List Γ) → R) :
    (∑ word ∈ (finite_coefficientWords hB hpos g).toFinset,
      ∑ C : Composition word.length, F (word.splitWrtComposition C)) =
      ∑ L ∈ (finite_coefficientBlocks hB hpos g).toFinset, F L := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun a _ => a.1.splitWrtComposition a.2)
  · intro a ha
    have hw : a.1 ∈ coefficientWords B g := by
      simpa only [Finset.mem_sigma, Finset.mem_univ, and_true, Set.Finite.mem_toFinset] using ha
    simpa only [Set.Finite.mem_toFinset] using split_mem_coefficientBlocks hw a.2
  · intro a _ b _ hab
    exact splitComposition_injective hab
  · intro L hL
    have hL' : L ∈ coefficientBlocks B g := by simpa using hL
    refine ⟨⟨L.flatten, blockComposition L hL'.1⟩, ?_, coefficientBlocks_eq_split hL'⟩
    simpa only [Finset.mem_sigma, Finset.mem_univ, and_true, Set.Finite.mem_toFinset] using hL'.2
  · intro a _
    rfl

/-- The choices of inner words with a specified ordered list of sums. -/
def coefficientBlockFiber [AddMonoid Γ] (B : Set Γ) (outer : List Γ) :
    Set (List (List Γ)) :=
  {L | L.map List.sum = outer ∧ ∀ word ∈ L, ∀ a ∈ word, a ∈ B}

/-- Strict positivity of each outer letter rules out empty inner words;
the flattened sum and every actual letter remain unchanged. -/
theorem coefficientBlockFiber_mem_blocks [AddCommMonoid Γ] [Preorder Γ]
    {B : Set Γ} {outer : List Γ} {L : List (List Γ)}
    (houter : ∀ a ∈ outer, 0 < a) (hL : L ∈ coefficientBlockFiber B outer) :
    L ∈ coefficientBlocks B outer.sum := by
  refine ⟨?_, ?_, ?_⟩
  · intro word hw hnil
    have hmem : word.sum ∈ outer := hL.1 ▸ List.mem_map_of_mem hw
    have hpos := houter word.sum hmem
    simp [hnil] at hpos
  · intro a ha
    rcases List.mem_flatten.mp ha with ⟨word, hw, haw⟩
    exact hL.2 word hw a haw
  · rw [List.sum_flatten, hL.1]

/-- Every prescribed outer coefficient list has a finite inner-word
fiber. Zero outer entries allow an empty inner word. -/
theorem finite_coefficientBlockFiber [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (outer : List Γ) :
    (coefficientBlockFiber B outer).Finite := by
  induction outer with
  | nil =>
    refine (Set.finite_singleton []).subset ?_
    intro L hL
    have hlen := congrArg List.length hL.1
    simpa using hlen
  | cons a outer ih =>
    refine (((finite_coefficientWords hB hpos a).prod ih).image
      (fun pair : List Γ × List (List Γ) => pair.1 :: pair.2)).subset ?_
    intro L hL
    cases L with
    | nil => simp [coefficientBlockFiber] at hL
    | cons word L =>
      have hmap : word.sum = a ∧ L.map List.sum = outer := List.cons.inj hL.1
      refine ⟨(word, L), ⟨⟨?_, hmap.1⟩, hmap.2, ?_⟩, rfl⟩
      · intro b hb
        exact hL.2 word (by simp) b hb
      · intro block hb b hbb
        exact hL.2 block (by simp [hb]) b hbb

/-- The outer block sums form a coefficient word in any alphabet
containing the sums of all nonempty inner words. -/
theorem coefficientBlocks_map_sum_mem [AddCommMonoid Γ] {B C : Set Γ} {g : Γ}
    (hcover : ∀ word : List Γ, word ≠ [] → (∀ a ∈ word, a ∈ B) → word.sum ∈ C)
    {L : List (List Γ)} (hL : L ∈ coefficientBlocks B g) :
    L.map List.sum ∈ coefficientWords C g := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_map.mp ha with ⟨word, hw, rfl⟩
    apply hcover word (hL.1 word hw)
    intro b hb
    exact hL.2.1 b (List.mem_flatten.mpr ⟨word, hw, hb⟩)
  · simpa only [List.sum_flatten] using hL.2.2

/-- For a strict-positive outer coefficient word, its exact block-sum
fiber consists of all the choices of its inner coefficient words. -/
theorem coefficientBlockFiber_iff [AddCommMonoid Γ] [Preorder Γ]
    {B C : Set Γ} {g : Γ} {outer : List Γ}
    (hpos : ∀ a ∈ C, 0 < a) (houter : outer ∈ coefficientWords C g)
    (L : List (List Γ)) :
    L ∈ coefficientBlockFiber B outer ↔
      L ∈ coefficientBlocks B g ∧ L.map List.sum = outer := by
  constructor
  · intro hL
    refine ⟨?_, hL.1⟩
    rw [← houter.2]
    exact coefficientBlockFiber_mem_blocks (fun a ha => hpos a (houter.1 a ha)) hL
  · rintro ⟨hL, hmap⟩
    refine ⟨hmap, ?_⟩
    intro word hw a ha
    exact hL.2.1 a (List.mem_flatten.mpr ⟨word, hw, ha⟩)

/-- Grouping all block decompositions by their ordered outer sums gives
the complete nested finite coefficient fiber. -/
theorem sum_coefficientBlocks_by_outer [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B C : Set Γ} (hB : B.IsPWO) (hC : C.IsPWO)
    (hBpos : ∀ b ∈ B, 0 < b) (hCpos : ∀ c ∈ C, 0 < c)
    (hcover : ∀ word : List Γ, word ≠ [] → (∀ a ∈ word, a ∈ B) → word.sum ∈ C)
    (g : Γ) {R : Type v} [AddCommMonoid R] (F : List (List Γ) → R) :
    (∑ L ∈ (finite_coefficientBlocks hB hBpos g).toFinset, F L) =
      ∑ outer ∈ (finite_coefficientWords hC hCpos g).toFinset,
        ∑ L ∈ (finite_coefficientBlockFiber hB hBpos outer).toFinset, F L := by
  classical
  let S := (finite_coefficientBlocks hB hBpos g).toFinset
  let W := (finite_coefficientWords hC hCpos g).toFinset
  have hmaps : ∀ L ∈ S, L.map List.sum ∈ W := by
    intro L hL
    have hL' : L ∈ coefficientBlocks B g := by simpa [S] using hL
    simpa [W] using coefficientBlocks_map_sum_mem hcover hL'
  calc
    _ = ∑ outer ∈ W, ∑ L ∈ S with L.map List.sum = outer, F L :=
      (Finset.sum_fiberwise_of_maps_to hmaps F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro outer houter
      have houter' : outer ∈ coefficientWords C g := by simpa [W] using houter
      apply Finset.sum_congr ?_ (fun _ _ => rfl)
      ext L
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, S]
      exact (coefficientBlockFiber_iff hCpos houter' L).symm

/-- The full finite word/composition sum equals the full nested
outer/inner coefficient sum for any block weight. -/
theorem sum_coefficientWords_compositions_by_outer [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B C : Set Γ} (hB : B.IsPWO) (hC : C.IsPWO)
    (hBpos : ∀ b ∈ B, 0 < b) (hCpos : ∀ c ∈ C, 0 < c)
    (hcover : ∀ word : List Γ, word ≠ [] → (∀ a ∈ word, a ∈ B) → word.sum ∈ C)
    (g : Γ) {R : Type v} [AddCommMonoid R] (F : List (List Γ) → R) :
    (∑ word ∈ (finite_coefficientWords hB hBpos g).toFinset,
      ∑ A : Composition word.length, F (word.splitWrtComposition A)) =
      ∑ outer ∈ (finite_coefficientWords hC hCpos g).toFinset,
        ∑ L ∈ (finite_coefficientBlockFiber hB hBpos outer).toFinset, F L := by
  rw [sum_coefficientWords_compositions hB hBpos g F]
  exact sum_coefficientBlocks_by_outer hB hC hBpos hCpos hcover g F

/-- Specifying the block list is equivalent to choosing an actual inner
coefficient word independently at each outer position. -/
theorem coefficientBlockFiber_ofFn_iff [AddCommMonoid Γ] {B : Set Γ} (outer : List Γ)
    (r : Fin outer.length → List Γ) :
    List.ofFn r ∈ coefficientBlockFiber B outer ↔
      ∀ i, r i ∈ coefficientWords B (outer.get i) := by
  constructor
  · intro hL i
    have hsum : (fun j => (r j).sum) = outer.get := by
      apply List.ofFn_injective
      simpa only [List.map_ofFn, Function.comp_def, List.ofFn_get] using hL.1
    refine ⟨?_, congrFun hsum i⟩
    intro a ha
    exact hL.2 (r i) (List.mem_ofFn.mpr ⟨i, rfl⟩) a ha
  · intro hr
    refine ⟨?_, ?_⟩
    · simpa only [List.map_ofFn, Function.comp_def, List.ofFn_get] using
        congrArg List.ofFn (funext (fun i => (hr i).2))
    · intro word hw a ha
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact (hr i).1 a ha

/-- The actual block-sum fiber can be summed as the finite product of
its inner word fibers, with one choice for each outer position. -/
theorem sum_coefficientBlockFiber_eq_choices [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hB : B.IsPWO)
    (hpos : ∀ b ∈ B, 0 < b) (outer : List Γ)
    {R : Type v} [AddCommMonoid R] (F : List (List Γ) → R) :
    (∑ L ∈ (finite_coefficientBlockFiber hB hpos outer).toFinset, F L) =
      ∑ r ∈ Fintype.piFinset (fun i : Fin outer.length =>
        (finite_coefficientWords hB hpos (outer.get i)).toFinset), F (List.ofFn r) := by
  classical
  symm
  apply Finset.sum_bij (fun r _ => List.ofFn r)
  · intro r hr
    have hr' : ∀ i, r i ∈ coefficientWords B (outer.get i) := by
      simpa only [Fintype.mem_piFinset, Set.Finite.mem_toFinset] using hr
    simpa only [Set.Finite.mem_toFinset] using (coefficientBlockFiber_ofFn_iff outer r).mpr hr'
  · intro r _ s _ hrs
    exact List.ofFn_injective hrs
  · intro L hL
    have hL' : L ∈ coefficientBlockFiber B outer := by simpa using hL
    have hlen : L.length = outer.length := by simpa using congrArg List.length hL'.1
    rcases exists_ofFn_of_length hlen with ⟨r, hr⟩
    refine ⟨r, ?_, hr⟩
    have hr' : ∀ i, r i ∈ coefficientWords B (outer.get i) := by
      apply (coefficientBlockFiber_ofFn_iff outer r).mp
      rwa [hr]
    simpa only [Fintype.mem_piFinset, Set.Finite.mem_toFinset] using hr'
  · intro r _
    rfl

/-- Multilinearity turns the exact nested coefficient fiber into the
outer evaluation on the finite inner coefficient sums. No convergence
or symmetry of the multilinear coefficients is required. -/
theorem sum_coefficientWords_multilinear_blocks [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B C : Set Γ} (hB : B.IsPWO) (hC : C.IsPWO)
    (hBpos : ∀ b ∈ B, 0 < b) (hCpos : ∀ c ∈ C, 0 < c)
    (hcover : ∀ word : List Γ, word ≠ [] → (∀ a ∈ word, a ∈ B) → word.sum ∈ C)
    (g : Γ) {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : FormalMultilinearSeries ℝ E F) (f : List Γ → E) :
    (∑ word ∈ (finite_coefficientWords hB hBpos g).toFinset,
      ∑ A : Composition word.length,
        tupleWordWeight (fun k a => q k (fun j => f (a j)))
          (word.splitWrtComposition A)) =
      ∑ outer ∈ (finite_coefficientWords hC hCpos g).toFinset,
        q outer.length (fun i =>
          ∑ inner ∈ (finite_coefficientWords hB hBpos (outer.get i)).toFinset, f inner) := by
  classical
  rw [sum_coefficientWords_compositions_by_outer hB hC hBpos hCpos hcover g]
  apply Finset.sum_congr rfl
  intro outer _
  rw [sum_coefficientBlockFiber_eq_choices hB hBpos outer]
  simp_rw [tupleWordWeight_ofFn]
  exact ((q outer.length).map_sum_finset (fun _ inner => f inner)
    (fun i : Fin outer.length =>
      (finite_coefficientWords hB hBpos (outer.get i)).toFinset)).symm

#print axioms splitComposition_injective
#print axioms split_mem_coefficientBlocks
#print axioms coefficientBlocks_eq_split
#print axioms finite_coefficientBlocks
#print axioms sum_coefficientWords_compositions
#print axioms coefficientBlockFiber_mem_blocks
#print axioms finite_coefficientBlockFiber
#print axioms coefficientBlocks_map_sum_mem
#print axioms coefficientBlockFiber_iff
#print axioms sum_coefficientBlocks_by_outer
#print axioms sum_coefficientWords_compositions_by_outer
#print axioms coefficientBlockFiber_ofFn_iff
#print axioms sum_coefficientBlockFiber_eq_choices
#print axioms sum_coefficientWords_multilinear_blocks

end Hilbert16.Retest
