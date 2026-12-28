import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivInduction
import Hilbert16.CleanRoom.Calculus.PositiveDerivStep
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The finite graded closure of the labels read by the derivative induction

Starting from a finite set of labels whose jets of order at most `T` are wanted, one step of the relation adds the
labels of the live weighted raws of the fibers. Grade `r` is the set reached after `T - r` steps: the grades decrease,
a label of grade `r + 1` reads only labels of grade `r`, every grade is finite, and when the start lies under negative
prefixes and the symbol children of their own band are nonnegative, so does every grade. The weights and the fiber sizes
over the finite grade `0` and the finitely many short words are then bounded by one constant.
Source: `04-calculus.tex:356–402,513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

/-- One closure step: the set and the labels related to its members. -/
def closureStep {L : Type} (R : L → Set L) (A : Set L) : Set L := A ∪ ⋃ a ∈ A, R a

/-- Grade `r` of the closure of `N₀` below the order `T`: `T - r` closure steps. -/
def gradedClosure {L : Type} (R : L → Set L) (N₀ : Set L) (T r : ℕ) : Set L := (closureStep R)^[T - r] N₀

theorem subset_closureStep {L : Type} (R : L → Set L) (A : Set L) : A ⊆ closureStep R A :=
  subset_union_left

theorem gradedClosure_anti {L : Type} (R : L → Set L) (N₀ : Set L) (T r : ℕ) :
    gradedClosure R N₀ T (r + 1) ⊆ gradedClosure R N₀ T r := by
  unfold gradedClosure
  rcases Nat.lt_or_ge r T with h | h
  · have : T - r = (T - (r + 1)) + 1 := by omega
    rw [this, Function.iterate_succ_apply']
    exact subset_closureStep R _
  · have h1 : T - r = 0 := by omega
    have h2 : T - (r + 1) = 0 := by omega
    rw [h1, h2]

theorem gradedClosure_closed {L : Type} (R : L → Set L) (N₀ : Set L) {T r : ℕ} (hr : r < T) {a : L}
    (ha : a ∈ gradedClosure R N₀ T (r + 1)) : R a ⊆ gradedClosure R N₀ T r := by
  unfold gradedClosure at ha ⊢
  have : T - r = (T - (r + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply']
  intro b hb
  exact Or.inr (mem_biUnion ha hb)

theorem gradedClosure_finite {L : Type} (R : L → Set L) {N₀ : Set L} (h₀ : N₀.Finite) (hR : ∀ a, (R a).Finite)
    (T r : ℕ) : (gradedClosure R N₀ T r).Finite := by
  unfold gradedClosure
  generalize T - r = d
  induction d with
  | zero => exact h₀
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.union (ih.biUnion fun a _ => hR a)

theorem gradedClosure_subset {L : Type} (R : L → Set L) {N₀ P : Set L} (h₀ : N₀ ⊆ P)
    (hR : ∀ a ∈ P, R a ⊆ P) (T r : ℕ) : gradedClosure R N₀ T r ⊆ P := by
  unfold gradedClosure
  generalize T - r = d
  induction d with
  | zero => exact h₀
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    intro b hb
    rcases hb with hb | hb
    · exact ih hb
    · obtain ⟨a, ha, hb⟩ := mem_iUnion₂.mp hb
      exact hR a (ih ha) hb

theorem gradedClosure_subset_zero {L : Type} (R : L → Set L) (N₀ : Set L) (T : ℕ) :
    ∀ r, gradedClosure R N₀ T r ⊆ gradedClosure R N₀ T 0
  | 0 => le_rfl
  | r + 1 => (gradedClosure_anti R N₀ T r).trans (gradedClosure_subset_zero R N₀ T r)

theorem start_subset_gradedClosure {L : Type} (R : L → Set L) (N₀ : Set L) (T r : ℕ) :
    N₀ ⊆ gradedClosure R N₀ T r := by
  unfold gradedClosure
  generalize T - r = d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_closureStep R _)

#print axioms gradedClosure_anti
#print axioms gradedClosure_closed
#print axioms gradedClosure_finite
#print axioms gradedClosure_subset
#print axioms gradedClosure_subset_zero
#print axioms start_subset_gradedClosure

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The labels of the live weighted raws of the fibers of a label, over the words shorter than `T`.
Source: `04-calculus.tex:387–402,513–520`. -/
def liveFiberLabels (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (T : ℕ) (α : PacketLabel m) : Set (PacketLabel m) :=
  {l | ∃ v : List (ComplexDerivativeSlot (n + k)), v.length < T ∧ ∃ s : ComplexDerivativeSlot (n + k),
    ∃ q : Fin m, ∃ h : q.val < α.1.val,
      ∃ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        UnderPrefix p π ⟨α.1, idx.val.1⟩ ∧ UnderPrefix q 0 ⟨α.1, idx.val.2⟩ ∧ idx.val.1 ⟨q.val, h⟩ ≠ 0 ∧
          l = ⟨α.1, idx.val.1⟩}

theorem liveFiberLabels_finite (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (T : ℕ) (α : PacketLabel m) :
    (liveFiberLabels V S p π sign T α).Finite := by
  have hwords := List.finite_length_lt (ComplexDerivativeSlot (n + k)) T
  refine (hwords.biUnion fun v _ => finite_iUnion fun s => finite_iUnion fun q : Fin m =>
    finite_iUnion fun h : q.val < α.1.val =>
    finite_range fun idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2 =>
      (⟨α.1, idx.val.1⟩ : PacketLabel m)).subset ?_
  rintro l ⟨v, hv, s, q, h, idx, -, -, -, rfl⟩
  exact mem_biUnion (show v ∈ {v : List (ComplexDerivativeSlot (n + k)) | v.length < T} from hv)
    (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨h, ⟨idx, rfl⟩⟩⟩⟩)

/-- The live fiber labels of a label under a negative prefix lie under negative prefixes, when the children of the zero
prefix of every symbol at its own band are nonnegative. Source: `04-calculus.tex:513–520`. -/
theorem liveFiberLabels_negative (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (T : ℕ)
    (nonneg : ∀ v, v.length < T → ∀ s, ∀ q : Fin m, ∀ a ∈ (S v s q).tree.children sign q 0, 0 ≤ a)
    (α : PacketLabel m) (hα : NegativePrefixLabel α) :
    liveFiberLabels V S p π sign T α ⊆ {l | NegativePrefixLabel l} := by
  rintro l ⟨v, hv, s, q, h, idx, under, underS, live, rfl⟩
  exact closed_of_negativePrefix (V v) (S v s) p π sign (nonneg v hv s) α hα q h idx under underS live

#print axioms liveFiberLabels_finite
#print axioms liveFiberLabels_negative

/-- The closure of a finite set of labels under the live fiber labels has bounded weights and fiber sizes over the
short words. Source: `04-calculus.tex:513–526`. -/
theorem exists_weight_card_bounds (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (T : ℕ) {G : Set (PacketLabel m)} (hG : G.Finite) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ M : ℕ,
      (∀ v, v.length < T → ∀ s, ∀ α ∈ G, ∀ q : Fin m, ∀ h : q.val < α.1.val,
        ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
          |idx.val.1 ⟨q.val, h⟩| ≤ c) ∧
      (∀ v, v.length < T → ∀ s, ∀ α ∈ G, ∀ q : Fin m,
        Fintype.card (RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2) ≤ M) := by
  have hwords := List.finite_length_lt (ComplexDerivativeSlot (n + k)) T
  let weights : Set ℝ := ⋃ v ∈ {v : List (ComplexDerivativeSlot (n + k)) | v.length < T}, ⋃ s, ⋃ α ∈ G, ⋃ q : Fin m,
    ⋃ h : q.val < α.1.val, range fun idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0)
      sign α.1 α.2 => |idx.val.1 ⟨q.val, h⟩|
  let cards : Set ℕ := ⋃ v ∈ {v : List (ComplexDerivativeSlot (n + k)) | v.length < T}, ⋃ s, ⋃ α ∈ G,
    range fun q : Fin m =>
      Fintype.card (RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2)
  have hw : weights.Finite := hwords.biUnion fun v _ => finite_iUnion fun s => hG.biUnion fun α _ =>
    finite_iUnion fun q => finite_iUnion fun h => finite_range _
  have hc : cards.Finite := hwords.biUnion fun v _ => finite_iUnion fun s => hG.biUnion fun α _ => finite_range _
  obtain ⟨c, hcb⟩ := hw.bddAbove
  obtain ⟨M, hMb⟩ := hc.bddAbove
  refine ⟨max c 0, le_max_right _ _, M, ?_, ?_⟩
  · intro v hv s α hα q h idx
    refine le_trans (hcb ?_) (le_max_left _ _)
    exact mem_biUnion (show v ∈ {v : List (ComplexDerivativeSlot (n + k)) | v.length < T} from hv)
      (mem_iUnion.mpr ⟨s, mem_biUnion hα (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨h, ⟨idx, rfl⟩⟩⟩)⟩)
  · intro v hv s α hα q
    exact hMb (mem_biUnion (show v ∈ {v : List (ComplexDerivativeSlot (n + k)) | v.length < T} from hv)
      (mem_iUnion.mpr ⟨s, mem_biUnion hα ⟨q, rfl⟩⟩))

#print axioms exists_weight_card_bounds

/-- The order bound on the graded closure of a finite set of labels under the live fiber labels: the labels of the
start have their jets at `w` bounded, with one factor from the weights and fiber sizes over the finite closure, chosen
before the point. Source: `04-calculus.tex:356–402,513–526`. -/
theorem norm_germJet_le_on_closure (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (N₀ : Set (PacketLabel m)) (finite : N₀.Finite) (T : ℕ)
    (deriv : ∀ v s α, (V (s :: v)).raw sign α = derivRaw (V v) (S v s) p π s sign α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : Tag) (x : ComplexSpace (n + k)) (B Y : ℝ), 0 ≤ B → 0 ≤ Y →
      (∀ v s, v.length + 1 ≤ T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        Nonempty (RepresentativeAt ((V (s :: v)).raw sign α) t x)) →
      (∀ v, v.length < T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        reachableRawPrefix (V v).tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2) →
      (∀ v, v.length < T → ∀ s, ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0, ∀ q : Fin m,
        q.val < α.1.val →
        ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
          UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → ∀ u : List (ComplexDerivativeSlot (n + k)), u.length < T →
            ‖germJet ((S v s q).raw sign ⟨α.1, idx.val.2⟩) t x u‖ ≤ Y) →
      (∀ v, v.length ≤ T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        ‖germJet ((V v).raw sign α) t x []‖ ≤ B) →
      ∀ v w, v.length + w.length ≤ T → ∀ α ∈ N₀,
        ‖germJet ((V v).raw sign α) t x w‖ ≤ orderBound B (A * Y) w.length := by
  set R := liveFiberLabels V S p π sign T
  set G := gradedClosure R N₀ T
  have hG0 : (G 0).Finite := gradedClosure_finite R finite (liveFiberLabels_finite V S p π sign T) T 0
  obtain ⟨c, hc0, M, hc, hM⟩ := exists_weight_card_bounds V S p π sign T hG0
  have sub := gradedClosure_subset_zero R N₀ T
  refine ⟨m * M * c, by positivity, fun t x B Y hB hY0 rep reach hY base v w hT α hα => ?_⟩
  exact norm_germJet_le_of_derivative_family_graded V S p π sign G (gradedClosure_anti R N₀ T) T hB hY0 hc0 deriv
    (fun v s hv r α hα => rep v s hv α (sub r hα)) (fun v hv r α hα => reach v hv α (sub r hα))
    (fun v hv s r α hα => hY v hv s α (sub r hα))
    (fun v hv s r α hα => hc v hv s α (sub r hα)) (fun v hv s r α hα => hM v hv s α (sub r hα))
    (fun v hv s r hr α hα q h idx under underS live =>
      gradedClosure_closed R N₀ hr hα ⟨v, hv, s, q, h, idx, under, underS, live, rfl⟩)
    (fun v hv r α hα => base v hv α (sub r hα)) v w hT α (start_subset_gradedClosure R N₀ T _ hα)

#print axioms norm_germJet_le_on_closure

/-- Every grade of the closure of labels under negative prefixes lies under negative prefixes, when the children of the
zero prefix of every symbol at its own band are nonnegative. Source: `04-calculus.tex:513–520`. -/
theorem gradedClosure_negative (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (T : ℕ)
    (nonneg : ∀ v, v.length < T → ∀ s, ∀ q : Fin m, ∀ a ∈ (S v s q).tree.children sign q 0, 0 ≤ a)
    {N₀ : Set (PacketLabel m)} (start : ∀ α ∈ N₀, NegativePrefixLabel α) (r : ℕ) :
    ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T r, NegativePrefixLabel α :=
  gradedClosure_subset _ (P := {l | NegativePrefixLabel l}) start
    (fun α hα => liveFiberLabels_negative V S p π sign T nonneg α hα) T r

#print axioms gradedClosure_negative

end Hilbert16.CleanRoom
