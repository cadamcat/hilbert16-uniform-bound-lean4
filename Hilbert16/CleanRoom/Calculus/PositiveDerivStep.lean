import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivInduction
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # One derivative order, at one lifted point

The jet of a raw at an extended word `w ++ [s]` is the jet of the derivative raw at `w` minus the Leibniz sums of the
weighted raws with the owning symbols over the finite fibers. When the live weighted raws of the fibers lie in a set of
labels whose jets with at most `|w|` derivatives are at most `X`, the symbol jets are at most `Y`, the weights at most
`c` and the fibers have at most `M` pairs, the jet of the raw at `w ++ [s]` is at most the jet of the derivative raw at
`w` plus `m M c Y 2^|w| X`. This is the step of the induction on the derivative order.
Source: `04-calculus.tex:513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open scoped BigOperators

/-- A word has `2 ^ |w|` splits. -/
theorem wordSplits_length_eq {d : ℕ} : ∀ w : List (ComplexDerivativeSlot d), (wordSplits w).length = 2 ^ w.length
  | [] => rfl
  | s :: rest => by
    simp only [wordSplits, List.length_append, List.length_map, wordSplits_length_eq rest, List.length_cons, pow_succ]
    ring

/-- A list sum of complex numbers bounded termwise. -/
theorem norm_list_map_sum_le {β : Type} (l : List β) (f : β → ℂ) {K : ℝ} (h : ∀ a ∈ l, ‖f a‖ ≤ K) :
    ‖(l.map f).sum‖ ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    calc ‖f a + (l.map f).sum‖ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ K + l.length * K := add_le_add ha hl
      _ = (l.length + 1) * K := by ring

section Reps

variable {Tag : Type} {d : ℕ}

/-- A representative of a right fold of sums has representatives of every summand at the same lifted point. -/
theorem foldr_add_rep {ι : Type} (P : ι → LiftedFunction Tag d) (qs : List ι) {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)) t x) :
    ∀ q ∈ qs, Nonempty (RepresentativeAt (P q) t x) := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons a qs ih =>
    simp only [List.foldr_cons] at r
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩⟩
    · exact ih ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩ q hq

end Reps

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The left factor of a raw product has a representative at the lifted point of a representative of the product. -/
def rawProduct_leftRep {A B : RawCoefficientFamily Tag m n k b} {sign : Bool} {e : Fin (m + 1)} {μ : Space e.val}
    {t : Tag} {x : ComplexSpace (n + k)} (r : RepresentativeAt (liftedRawProduct A B sign e μ) t x)
    (idx : RawProductIndex A B sign e μ) : RepresentativeAt (A.raw sign ⟨e, idx.val.1⟩) t x :=
  ⟨r.representative.left idx, ((r.representative.mem_domain x).mp r.contains idx).1,
    (r.representative.left_lift idx).trans r.same_lift⟩

/-- One derivative order at one lifted point: the jet of a raw at `w ++ [s]` is at most the jet of the derivative raw
at `w` plus `m M c Y 2^|w| X`, when the live weighted raws of the fibers with a live symbol factor lie in a set of labels
with jets at most `X`
for at most `|w|` derivatives, the symbol jets are at most `Y`, the weights at most `c`, the fibers at most `M` pairs.
Source: `04-calculus.tex:513–526`. -/
theorem norm_germJet_raw_slot_le (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (s : ComplexDerivativeSlot (n + k)) (sign : Bool) (α : PacketLabel m) {t : Tag}
    {x : ComplexSpace (n + k)} (r : RepresentativeAt (derivRaw V S p π s sign α) t x)
    (reach : reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2)
    (N : Set (PacketLabel m)) (w : List (ComplexDerivativeSlot (n + k))) {X Y c : ℝ} {M : ℕ}
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hc0 : 0 ≤ c)
    (hX : ∀ l ∈ N, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ w.length →
      ‖germJet (V.raw sign l) t x u‖ ≤ X)
    (hY : ∀ q : Fin m, q.val < α.1.val →
      ∀ idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
        UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ w.length →
          ‖germJet ((S q).raw sign ⟨α.1, idx.val.2⟩) t x u‖ ≤ Y)
    (hc : ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
        |idx.val.1 ⟨q.val, h⟩| ≤ c)
    (hM : ∀ q : Fin m,
      Fintype.card (RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) ≤ M)
    (closed : ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
        UnderPrefix p π ⟨α.1, idx.val.1⟩ → UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → idx.val.1 ⟨q.val, h⟩ ≠ 0 →
          (⟨α.1, idx.val.1⟩ : PacketLabel m) ∈ N) :
    ‖germJet (V.raw sign α) t x (w ++ [s])‖ ≤
      ‖germJet (derivRaw V S p π s sign α) t x w‖ + (m * M * c * Y) * 2 ^ w.length * X := by
  classical
  have identity := germJet_derivRaw V S p π s sign α r w
  rw [if_pos reach] at identity
  have hrest : 0 ≤ (m * M * c * Y) * 2 ^ w.length * X := by positivity
  by_cases hle : α.1.val ≤ p.val
  · rw [if_pos hle, add_zero] at identity
    rw [← identity]
    linarith
  · rw [if_neg hle] at identity
    set qs := (bandsFrom p).toList.filter fun q => q.val < α.1.val with hqs
    have heq : derivRaw V S p π s sign α = liftedAdd (derivSlotTerm V s sign α) (mixedRaw V S p π sign α) := by
      rw [derivRaw, if_neg hle]
    let r' := heq ▸ r
    let rm : RepresentativeAt (mixedRaw V S p π sign α) t x :=
      ⟨r'.representative.repG, r'.contains.2, r'.representative.coherentG.trans r'.same_lift⟩
    have reps := foldr_add_rep
      (fun q => liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) qs rm
    -- one band
    have band : ∀ q ∈ qs,
        ‖germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w‖ ≤
          M * (2 ^ w.length * (c * X * Y)) := by
      intro q hq
      have hql : q.val < α.1.val := by
        rw [hqs, List.mem_filter] at hq
        exact of_decide_eq_true hq.2
      obtain ⟨rq⟩ := reps q hq
      rw [germJet_liftedRawProduct _ _ sign α.1 α.2 rq w]
      have hterm : ∀ idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
          ‖((wordSplits w).map fun sp =>
            germJet ((weightFamily V p π q).raw sign ⟨α.1, idx.val.1⟩) t x sp.1 *
              germJet ((prefixFamily (S q) q 0).raw sign ⟨α.1, idx.val.2⟩) t x sp.2).sum‖ ≤
            2 ^ w.length * (c * X * Y) := by
        intro idx
        have hpt : ∀ sp ∈ wordSplits w,
            ‖germJet ((weightFamily V p π q).raw sign ⟨α.1, idx.val.1⟩) t x sp.1 *
              germJet ((prefixFamily (S q) q 0).raw sign ⟨α.1, idx.val.2⟩) t x sp.2‖ ≤ c * X * Y := by
          intro sp hsp
          have hlen := wordSplits_length w sp hsp
          have h1 : sp.1.length ≤ w.length := by omega
          have h2 : sp.2.length ≤ w.length := by omega
          rw [norm_mul]
          by_cases hpre : UnderPrefix q 0 ⟨α.1, idx.val.2⟩
          · have hleft : ‖germJet ((weightFamily V p π q).raw sign ⟨α.1, idx.val.1⟩) t x sp.1‖ ≤ c * X := by
              rw [germJet_weightFamily V p π q sign ⟨α.1, idx.val.1⟩ (rawProduct_leftRep rq idx) sp.1]
              split_ifs with hlive
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                by_cases hzero : idx.val.1 ⟨q.val, hql⟩ = 0
                · have hz : (⟨α.1, idx.val.1⟩ : PacketLabel m).2 ⟨q.val, hlive.1⟩ = 0 := hzero
                  rw [hz, abs_zero, zero_mul]
                  positivity
                · exact mul_le_mul (hc q hql idx) (hX _ (closed q hql idx hlive.2 hpre hzero) sp.1 h1)
                    (norm_nonneg _) hc0
              · rw [norm_zero]
                positivity
            have hright : ‖germJet ((prefixFamily (S q) q 0).raw sign ⟨α.1, idx.val.2⟩) t x sp.2‖ ≤ Y := by
              rw [germJet_prefixFamily (S q) q sign ⟨α.1, idx.val.2⟩ sp.2, if_pos hpre]
              exact hY q hql idx hpre sp.2 h2
            exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
          · rw [germJet_prefixFamily (S q) q sign ⟨α.1, idx.val.2⟩ sp.2, if_neg hpre, norm_zero, mul_zero]
            positivity
        have hsplit := norm_list_map_sum_le (wordSplits w) (fun sp =>
            germJet ((weightFamily V p π q).raw sign ⟨α.1, idx.val.1⟩) t x sp.1 *
              germJet ((prefixFamily (S q) q 0).raw sign ⟨α.1, idx.val.2⟩) t x sp.2) hpt
        rw [wordSplits_length_eq] at hsplit
        exact hsplit.trans_eq (by push_cast; ring)
      calc _ ≤ ∑ idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
              ‖((wordSplits w).map fun sp =>
                germJet ((weightFamily V p π q).raw sign ⟨α.1, idx.val.1⟩) t x sp.1 *
                  germJet ((prefixFamily (S q) q 0).raw sign ⟨α.1, idx.val.2⟩) t x sp.2).sum‖ := norm_sum_le _ _
        _ ≤ ∑ _idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2,
              2 ^ w.length * (c * X * Y) := Finset.sum_le_sum fun idx _ => hterm idx
        _ = (Fintype.card (RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) : ℝ) *
              (2 ^ w.length * (c * X * Y)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ M * (2 ^ w.length * (c * X * Y)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hM q) (by positivity)
    have hlen : (qs.length : ℝ) ≤ m := by
      have h1 : qs.length ≤ (bandsFrom p).toList.length := List.length_filter_le _ _
      have h2 : (bandsFrom p).toList.length ≤ m := by
        rw [Finset.length_toList]
        simpa only [Fintype.card_fin] using Finset.card_le_univ (bandsFrom p)
      exact_mod_cast h1.trans h2
    have hmixed : ‖(qs.map fun q =>
        germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w).sum‖ ≤
          (m * M * c * Y) * 2 ^ w.length * X := by
      have h := norm_list_map_sum_le qs (fun q =>
        germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w) band
      calc _ ≤ qs.length * (M * (2 ^ w.length * (c * X * Y))) := h
        _ ≤ m * (M * (2 ^ w.length * (c * X * Y))) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = _ := by ring
    have hsolve : germJet (V.raw sign α) t x (w ++ [s]) =
        germJet (derivRaw V S p π s sign α) t x w - (qs.map fun q =>
          germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w).sum := by
      rw [identity]
      ring
    rw [hsolve]
    calc _ ≤ ‖germJet (derivRaw V S p π s sign α) t x w‖ + ‖(qs.map fun q =>
          germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w).sum‖ :=
          norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hmixed

#print axioms wordSplits_length_eq
#print axioms foldr_add_rep
#print axioms norm_germJet_raw_slot_le

/-- All derivative orders at one lifted point. Members of a derivative family are indexed by their derivative histories:
the raws of the member `s :: v` are the derivative raws of the member `v` in the slot `s` with its owning symbols. When
the raws of every member of history at most `T` are at most `B` at the empty word on a set of labels closed under the
live weighted fibers, with reachable prefixes, symbol jets at most `Y`, weights at most `c` and fibers of at most `M`
pairs, every jet of a member at a word with history plus word length at most `T` is at most
`orderBound B (m M c Y) |w|`. Source: `04-calculus.tex:513–526`. -/
theorem norm_germJet_le_of_derivative_family (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) {t : Tag} {x : ComplexSpace (n + k)} (N : Set (PacketLabel m)) (T : ℕ) {B Y c : ℝ} {M : ℕ}
    (hB : 0 ≤ B) (hY0 : 0 ≤ Y) (hc0 : 0 ≤ c)
    (deriv : ∀ v s α, (V (s :: v)).raw sign α = derivRaw (V v) (S v s) p π s sign α)
    (rep : ∀ v s, v.length + 1 ≤ T → ∀ α ∈ N, Nonempty (RepresentativeAt ((V (s :: v)).raw sign α) t x))
    (reach : ∀ v, v.length < T → ∀ α ∈ N, reachableRawPrefix (V v).tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2)
    (hY : ∀ v, v.length < T → ∀ s q μ, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length < T →
      ‖germJet ((S v s q).raw sign μ) t x u‖ ≤ Y)
    (hc : ∀ v s, ∀ α ∈ N, ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        |idx.val.1 ⟨q.val, h⟩| ≤ c)
    (hM : ∀ v s, ∀ α ∈ N, ∀ q : Fin m,
      Fintype.card (RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2) ≤ M)
    (closed : ∀ v s, ∀ α ∈ N, ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        UnderPrefix p π ⟨α.1, idx.val.1⟩ → UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → idx.val.1 ⟨q.val, h⟩ ≠ 0 →
          (⟨α.1, idx.val.1⟩ : PacketLabel m) ∈ N)
    (base : ∀ v, v.length ≤ T → ∀ α ∈ N, ‖germJet ((V v).raw sign α) t x []‖ ≤ B) :
    ∀ v w, v.length + w.length ≤ T → ∀ α ∈ N,
      ‖germJet ((V v).raw sign α) t x w‖ ≤ orderBound B (m * M * c * Y) w.length := by
  apply jet_le_orderBound N (fun v l w => germJet ((V v).raw sign l) t x w) T hB (by positivity) base
  intro v s w hT l hl X hX0 hlow
  obtain ⟨r⟩ := rep v s (by omega) l hl
  have r' : RepresentativeAt (derivRaw (V v) (S v s) p π s sign l) t x := deriv v s l ▸ r
  have h := norm_germJet_raw_slot_le (V v) (S v s) p π s sign l r' (reach v (by omega) l hl) N w hX0 hY0 hc0 hlow
    (fun q _ idx _ u hu => hY v (by omega) s q _ u (by omega)) (hc v s l hl) (hM v s l hl) (closed v s l hl)
  rw [← deriv v s l] at h
  exact h

#print axioms norm_germJet_le_of_derivative_family

/-- A label whose first nonzero coordinate is negative: it lies under a negative prefix, in a zero formal subtree. -/
def NegativePrefixLabel {m : ℕ} (α : PacketLabel m) : Prop :=
  ∃ i : Fin α.1.val, α.2 i < 0 ∧ ∀ i' : Fin α.1.val, i'.val < i.val → α.2 i' = 0

/-- The weighted raw of a live fiber pair at a label under a negative prefix lies under a negative prefix, when the
symbol label is under the zero prefix of its band and nonnegative there. Positive prefixes do not contribute.
Source: `04-calculus.tex:513–520`. -/
theorem negativePrefixLabel_of_fiber {m : ℕ} {e : Fin (m + 1)} {α l μ : Space e.val}
    (hα : NegativePrefixLabel (⟨e, α⟩ : PacketLabel m)) (sum : l + μ = α) (q : Fin m) (hq : q.val < e.val)
    (under : UnderPrefix q 0 (⟨e, μ⟩ : PacketLabel m)) (nonneg : 0 ≤ μ ⟨q.val, hq⟩) (live : l ⟨q.val, hq⟩ ≠ 0) :
    NegativePrefixLabel (⟨e, l⟩ : PacketLabel m) := by
  obtain ⟨i₀, hneg, hzero⟩ := hα
  obtain ⟨hle, hμ⟩ := under
  have hμ' : ∀ i : Fin e.val, i.val < q.val → μ i = 0 := fun i hi => by
    have := hμ ⟨i.val, hi⟩
    simpa using this
  have hl : ∀ i, l i = α i - μ i := fun i => by
    have := congrFun sum i
    simp only [Pi.add_apply] at this
    linarith
  change ∃ i : Fin e.val, l i < 0 ∧ ∀ i' : Fin e.val, i'.val < i.val → l i' = 0
  change ∀ i' : Fin e.val, i'.val < i₀.val → α i' = 0 at hzero
  change α i₀ < 0 at hneg
  rcases lt_or_ge q.val i₀.val with hlt | hge
  · refine ⟨⟨q.val, hq⟩, ?_, fun i' hi' => ?_⟩
    · have hαq : α ⟨q.val, hq⟩ = 0 := hzero _ hlt
      have := hl ⟨q.val, hq⟩
      exact lt_of_le_of_ne (by linarith) live
    · rw [hl, hzero i' (lt_trans hi' hlt), hμ' i' hi', sub_zero]
  · refine ⟨i₀, ?_, fun i' hi' => ?_⟩
    · rcases lt_or_eq_of_le hge with hlt' | heq
      · rw [hl, hμ' i₀ hlt', sub_zero]
        exact hneg
      · have hi : i₀ = ⟨q.val, hq⟩ := Fin.ext heq
        rw [hl]
        subst hi
        linarith
    · rw [hl, hzero i' hi', hμ' i' (lt_of_lt_of_le hi' hge), sub_zero]

#print axioms negativePrefixLabel_of_fiber

/-- The closure hypothesis of the order step for the labels under negative prefixes, when the children of the zero
prefix of every symbol at its own band are nonnegative. Source: `04-calculus.tex:356–402,513–520`. -/
theorem closed_of_negativePrefix (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (sign : Bool)
    (nonneg : ∀ q : Fin m, ∀ a ∈ (S q).tree.children sign q 0, 0 ≤ a)
    (α : PacketLabel m) (hα : NegativePrefixLabel α) (q : Fin m) (h : q.val < α.1.val)
    (idx : RawProductIndex (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2)
    (_ : UnderPrefix p π ⟨α.1, idx.val.1⟩) (under : UnderPrefix q 0 ⟨α.1, idx.val.2⟩)
    (live : idx.val.1 ⟨q.val, h⟩ ≠ 0) : NegativePrefixLabel (⟨α.1, idx.val.1⟩ : PacketLabel m) := by
  have hmem := (Set.Finite.mem_toFinset _).mp idx.property
  obtain ⟨_, reachS, sum⟩ := hmem
  obtain ⟨hle, hzero⟩ := under
  have hprefix : (fun l : Fin q.val => idx.val.2 ⟨l.val, lt_trans l.isLt h⟩) = 0 := by
    funext l
    have := hzero l
    simpa using this
  have hchild : idx.val.2 ⟨q.val, h⟩ ∈ (S q).tree.children sign q
      (fun l : Fin q.val => idx.val.2 ⟨l.val, lt_trans l.isLt h⟩) := reachS ⟨q.val, h⟩
  rw [hprefix] at hchild
  exact negativePrefixLabel_of_fiber hα sum q h ⟨hle, hzero⟩ (nonneg q _ hchild) live

#print axioms closed_of_negativePrefix

/-- The order bound of the derivative family on graded label sets: a fiber of a label of grade `r + 1` with a live
weight reads a label of grade `r`. Source: `04-calculus.tex:356–402,513–520`. -/
theorem norm_germJet_le_of_derivative_family_graded
    (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) {t : Tag} {x : ComplexSpace (n + k)} (G : ℕ → Set (PacketLabel m))
    (anti : ∀ r, G (r + 1) ⊆ G r) (T : ℕ) {B Y c : ℝ} {M : ℕ}
    (hB : 0 ≤ B) (hY0 : 0 ≤ Y) (hc0 : 0 ≤ c)
    (deriv : ∀ v s α, (V (s :: v)).raw sign α = derivRaw (V v) (S v s) p π s sign α)
    (rep : ∀ v s, v.length + 1 ≤ T → ∀ r, ∀ α ∈ G r, Nonempty (RepresentativeAt ((V (s :: v)).raw sign α) t x))
    (reach : ∀ v, v.length < T → ∀ r, ∀ α ∈ G r,
      reachableRawPrefix (V v).tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2)
    (hY : ∀ v, v.length < T → ∀ s r, ∀ α ∈ G r, ∀ q : Fin m, q.val < α.1.val →
      ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → ∀ u : List (ComplexDerivativeSlot (n + k)), u.length < T →
          ‖germJet ((S v s q).raw sign ⟨α.1, idx.val.2⟩) t x u‖ ≤ Y)
    (hc : ∀ v, v.length < T → ∀ s r, ∀ α ∈ G r, ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        |idx.val.1 ⟨q.val, h⟩| ≤ c)
    (hM : ∀ v, v.length < T → ∀ s r, ∀ α ∈ G r, ∀ q : Fin m,
      Fintype.card (RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2) ≤ M)
    (closed : ∀ v, v.length < T → ∀ s r, r < T → ∀ α ∈ G (r + 1), ∀ q : Fin m, ∀ h : q.val < α.1.val,
      ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
        UnderPrefix p π ⟨α.1, idx.val.1⟩ → UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → idx.val.1 ⟨q.val, h⟩ ≠ 0 →
          (⟨α.1, idx.val.1⟩ : PacketLabel m) ∈ G r)
    (base : ∀ v, v.length ≤ T → ∀ r, ∀ α ∈ G r, ‖germJet ((V v).raw sign α) t x []‖ ≤ B) :
    ∀ v w, v.length + w.length ≤ T → ∀ α ∈ G w.length,
      ‖germJet ((V v).raw sign α) t x w‖ ≤ orderBound B (m * M * c * Y) w.length := by
  apply jet_le_orderBound_graded G anti (fun v l w => germJet ((V v).raw sign l) t x w) T hB (by positivity) base
  intro v s w hT l hl X hX0 hlow
  obtain ⟨r⟩ := rep v s (by omega) _ l hl
  have r' : RepresentativeAt (derivRaw (V v) (S v s) p π s sign l) t x := deriv v s l ▸ r
  have h := norm_germJet_raw_slot_le (V v) (S v s) p π s sign l r' (reach v (by omega) _ l hl) (G w.length) w hX0
    hY0 hc0 hlow (fun q hq idx under u hu => hY v (by omega) s _ l hl q hq idx under u (by omega)) (hc v (by omega) s _ l hl)
    (hM v (by omega) s _ l hl) (closed v (by omega) s w.length (by omega) l hl)
  rw [← deriv v s l] at h
  exact h

#print axioms norm_germJet_le_of_derivative_family_graded

end Hilbert16.CleanRoom
