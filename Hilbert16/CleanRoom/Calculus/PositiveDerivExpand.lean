import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Mathlib
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
/-! # One derivative step at a zero or negative prefix, and the decay of its mixed part

The raw of the kept derivative at a label whose prefix is a branch is the slot jet of the raw plus, beyond the first
band, the mixed part: the sums over the bands `q` below the band of the label, over the finite fiber of the label and
over the splits of the word, of the weighted raws times the symbol raws. When the label is zero or negative (its first
nonzero coordinate negative) and the symbol children at their own band under the zero prefix are nonnegative, every
weighted raw which does not vanish sits at a negative label: the symbol part has a zero prefix before `q` and a
nonnegative coordinate `q`, and the weight is the coordinate `q` of the raw label. So along a sequence of lifted
points, when the jets of the raws at reachable negative labels decay fast and the symbol jets grow at most
exponentially, the mixed part decays fast.
Source: `04-calculus.tex:245–313,356–402,494–534`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label coordinate vector whose first nonzero coordinate is negative. -/
def FirstNegative {d : ℕ} (α : Space d) : Prop :=
  ∃ r : Fin d, (∀ i < r, α i = 0) ∧ α r < 0

/-- In a decomposition `p₁ + p₂ = α` of a zero or negative vector with `p₂` zero before `q` and nonnegative at `q`, a
nonzero coordinate `q` of `p₁` makes `p₁` negative. -/
theorem firstNegative_of_split {d : ℕ} {α p₁ p₂ : Space d} (hα : α = 0 ∨ FirstNegative α) (hsum : p₁ + p₂ = α)
    {q : ℕ} (hq : q < d) (hq₂ : 0 ≤ p₂ ⟨q, hq⟩) (hpre : ∀ i : Fin d, i.val < q → p₂ i = 0)
    (hw : p₁ ⟨q, hq⟩ ≠ 0) : FirstNegative p₁ := by
  have hp₁ : ∀ i, p₁ i = α i - p₂ i := fun i => by
    rw [← hsum, Pi.add_apply]
    ring
  have before : ∀ i : Fin d, i.val < q → p₁ i = α i := fun i hi => by rw [hp₁, hpre i hi, sub_zero]
  rcases hα with rfl | ⟨r, hr0, hrneg⟩
  · refine ⟨⟨q, hq⟩, fun i hi => by rw [before i hi]; rfl, ?_⟩
    have h1 : p₁ ⟨q, hq⟩ = -p₂ ⟨q, hq⟩ := by rw [hp₁, Pi.zero_apply, zero_sub]
    rcases lt_or_eq_of_le hq₂ with h | h
    · rw [h1]
      linarith
    · exact absurd (by rw [h1, ← h, neg_zero]) hw
  · by_cases hrq : r.val < q
    · exact ⟨r, fun i hi => by rw [before i (lt_trans hi hrq)]; exact hr0 i hi,
        by rw [before r hrq]; exact hrneg⟩
    · push Not at hrq
      have hαq : α ⟨q, hq⟩ ≤ 0 := by
        rcases lt_or_eq_of_le hrq with h | h
        · exact (hr0 ⟨q, hq⟩ h).le
        · have : (⟨q, hq⟩ : Fin d) = r := Fin.ext h
          rw [this]
          exact hrneg.le
      refine ⟨⟨q, hq⟩, fun i hi => ?_, ?_⟩
      · rw [before i hi]
        exact hr0 i (lt_of_lt_of_le hi hrq)
      · have hle : p₁ ⟨q, hq⟩ ≤ 0 := by rw [hp₁]; linarith
        exact lt_of_le_of_ne hle hw

/-- A representative of a right fold of sums gives a representative of each summand. -/
theorem rep_of_mem_foldr {d : ℕ} {ι : Type} (P : ι → LiftedFunction Tag d) {qs : List ι} {t : Tag}
    {x : ComplexSpace d} (r : RepresentativeAt (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)) t x)
    {q : ι} (hq : q ∈ qs) : Nonempty (RepresentativeAt (P q) t x) := by
  induction qs with
  | nil => simp at hq
  | cons q' qs ih =>
    simp only [List.foldr_cons] at r
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩⟩
    · exact ih ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩ hq'

/-- The bands of the mixed part of a derivative owned at the first band, below a band `e`. -/
def mixedBands (hm : 0 < m) (e : Fin (m + 1)) : List (Fin m) :=
  (bandsFrom (⟨0, hm⟩ : Fin m)).toList.filter fun q => q.val < e.val

/-- The jets of the mixed part of the derivative owned at the first band, at a label of band `e`. -/
def mixedJet (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m) (sign : Bool)
    (e : Fin (m + 1)) (α : Space e.val) (t : Tag) (x : ComplexSpace (n + k))
    (w : List (ComplexDerivativeSlot (n + k))) : ℂ :=
  if e.val ≤ 0 then 0 else
    ((mixedBands hm e).map fun q =>
      germJet (liftedRawProduct (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α) t x w).sum

/-- At a lifted point of the derivative raw at a reachable label, the slot-extended jet of the raw is the jet of the
derivative raw minus the mixed jet. Source: `04-calculus.tex:387–402,513–520`. -/
theorem germJet_slot_eq (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (e : Fin (m + 1)) (α : Space e.val) {t : Tag}
    {x : ComplexSpace (n + k)} (r : RepresentativeAt (derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) t x)
    (reach : reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp e.isLt) α) (w : List (ComplexDerivativeSlot (n + k))) :
    germJet (V.raw sign ⟨e, α⟩) t x (w ++ [slot]) =
      germJet (derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) t x w - mixedJet V S hm sign e α t x w := by
  rw [germJet_derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩ r w, if_pos reach]
  unfold mixedJet mixedBands
  ring

/-- A representative of the derivative raw at a label of a band past the first gives one of each product of its mixed
part. -/
theorem rep_product_of_derivRaw (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (e : Fin (m + 1)) (α : Space e.val) {t : Tag}
    {x : ComplexSpace (n + k)} (r : RepresentativeAt (derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) t x)
    (he : ¬ e.val ≤ 0) {q : Fin m} (hq : q ∈ mixedBands hm e) :
    Nonempty (RepresentativeAt (liftedRawProduct (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α)
      t x) := by
  have heq : derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩ =
      liftedAdd (derivSlotTerm V slot sign ⟨e, α⟩) (mixedRaw V S ⟨0, hm⟩ 0 sign ⟨e, α⟩) := by
    rw [derivRaw, if_neg he]
  let r' := heq ▸ r
  let rm : RepresentativeAt (mixedRaw V S ⟨0, hm⟩ 0 sign ⟨e, α⟩) t x :=
    ⟨r'.representative.repG, r'.contains.2, r'.representative.coherentG.trans r'.same_lift⟩
  exact rep_of_mem_foldr (fun q => liftedRawProduct (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α)
    rm hq

open Classical in
/-- The jets of a product of the mixed part at a lifted point, written with the weights and the symbol prefixes. -/
theorem germJet_mixedProduct (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m)
    (q : Fin m) (sign : Bool) (e : Fin (m + 1)) (α : Space e.val) {t : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (liftedRawProduct (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α) t x)
    (w : List (ComplexDerivativeSlot (n + k))) :
    germJet (liftedRawProduct (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α) t x w =
      ∑ p : RawProductIndex (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α,
        ((wordSplits w).map fun s =>
          (if h : q.val < e.val ∧ UnderPrefix (⟨0, hm⟩ : Fin m) 0 ⟨e, p.val.1⟩ then
              ((p.val.1 ⟨q.val, h.1⟩ : ℝ) : ℂ) * germJet (V.raw sign ⟨e, p.val.1⟩) t x s.1 else 0) *
            (if UnderPrefix q 0 ⟨e, p.val.2⟩ then germJet ((S q).raw sign ⟨e, p.val.2⟩) t x s.2 else 0)).sum := by
  rw [germJet_liftedRawProduct _ _ sign e α r w]
  set R := r.representative
  have hmem := (R.mem_domain x).mp r.contains
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  refine List.map_congr_left fun s _ => ?_
  let rl : RepresentativeAt ((weightFamily V ⟨0, hm⟩ 0 q).raw sign ⟨e, p.val.1⟩) t x :=
    ⟨R.left p, (hmem p).1, (R.left_lift p).trans r.same_lift⟩
  rw [germJet_weightFamily V ⟨0, hm⟩ 0 q sign ⟨e, p.val.1⟩ rl s.1, germJet_prefixFamily (S q) q sign ⟨e, p.val.2⟩ s.2]

end Hilbert16.CleanRoom
