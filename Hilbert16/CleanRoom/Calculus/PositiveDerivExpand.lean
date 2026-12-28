import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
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

set_option autoImplicit false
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

#print axioms firstNegative_of_split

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

#print axioms germJet_slot_eq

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

#print axioms germJet_mixedProduct

open Classical in
/-- Along a sequence of lifted points at which the derivative raw at a zero or negative label of a band has
representatives, when the jets of the raws at reachable negative labels of that band along words not longer than `w`
decay fast and the symbol jets at reachable labels grow at most exponentially, with symbol children at their own band
under the zero prefix nonnegative, the
mixed jets along `w` decay fast. Source: `04-calculus.tex:504–534`. -/
theorem fastDecay_mixedJet (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (e : Fin (m + 1)) (α : Space e.val)
    (t : ℕ → Tag) (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) (w : List (ComplexDerivativeSlot (n + k)))
    (reps : ∀ᶠ q in atTop, Nonempty (RepresentativeAt (derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) (t q) (x q)))
    (hα : α = 0 ∨ FirstNegative α)
    (nonneg : ∀ (q : Fin m) (c : ℝ), c ∈ (S q).tree.children sign q 0 → 0 ≤ c)
    (decay : ∀ β : Space e.val, reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp e.isLt) β → FirstNegative β →
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ w.length →
        FastDecay (fun q => germJet (V.raw sign ⟨e, β⟩) (t q) (x q) u) Z)
    (growth : ∀ (q : Fin m) (γ : Space e.val), reachableRawPrefix (S q).tree sign (Nat.lt_succ_iff.mp e.isLt) γ →
      ∀ u : List (ComplexDerivativeSlot (n + k)),
        ExpGrowth (fun i => germJet ((S q).raw sign ⟨e, γ⟩) (t i) (x i) u) Z) :
    FastDecay (fun q => mixedJet V S hm sign e α (t q) (x q) w) Z := by
  by_cases he : e.val ≤ 0
  · exact (FastDecay.zero).congr (Eventually.of_forall fun q => by unfold mixedJet; rw [if_pos he])
  -- the decay of each term, for every time
  have term : ∀ (q : Fin m) (p : RawProductIndex (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α)
      (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))), s ∈ wordSplits w →
      FastDecay (fun i =>
        (if h : q.val < e.val ∧ UnderPrefix (⟨0, hm⟩ : Fin m) 0 ⟨e, p.val.1⟩ then
            ((p.val.1 ⟨q.val, h.1⟩ : ℝ) : ℂ) * germJet (V.raw sign ⟨e, p.val.1⟩) (t i) (x i) s.1 else 0) *
          (if UnderPrefix q 0 ⟨e, p.val.2⟩ then germJet ((S q).raw sign ⟨e, p.val.2⟩) (t i) (x i) s.2 else 0)) Z := by
    intro q p s hs
    have hfiber := (Set.Finite.mem_toFinset _).mp p.property
    obtain ⟨reach₁, reach₂, hsum⟩ := hfiber
    by_cases hw : q.val < e.val ∧ UnderPrefix (⟨0, hm⟩ : Fin m) 0 ⟨e, p.val.1⟩
    · by_cases hu : UnderPrefix q 0 ⟨e, p.val.2⟩
      · by_cases hz : p.val.1 ⟨q.val, hw.1⟩ = 0
        · exact (FastDecay.zero).congr (Eventually.of_forall fun i => by
            simp only [dif_pos hw, if_pos hu, hz, Complex.ofReal_zero, zero_mul])
        · have hneg : FirstNegative p.val.1 := by
            obtain ⟨hle, hpre⟩ := hu
            have hq₂ : 0 ≤ p.val.2 ⟨q.val, hw.1⟩ := by
              have hr : p.val.2 ⟨q.val, hw.1⟩ ∈ (S q).tree.children sign q
                  (fun l : Fin q.val => p.val.2 ⟨l.val, lt_trans l.isLt hw.1⟩) := reach₂ ⟨q.val, hw.1⟩
              have hz0 : (fun l : Fin q.val => p.val.2 ⟨l.val, lt_trans l.isLt hw.1⟩) = 0 := by
                funext l
                exact hpre l
              rw [hz0] at hr
              exact nonneg q _ hr
            refine firstNegative_of_split hα hsum hw.1 hq₂ (fun i hi => ?_) hz
            have := hpre ⟨i.val, hi⟩
            simpa using this
          have hlen : s.1.length ≤ w.length := by
            have := wordSplits_length w s hs
            omega
          have hd := ((decay p.val.1 reach₁ hneg s.1 hlen).const_mul ((p.val.1 ⟨q.val, hw.1⟩ : ℝ) : ℂ)).mul_growth
            (growth q p.val.2 reach₂ s.2)
          exact hd.congr (Eventually.of_forall fun i => by simp only [dif_pos hw, if_pos hu])
      · exact (FastDecay.zero).congr (Eventually.of_forall fun i => by simp only [if_neg hu, mul_zero])
    · exact (FastDecay.zero).congr (Eventually.of_forall fun i => by simp only [dif_neg hw, zero_mul])
  have total := FastDecay.list_sum (mixedBands hm e) (fun q _ => FastDecay.finset_sum Finset.univ
    (fun p _ => FastDecay.list_sum (wordSplits w) (fun s hs => term q p s hs)))
  refine total.congr ?_
  filter_upwards [reps] with i ⟨r⟩
  unfold mixedJet
  rw [if_neg he]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨rq⟩ := rep_product_of_derivRaw V S hm slot sign e α r he hq
  exact germJet_mixedProduct V S hm q sign e α rq w

#print axioms fastDecay_mixedJet

end Hilbert16.CleanRoom
