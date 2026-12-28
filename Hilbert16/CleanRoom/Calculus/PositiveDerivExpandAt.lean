import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The mixed jets at one exponent, read on the finite product fibers

The mixed part of a derivative owned at the first band, at a zero or negative label of a band, is a finite sum over
the bands below it, over the finite product fiber of the label and over the splits of the word, of products of a jet of
the raw at the first label of the pair and a jet of the symbol raw at the second label. When the raw jets at the first
labels of the fiber which are negative decay at the exponent `a + G` along words not longer than the word, and the
symbol jets at the second labels grow at the exponent `G`, the mixed jets decay at the exponent `a`. Only the finitely
many labels of the fibers are read. Source: `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- Along a sequence of lifted points at which the derivative raw at a zero or negative label of a band has
representatives, when the jets of the raws at the negative first labels of its product fibers along words not longer
than `w` decay at `a + G` and the symbol jets at the second labels along words not longer than `w` grow at `G`, with
the symbol children at their own band under the zero prefix nonnegative, the mixed jets along `w` decay at `a`. Source: `04-calculus.tex:504–534`. -/
theorem decayAt_mixedJet (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (e : Fin (m + 1)) (α : Space e.val)
    (t : ℕ → Tag) (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) (w : List (ComplexDerivativeSlot (n + k))) {a G : ℝ}
    (reps : ∀ᶠ q in atTop, Nonempty (RepresentativeAt (derivRaw V S ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) (t q) (x q)))
    (hα : α = 0 ∨ FirstNegative α)
    (nonneg : ∀ (q : Fin m) (c : ℝ), c ∈ (S q).tree.children sign q 0 → 0 ≤ c)
    (decay : ∀ q ∈ mixedBands hm e,
      ∀ p : RawProductIndex (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α, FirstNegative p.val.1 →
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ w.length →
        DecayAt (a + G) (fun i => germJet (V.raw sign ⟨e, p.val.1⟩) (t i) (x i) u) Z)
    (growth : ∀ q ∈ mixedBands hm e,
      ∀ p : RawProductIndex (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ w.length →
        ExpGrowthAt G (fun i => germJet ((S q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z) :
    DecayAt a (fun q => mixedJet V S hm sign e α (t q) (x q) w) Z := by
  by_cases he : e.val ≤ 0
  · exact (DecayAt.zero).congr (Eventually.of_forall fun q => by unfold mixedJet; rw [if_pos he])
  have term : ∀ q ∈ mixedBands hm e,
      ∀ (p : RawProductIndex (weightFamily V ⟨0, hm⟩ 0 q) (prefixFamily (S q) q 0) sign e α)
      (s : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))), s ∈ wordSplits w →
      DecayAt a (fun i =>
        (if h : q.val < e.val ∧ UnderPrefix (⟨0, hm⟩ : Fin m) 0 ⟨e, p.val.1⟩ then
            ((p.val.1 ⟨q.val, h.1⟩ : ℝ) : ℂ) * germJet (V.raw sign ⟨e, p.val.1⟩) (t i) (x i) s.1 else 0) *
          (if UnderPrefix q 0 ⟨e, p.val.2⟩ then germJet ((S q).raw sign ⟨e, p.val.2⟩) (t i) (x i) s.2 else 0)) Z := by
    intro q hq p s hs
    have hfiber := (Set.Finite.mem_toFinset _).mp p.property
    obtain ⟨_, reach₂, hsum⟩ := hfiber
    by_cases hw : q.val < e.val ∧ UnderPrefix (⟨0, hm⟩ : Fin m) 0 ⟨e, p.val.1⟩
    · by_cases hu : UnderPrefix q 0 ⟨e, p.val.2⟩
      · by_cases hz : p.val.1 ⟨q.val, hw.1⟩ = 0
        · exact (DecayAt.zero).congr (Eventually.of_forall fun i => by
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
          have hlen₂ : s.2.length ≤ w.length := by
            have := wordSplits_length w s hs
            omega
          have hd := ((decay q hq p hneg s.1 hlen).const_mul ((p.val.1 ⟨q.val, hw.1⟩ : ℝ) : ℂ)).mul_growth
            (growth q hq p s.2 hlen₂)
          exact hd.congr (Eventually.of_forall fun i => by simp only [dif_pos hw, if_pos hu])
      · exact (DecayAt.zero).congr (Eventually.of_forall fun i => by simp only [if_neg hu, mul_zero])
    · exact (DecayAt.zero).congr (Eventually.of_forall fun i => by simp only [dif_neg hw, zero_mul])
  have total := DecayAt.list_sum (mixedBands hm e) (fun q hq => DecayAt.finset_sum Finset.univ
    (fun p _ => DecayAt.list_sum (wordSplits w) (fun s hs => term q hq p s hs)))
  refine total.congr ?_
  filter_upwards [reps] with i ⟨r⟩
  unfold mixedJet
  rw [if_neg he]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨rq⟩ := rep_product_of_derivRaw V S hm slot sign e α r he hq
  exact germJet_mixedProduct V S hm q sign e α rq w

#print axioms decayAt_mixedJet

end Hilbert16.CleanRoom
