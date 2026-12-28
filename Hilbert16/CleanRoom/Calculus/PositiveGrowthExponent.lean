import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDecay
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # One growth exponent for the finitely many symbol jets of the decay chain

The decay at one exponent reads the symbol jets at the second labels of the product fibers of the reachable zero and
negative labels read (within the cap of the chain and the bound), for the words shorter than the bound, along words not
longer than the bound. These are finitely many: finitely many words of bounded length, finitely many slots and bands,
finitely many such labels (`finite_readLabel_reachable`) and a finite fiber for each. Each growing exponentially, they grow at one common
exponent `G ≥ 0`. Source: `04-calculus.tex:504–534`, the finitely many relevant terms at a fixed budget
(`04-calculus.tex:515–519`). -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Finitely many properties monotone in a real bound, each holding at some bound, hold at one common nonnegative
bound. -/
theorem exists_common_of_finite {X : Type} {S : Set X} (hS : S.Finite) {P : X → ℝ → Prop}
    (mono : ∀ x b b', b ≤ b' → P x b → P x b') (h : ∀ x ∈ S, ∃ b, P x b) : ∃ b, 0 ≤ b ∧ ∀ x ∈ S, P x b := by
  classical
  obtain ⟨s, rfl⟩ := hS.exists_finset_coe
  clear hS
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun x hx => by simp at hx⟩
  | insert a s _ ih =>
    obtain ⟨b₁, h₁⟩ := h a (by simp)
    obtain ⟨b₂, hb₂, h₂⟩ := ih fun x hx => h x (by
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      exact Or.inr hx)
    refine ⟨max b₁ b₂, le_max_of_le_right hb₂, fun x hx => ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact mono _ _ _ (le_max_left _ _) h₁
    · exact mono _ _ _ (le_max_right _ _) (h₂ x hx)

namespace DerivativeChain

variable {C : PacketCore Tag F n b} {hm : 0 < m}

/-- The symbol jets read by the decay at one exponent grow at one common exponent `G ≥ 0`, when each grows
exponentially and the scale is eventually nonnegative. -/
theorem exists_growth_exponent (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q)
    (growth : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowthAt G (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z := by
  classical
  -- the property at one bound for one word, slot, band, label and pair
  let Pp : ∀ (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (q : Fin m)
      (α : Space e.val), RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α → ℝ → Prop := fun w slot q α p b =>
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
      ExpGrowthAt b (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z
  have monoP : ∀ w slot q α p b b', b ≤ b' → Pp w slot q α p b → Pp w slot q α p b' :=
    fun w slot q α p b b' hbb' h u hu => (h u hu).mono hbb' hZ
  -- the words of bounded length
  have finU := List.finite_length_le (ComplexDerivativeSlot (n + k)) L
  have levelU : ∀ w slot q α p,
      (∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowth (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z) →
      ∃ b, Pp w slot q α p b := by
    intro w slot q α p hp
    obtain ⟨b, -, hb⟩ := exists_common_of_finite finU
      (P := fun u b => ExpGrowthAt b (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z)
      (fun u b b' hbb' h => h.mono hbb' hZ) (fun u hu => (hp u hu).exists_growthAt)
    exact ⟨b, fun u hu => hb u hu⟩
  -- the property at one bound for one word, slot, band and label
  let Pα : ∀ (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (q : Fin m),
      Space e.val → ℝ → Prop := fun w slot q α b =>
    (α = 0 ∨ FirstNegative α) →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α, Pp w slot q α p b
  have levelA : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e →
      ∃ b, ∀ α ∈ {β : Space e.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) β ∧
        Dc.ReadLabel L β}, Pα w slot q α b := by
    intro w slot q hw hq
    obtain ⟨b, -, hb⟩ := exists_common_of_finite
      (Dc.finite_readLabel_reachable L (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt)) (P := Pα w slot q)
      (fun α b b' hbb' h hα p => monoP w slot q α p b b' hbb' (h hα p))
      (fun α hαS => by
        by_cases hα : α = 0 ∨ FirstNegative α
        · obtain ⟨b, -, hb⟩ := exists_common_of_finite (Set.finite_univ) (P := Pp w slot q α)
            (monoP w slot q α) (fun p _ => levelU w slot q α p (growth w slot q hw hq α hα hαS.2 hαS.1 p))
          exact ⟨b, fun _ p => hb p (Set.mem_univ _)⟩
        · exact ⟨0, fun h => absurd h hα⟩)
    exact ⟨b, hb⟩
  -- the property at one bound for one word: the slots and bands are finitely many
  let Pw : List (ComplexDerivativeSlot (n + k)) → ℝ → Prop := fun w b =>
    w.length < L → ∀ slot (q : Fin m), q ∈ mixedBands hm e →
      ∀ α ∈ {β : Space e.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) β ∧
        Dc.ReadLabel L β}, Pα w slot q α b
  have monoA : ∀ w slot q α b b', b ≤ b' → Pα w slot q α b → Pα w slot q α b' :=
    fun w slot q α b b' hbb' h hα p => monoP w slot q α p b b' hbb' (h hα p)
  obtain ⟨G, hG, hGall⟩ := exists_common_of_finite (List.finite_length_le (ComplexDerivativeSlot (n + k)) L)
    (P := Pw)
    (fun w b b' hbb' h hw slot q hq α hα => monoA w slot q α b b' hbb' (h hw slot q hq α hα))
    (fun w _ => by
      by_cases hw : w.length < L
      · obtain ⟨b, -, hb⟩ := exists_common_of_finite (Set.finite_univ (α := ComplexDerivativeSlot (n + k)))
          (P := fun slot b => ∀ q : Fin m, q ∈ mixedBands hm e →
            ∀ α ∈ {β : Space e.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) β ∧
              Dc.ReadLabel L β}, Pα w slot q α b)
          (fun slot b b' hbb' h q hq α hα => monoA w slot q α b b' hbb' (h q hq α hα))
          (fun slot _ => by
            obtain ⟨b, -, hb⟩ := exists_common_of_finite (Set.finite_univ (α := Fin m))
              (P := fun q b => q ∈ mixedBands hm e →
                ∀ α ∈ {β : Space e.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) β ∧
                  Dc.ReadLabel L β}, Pα w slot q α b)
              (fun q b b' hbb' h hq α hα => monoA w slot q α b b' hbb' (h hq α hα))
              (fun q _ => by
                by_cases hq : q ∈ mixedBands hm e
                · obtain ⟨b, hb⟩ := levelA w slot q hw hq
                  exact ⟨b, fun _ => hb⟩
                · exact ⟨0, fun h => absurd h hq⟩)
            exact ⟨b, fun q => hb q (Set.mem_univ _)⟩)
        exact ⟨b, fun _ slot => hb slot (Set.mem_univ _)⟩
      · exact ⟨0, fun h => absurd h hw⟩)
  exact ⟨G, hG, fun w slot q hw hq α hα hnp hreach p u hu =>
    hGall w (show w.length ≤ L by omega) hw slot q hq α ⟨hreach, hnp⟩ hα p u hu⟩

end DerivativeChain

#print axioms exists_common_of_finite
#print axioms DerivativeChain.exists_growth_exponent

end Hilbert16.CleanRoom
