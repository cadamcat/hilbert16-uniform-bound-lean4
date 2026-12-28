import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.PositiveZeroPrefixDerivatives
import Hilbert16.Blueprint.FlagCalculus.Cleanup.ZeroPrefixDerivativeIdentity
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SymbolChildren
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ZeroPrefixFibers
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The exact retained chain from a packet whose raws vanish at the first-negative labels

At a zero label of band `j` the mixed part of the derivative raw sums, over the bands `q < j` and the reachable pairs
`λ + μ = 0` with the symbol label `μ` under the zero prefix of band `q`, the weighted raws `λ_q f_λ` times the symbol raws
`s_{q,μ}`. The symbol children at their own band under the zero prefix are nonnegative, so `μ_q ≥ 0`, and a weight
`λ_q ≠ 0` makes the first nonzero coordinate of `λ` negative. So when the raws of the packet vanish at the first-negative
labels (as values, on every representative), the mixed part vanishes at the zero labels and the zero-prefix function of the
derivative is the slot derivative of that of the packet, whatever the children of the packet at its zero prefixes are. The
same count at a first-negative label shows that the raws of the derivative vanish at the first-negative labels again. Along
the retained chain the zero-prefix functions of the packet of every word are therefore the word jets of those of the packet,
from the one condition on the packet itself.
Source: `04-calculus.tex:245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label coordinate vector whose first nonzero coordinate is negative. -/
def FirstNegative {d : ℕ} (α : Space d) : Prop :=
  ∃ r : Fin d, (∀ i < r, α i = 0) ∧ α r < 0

/-- In a decomposition `p₁ + p₂ = α` of a zero or first-negative vector with `p₂` zero before `q` and nonnegative at `q`,
a nonzero coordinate `q` of `p₁` makes `p₁` first-negative. -/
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
    · push_neg at hrq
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

/-- The raws of an atlas vanish at the first-negative labels: every value of every representative is zero. -/
def RawsVanishFirstNegative (A : PacketAtlas Tag F n b) : Prop :=
  ∀ sign (α : PacketLabel m), FirstNegative α.2 →
    ∀ (r : (A.raw sign α).Representative) (x : ComplexSpace (n + k)), (A.raw sign α).value r x = 0

/-- Every independent jet of the zero function vanishes. -/
theorem complexIndependentJet_zero_function {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons _ rest ih =>
    funext x
    simp only [complexIndependentJet, ih, fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- The weighted product at band `q` vanishes at a zero or first-negative label when the raws of the tail vanish at the
first-negative labels and the symbol at `q` has nonnegative children at its zero parent: a pair with a nonzero weight has a
first-negative tail label. -/
theorem weightedProduct_value_zero_of_rawsVanish (A B : PacketAtlas Tag F n b) (hA : RawsVanishFirstNegative A)
    (p q : Fin m) (π : Space p.val) (sign : Bool) (hB : ∀ c ∈ B.tree.children sign q 0, 0 ≤ c)
    {d : Fin (m + 1)} {μ : Space d.val} (hμ : μ = 0 ∨ FirstNegative μ)
    (r : (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0) sign d μ).Representative)
    (x : ComplexSpace (n + k)) :
    (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0) sign d μ).value r x = 0 := by
  classical
  change (∑ i : RawProductIndex (weightFamily A p π q) (prefixFamily B q 0) sign d μ,
    ((weightFamily A p π q).raw sign ⟨d, i.val.1⟩).value (r.left i) x *
      ((prefixFamily B q 0).raw sign ⟨d, i.val.2⟩).value (r.right i) x) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hs : UnderPrefix q 0 ⟨d, i.val.2⟩
  · have hleft : ∀ s : ((weightFamily A p π q).raw sign ⟨d, i.val.1⟩).Representative,
        ((weightFamily A p π q).raw sign ⟨d, i.val.1⟩).value s x = 0 := by
      unfold weightFamily
      dsimp only [RawCoefficientFamily.raw]
      by_cases h : q.val < d.val ∧ UnderPrefix p π ⟨d, i.val.1⟩
      · rw [dif_pos h]
        intro s
        change ((i.val.1 ⟨q.val, h.1⟩ : ℝ) : ℂ) * (A.raw sign ⟨d, i.val.1⟩).value s.repG x = 0
        by_cases hw : i.val.1 ⟨q.val, h.1⟩ = 0
        · exact mul_eq_zero_of_left (by rw [hw, Complex.ofReal_zero]) _
        · have hpair : i.val ∈ rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ :=
            (finite_rawPrefixProductFiber A.tree B.tree sign _ μ).mem_toFinset.mp i.property
          obtain ⟨_, hcReach, hsum⟩ := hpair
          obtain ⟨_, hcZero⟩ := hs
          have hcParent : (fun l : Fin q.val => i.val.2 ⟨l.val, lt_trans l.isLt h.1⟩) = 0 :=
            funext hcZero
          have hcChild := hcReach ⟨q.val, h.1⟩
          change i.val.2 ⟨q.val, h.1⟩ ∈ B.tree.children sign q _ at hcChild
          rw [hcParent] at hcChild
          have hneg : FirstNegative i.val.1 :=
            firstNegative_of_split hμ hsum h.1 (hB _ hcChild) (fun l hl => hcZero ⟨l.val, hl⟩) hw
          exact mul_eq_zero_of_right _ (hA sign ⟨d, i.val.1⟩ hneg s.repG x)
      · rw [dif_neg h]
        intro s
        rfl
    rw [hleft, zero_mul]
  · have hright : ∀ s : ((prefixFamily B q 0).raw sign ⟨d, i.val.2⟩).Representative,
        ((prefixFamily B q 0).raw sign ⟨d, i.val.2⟩).value s x = 0 := by
      unfold prefixFamily
      dsimp only [RawCoefficientFamily.raw]
      rw [if_neg hs]
      intro s
      rfl
    rw [hright, mul_zero]

/-- The mixed part of a derivative raw vanishes at a zero or first-negative label when the raws of the tail vanish at the
first-negative labels and the symbols of the bands from `p` on have nonnegative children at their zero parents. -/
theorem mixedRaw_value_zero_of_rawsVanish (A : PacketAtlas Tag F n b) (B : Fin m → PacketAtlas Tag F n b)
    (hA : RawsVanishFirstNegative A) (p : Fin m) (π : Space p.val) (sign : Bool)
    (hB : ∀ q, p ≤ q → ∀ c ∈ (B q).tree.children sign q 0, 0 ≤ c)
    {α : PacketLabel m} (hα : α.2 = 0 ∨ FirstNegative α.2)
    (r : (mixedRaw A B p π sign α).Representative) (x : ComplexSpace (n + k)) :
    (mixedRaw A B p π sign α).value r x = 0 := by
  let mixed (L : List (Fin m)) : LiftedFunction Tag (n + k) :=
    L.foldr (fun q acc => liftedAdd
      (liftedRawProduct (weightFamily A p π q) (prefixFamily (B q) q 0) sign α.1 α.2) acc)
      (liftedConstant Tag (n + k) 0)
  have hzero : ∀ (L : List (Fin m)), (∀ q ∈ L, p ≤ q) →
      ∀ r : (mixed L).Representative, (mixed L).value r x = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ r
      rfl
    | cons q L ih =>
      intro hL r
      change (liftedRawProduct (weightFamily A p π q) (prefixFamily (B q) q 0) sign α.1 α.2).value r.repF x +
        (mixed L).value r.repG x = 0
      rw [weightedProduct_value_zero_of_rawsVanish A (B q) hA p q π sign (hB q (hL q (List.mem_cons_self ..))) hα,
        ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)), add_zero]
  exact hzero ((bandsFrom p).toList.filter fun q => q.val < α.1.val)
    (fun q hq => by
      have hmem := (List.mem_filter.mp hq).1
      rw [Finset.mem_toList] at hmem
      exact (Finset.mem_filter.mp hmem).2) r

/-- The derivative raw vanishes at a first-negative label: the slot term is a jet of the zero function or zero, and the
mixed part vanishes by the same count. -/
theorem derivRaw_value_zero_of_rawsVanish (A : PacketAtlas Tag F n b) (B : Fin m → PacketAtlas Tag F n b)
    (hA : RawsVanishFirstNegative A) (p : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k))
    (sign : Bool) (hB : ∀ q, p ≤ q → ∀ c ∈ (B q).tree.children sign q 0, 0 ≤ c)
    {α : PacketLabel m} (hα : FirstNegative α.2)
    (r : (derivRaw A B p π slot sign α).Representative) (x : ComplexSpace (n + k)) :
    (derivRaw A B p π slot sign α).value r x = 0 := by
  classical
  have hslot : ∀ s : (derivSlotTerm A slot sign α).Representative, (derivSlotTerm A slot sign α).value s x = 0 := by
    unfold derivSlotTerm
    by_cases h : reachableRawPrefix A.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2
    · rw [if_pos h]
      intro s
      change complexIndependentJet [slot] ((A.raw sign α).value s) x = 0
      have hfun : (A.raw sign α).value s = fun _ => 0 := funext fun y => hA sign α hα s y
      rw [hfun, complexIndependentJet_zero_function]
    · rw [if_neg h]
      intro s
      rfl
  revert r
  unfold derivRaw
  by_cases hband : α.1.val ≤ p.val
  · rw [if_pos hband]
    exact hslot
  · rw [if_neg hband]
    intro r
    change (derivSlotTerm A slot sign α).value r.repF x + (mixedRaw A B p π sign α).value r.repG x = 0
    rw [hslot, mixedRaw_value_zero_of_rawsVanish A B hA p π sign hB (Or.inr hα), add_zero]

variable (hm : 0 < m)

/-- One retained step keeps the raws vanishing at the first-negative labels. -/
theorem retainedKept_rawsVanish {C : PacketCore Tag F n b} (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    (hC : RawsVanishFirstNegative C.toPacketAtlas) :
    RawsVanishFirstNegative (retainedKept hm C D slot).core.toPacketAtlas := by
  intro sign α hα r x
  revert r
  rw [show (retainedKept hm C D slot).core.toPacketAtlas.raw sign α = _ from retainedKept_raw hm C D slot sign α]
  intro r
  exact derivRaw_value_zero_of_rawsVanish C.toPacketAtlas (fun q => (retainedSymbols C D q slot).atlas) hC ⟨0, hm⟩ 0
    slot sign (fun q _ c hc => retainedSymbols_children_nonneg C D q slot sign hc) hα r x

/-- One retained step keeps the zero-prefix functions up to the slot derivative when the zero prefixes are branches and the
raws vanish at the first-negative labels. Source: `04-calculus.tex:356–402,494–537`. -/
theorem retainedKept_zeroPrefix_of_rawsVanish {C : PacketCore Tag F n b} (D : PacketData C)
    (slot : ComplexDerivativeSlot (n + k)) (hb : JointGrowth.ZeroPrefixBranches C) (hC : RawsVanishFirstNegative C.toPacketAtlas) :
    ZeroPrefixDerivativeIdentity C (retainedKept hm C D slot).core [slot] where
  local_identity := by
    intro sign j
    rw [retainedKept_raw hm C D slot sign _]
    exact derivative_zero_prefix_local_of_mixed_zero C.toPacketAtlas (fun q => (retainedSymbols C D q slot).atlas)
      ⟨0, hm⟩ j 0 slot sign (fun i => hb sign ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt j.isLt)⟩)
      (fun r x _ => mixedRaw_value_zero_of_rawsVanish C.toPacketAtlas (fun q => (retainedSymbols C D q slot).atlas) hC
        ⟨0, hm⟩ 0 sign (fun q _ c hc => retainedSymbols_children_nonneg C D q slot sign hc) (Or.inl rfl) r x)

variable (C : PacketCore Tag F n b) (D : PacketData C)

/-- The packets of all words keep the raws vanishing at the first-negative labels. -/
theorem retainedWordPacket_rawsVanish (hC : RawsVanishFirstNegative C.toPacketAtlas)
    (word : List (ComplexDerivativeSlot (n + k))) :
    RawsVanishFirstNegative (retainedWordPacket hm C D word).1.toPacketAtlas := by
  induction word with
  | nil => exact hC
  | cons slot word ih => exact retainedKept_rawsVanish hm _ slot ih

/-- **The exact retained chain.** When the zero prefixes of a packet are branches and its raws vanish at the first-negative
labels, the zero-prefix functions of the packet of every word are the word jets of those of the packet.
Source: `04-calculus.tex:356–402,494–537`. -/
theorem retainedWordPacket_zeroPrefix_of_rawsVanish (hb : JointGrowth.ZeroPrefixBranches C)
    (hC : RawsVanishFirstNegative C.toPacketAtlas) (word : List (ComplexDerivativeSlot (n + k))) :
    ZeroPrefixDerivativeIdentity C (retainedWordPacket hm C D word).1 word := by
  induction word with
  | nil => exact ZeroPrefixDerivativeIdentity.refl C
  | cons slot word ih =>
    exact ZeroPrefixDerivativeIdentity.comp ih (retainedKept_zeroPrefix_of_rawsVanish hm _ slot
      (retainedWordPacket_branches hm C D hb word) (retainedWordPacket_rawsVanish hm C D hC word))

/-- The derivative packets of every word, with full data, positive, with the primitive lifts of the packet, and with the
zero-prefix functions differentiated along the word, for a positive packet whose zero prefixes are branches and whose raws
vanish at the first-negative labels. Source: `04-calculus.tex:356–402,494–537`. -/
def retainedZeroPrefixDerivatives_of_rawsVanish (positive : C.tree.array.IsPositive)
    (primitiveType : C.PrimitiveLift = Tag) (primitiveMark : ∀ t, HEq (C.primitiveLift t) t)
    (hb : JointGrowth.ZeroPrefixBranches C) (hC : RawsVanishFirstNegative C.toPacketAtlas) :
    PositiveZeroPrefixDerivatives C where
  packet word := (retainedWordPacket hm C D word).1
  data word := (retainedWordPacket hm C D word).2
  primitive_type := fun word => by
    cases word with
    | nil => rfl
    | cons slot word => exact primitiveType.symm
  primitive_lift := fun word t => by
    cases word with
    | nil => rfl
    | cons slot word => exact (primitiveMark t).symm
  empty := rfl
  step := fun word slot =>
    ⟨retainedSymbols (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2,
      retainedKeptPacket hm (retainedWordPacket hm C D word).1 (retainedWordPacket hm C D word).2 slot, rfl⟩
  positive := retainedWordPacket_positive hm C D positive
  zero_prefix := retainedWordPacket_zeroPrefix_of_rawsVanish hm C D hb hC

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.firstNegative_of_split
#print axioms Hilbert16.CleanRoom.Cleanup.complexIndependentJet_zero_function
#print axioms Hilbert16.CleanRoom.Cleanup.weightedProduct_value_zero_of_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.mixedRaw_value_zero_of_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.derivRaw_value_zero_of_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.retainedKept_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.retainedKept_zeroPrefix_of_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.retainedWordPacket_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.retainedWordPacket_zeroPrefix_of_rawsVanish
#print axioms Hilbert16.CleanRoom.Cleanup.retainedZeroPrefixDerivatives_of_rawsVanish
