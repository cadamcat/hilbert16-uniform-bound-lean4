import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CompletePacketLabel
import Hilbert16.Blueprint.FlagCalculus.Cleanup.ZeroPrefixDerivativeIdentity
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Local differentiation at reachable zero prefixes and their children

The raw derivative uses collisions of reachable branches, including branches with
zero terminal germs. Its mixed part vanishes if the tail and the owning symbol
have nonnegative actual children at the colliding zero parents.
Source: 04-calculus.tex:356–402,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A collision of a symbol with a target that agrees with the zero prefix
below the symbol's owner reads both actual children at zero parents. -/
private theorem collision_at_zero_parents
    {A B : PacketTree m n b} {sign : Bool} {q : Fin m} {d : Fin (m + 1)}
    (hq : q.val < d.val) {a c μ : Space d.val}
    (hpair : (a, c) ∈ rawPrefixProductFiber A B sign (Nat.le_of_lt_succ d.isLt) μ)
    (hμ : UnderPrefix q 0 ⟨d, μ⟩) (hc : UnderPrefix q 0 ⟨d, c⟩) :
    UnderPrefix q 0 ⟨d, a⟩ ∧ a ⟨q.val, hq⟩ ∈ A.children sign q 0 ∧
      c ⟨q.val, hq⟩ ∈ B.children sign q 0 ∧
      a ⟨q.val, hq⟩ + c ⟨q.val, hq⟩ = μ ⟨q.val, hq⟩ := by
  obtain ⟨haReach, hcReach, hsum⟩ := hpair
  obtain ⟨_, hμZero⟩ := hμ
  obtain ⟨_, hcZero⟩ := hc
  have hsumAt (l : Fin d.val) : a l + c l = μ l := congrFun hsum l
  have haParent : (fun l : Fin q.val => a ⟨l.val, lt_trans l.isLt hq⟩) = 0 := by
    funext l
    have hs := hsumAt ⟨l.val, lt_trans l.isLt hq⟩
    have hz : c ⟨l.val, lt_trans l.isLt hq⟩ = 0 := hcZero l
    have htarget : μ ⟨l.val, lt_trans l.isLt hq⟩ = 0 := hμZero l
    change a ⟨l.val, lt_trans l.isLt hq⟩ = 0
    simpa only [hz, htarget, add_zero] using hs
  have hcParent : (fun l : Fin q.val => c ⟨l.val, lt_trans l.isLt hq⟩) = 0 :=
    funext hcZero
  have haChild := haReach ⟨q.val, hq⟩
  have hcChild := hcReach ⟨q.val, hq⟩
  change a ⟨q.val, hq⟩ ∈ A.children sign q _ at haChild
  change c ⟨q.val, hq⟩ ∈ B.children sign q _ at hcChild
  rw [haParent] at haChild
  rw [hcParent] at hcChild
  exact ⟨⟨hq.le, congrFun haParent⟩, haChild, hcChild, hsumAt _⟩

private theorem weightedProduct_value_zero_of_collisions
    (A B : PacketAtlas Tag F n b) (p q : Fin m) (π : Space p.val)
    (sign : Bool) {d : Fin (m + 1)} {μ : Space d.val} (hq : q.val < d.val)
    (hμ : UnderPrefix q 0 ⟨d, μ⟩)
    (hcollision : ∀ a ∈ A.tree.children sign q 0,
      ∀ c ∈ B.tree.children sign q 0, a + c = μ ⟨q.val, hq⟩ → a = 0)
    (r : (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0)
      sign d μ).Representative) (x : ComplexSpace (n + k)) :
    (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0)
      sign d μ).value r x = 0 := by
  classical
  change (∑ i : RawProductIndex (weightFamily A p π q) (prefixFamily B q 0) sign d μ,
    ((weightFamily A p π q).raw sign ⟨d, i.val.1⟩).value (r.left i) x *
      ((prefixFamily B q 0).raw sign ⟨d, i.val.2⟩).value (r.right i) x) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hs : UnderPrefix q 0 ⟨d, i.val.2⟩
  · have hpair : i.val ∈ rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ :=
      (finite_rawPrefixProductFiber A.tree B.tree sign _ μ).mem_toFinset.mp i.property
    obtain ⟨_, hL, hR, hsum⟩ := collision_at_zero_parents hq hpair hμ hs
    have hw := hcollision _ hL _ hR hsum
    have hleft : ∀ s : ((weightFamily A p π q).raw sign
        ⟨d, i.val.1⟩).Representative,
        ((weightFamily A p π q).raw sign ⟨d, i.val.1⟩).value s x = 0 := by
      unfold weightFamily
      dsimp only [RawCoefficientFamily.raw]
      by_cases h : q.val < d.val ∧ UnderPrefix p π ⟨d, i.val.1⟩
      · rw [dite_eq_left h]
        intro s
        change (i.val.1 ⟨q.val, hq⟩ : ℂ) * _ = 0
        simp [hw]
      · rw [dite_eq_right h]
        intro s
        rfl
    rw [hleft, zero_mul]
  · have hright : ∀ s : ((prefixFamily B q 0).raw sign
        ⟨d, i.val.2⟩).Representative,
        ((prefixFamily B q 0).raw sign ⟨d, i.val.2⟩).value s x = 0 := by
      unfold prefixFamily
      dsimp only [RawCoefficientFamily.raw]
      rw [ite_eq_right hs]
      intro s
      rfl
    rw [hright, mul_zero]

private theorem zeroPrefixChild_coord (j : Fin m) (a : ℝ) (l : Fin j.val) :
    (PacketLabel.child j 0 a).2 l.castSucc = 0 := by
  simp only [PacketLabel.child, Fin.snoc_castSucc, Pi.zero_apply]

/-- An earlier symbol with only zero actual children contributes nothing to
the derivative raw of a child of the zero prefix, at any exponent. -/
theorem zeroPrefixChild_earlierWeightedProduct_value
    (A B : PacketAtlas Tag F n b) (p q j : Fin m) (π : Space p.val)
    (sign : Bool) (a : ℝ) (hq : q < j)
    (hchildren : B.tree.children sign q 0 ⊆ {0})
    (r : (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0)
      sign (PacketLabel.child j 0 a).1 (PacketLabel.child j 0 a).2).Representative)
    (x : ComplexSpace (n + k)) :
    (liftedRawProduct (weightFamily A p π q) (prefixFamily B q 0)
      sign (PacketLabel.child j 0 a).1 (PacketLabel.child j 0 a).2).value r x = 0 := by
  have hq' : q.val < j.val := Fin.lt_def.mp hq
  have hbelow : q.val < (PacketLabel.child j 0 a).1.val := hq'.trans (Nat.lt_succ_self _)
  apply weightedProduct_value_zero_of_collisions A B p q π sign hbelow
  · refine ⟨hbelow.le, fun l => ?_⟩
    exact zeroPrefixChild_coord j a ⟨l.val, l.isLt.trans hq'⟩
  · intro u _ v hv hsum
    have hz : v = 0 := Set.mem_singleton_iff.mp (hchildren hv)
    have htarget : (PacketLabel.child j 0 a).2 ⟨q.val, hbelow⟩ = 0 :=
      zeroPrefixChild_coord j a ⟨q.val, hq'⟩
    simpa only [hz, htarget, add_zero] using hsum

/-- At the owning band of a negative child, every active symbol collision
with nonnegative symbol exponent uses a negative source child no greater
than the original exponent. Both parents are the original zero prefix. -/
theorem negativeChild_owningFiber
    (A B : PacketAtlas Tag F n b) (p j : Fin m) (π : Space p.val)
    (sign : Bool) {a : ℝ} (ha : a < 0)
    (hchildren : ∀ v ∈ B.tree.children sign j 0, 0 ≤ v)
    (i : RawProductIndex (weightFamily A p π j) (prefixFamily B j 0) sign
      (PacketLabel.child j 0 a).1 (PacketLabel.child j 0 a).2)
    (hs : UnderPrefix j 0 ⟨(PacketLabel.child j 0 a).1, i.val.2⟩) :
    UnderPrefix j 0 ⟨(PacketLabel.child j 0 a).1, i.val.1⟩ ∧
      i.val.1 (Fin.last j.val) ∈ A.tree.children sign j 0 ∧
      i.val.1 (Fin.last j.val) ≤ a ∧ i.val.1 (Fin.last j.val) < 0 := by
  let label := PacketLabel.child j 0 a
  have hq : j.val < label.1.val := Nat.lt_succ_self _
  have hμ : UnderPrefix j 0 label := ⟨hq.le, zeroPrefixChild_coord j a⟩
  have hpair : i.val ∈ rawPrefixProductFiber A.tree B.tree sign
      (Nat.le_of_lt_succ label.1.isLt) label.2 :=
    (finite_rawPrefixProductFiber A.tree B.tree sign _ label.2).mem_toFinset.mp i.property
  obtain ⟨hparent, hL, hR, hsum⟩ := collision_at_zero_parents hq hpair hμ hs
  change i.val.1 (Fin.last j.val) + i.val.2 (Fin.last j.val) = label.2 (Fin.last j.val) at hsum
  have hlast : label.2 (Fin.last j.val) = a := by
    simp only [label, PacketLabel.child, Fin.snoc_last]
  rw [hlast] at hsum
  have hnonneg : 0 ≤ i.val.2 (Fin.last j.val) := hchildren _ hR
  have hle : i.val.1 (Fin.last j.val) ≤ a := by linarith only [hsum, hnonneg]
  exact ⟨hparent, hL, hle, hle.trans_lt ha⟩

private theorem earlierThanZero_of_first_negative {α : PacketLabel m} {q : Fin m}
    (hq : q.val < α.1.val) (hprefix : UnderPrefix q 0 α) (hneg : α.2 ⟨q.val, hq⟩ < 0) :
    EarlierThanPrefix (completePacketLabel α) 0 α.1.val := by
  obtain ⟨_, hprefix⟩ := hprefix
  refine ⟨q, hq, fun i hi => ?_, ?_⟩
  · have hi' : i.val < q.val := hi
    simpa only [completePacketLabel, dif_pos (hi'.trans hq), Pi.zero_apply] using
      hprefix ⟨i.val, hi'⟩
  · simpa only [completePacketLabel, dif_pos hq, Pi.zero_apply] using hneg

/-- In a positive packet, a strictly negative prefix and every earlier
subtree have zero terminal coefficients. Source: 04-calculus.tex:504–511. -/
theorem zeroSubtrees_of_earlierThanZero
    {T : PacketTree m n b} (positive : T.array.IsPositive) {α : PacketLabel m}
    (hα : EarlierThanPrefix (completePacketLabel α) 0 α.1.val) :
    ZeroSubtree T α ∧ EarlierSubtreesZero T (completePacketLabel α) α.1.val := by
  obtain ⟨q, hq, hprefix, hneg⟩ := hα
  have hnegative (v : Space m)
      (hagree : ∀ i : Fin m, i.val < α.1.val → v i = completePacketLabel α i) :
      exponentOfCoordinates m v < 0 := by
    rw [← exponentOfCoordinates_zero]
    apply exponentOfCoordinates_lt_of_first_difference _ _ q
    · intro i hi
      exact (hagree i ((Fin.lt_def.mp hi).trans hq)).trans (hprefix i hi)
    · rw [hagree q hq]
      exact hneg
  constructor
  · intro sign ν hextends
    have hν := hnegative (exponentCoordinates m ν) (fun i hi => by
      rw [completePacketLabel, dite_eq_left hi]
      exact hextends ⟨i.val, hi⟩)
    rw [exponentOfCoordinates_coordinates] at hν
    exact positive sign ν hν
  · rintro sign ν ⟨i, _, hi, hlt⟩
    have hν := exponentOfCoordinates_lt_of_first_difference (exponentCoordinates m ν)
      (completePacketLabel α) i hi hlt
    rw [exponentOfCoordinates_coordinates] at hν
    exact positive sign ν (hν.trans (hnegative _ (fun _ _ => rfl)))

/-- An active mixed term at a negative prefix uses a negative source prefix.
If the symbol is owned after the first negative coordinate, the source agrees
with the target through that coordinate. The full source label is retained.
Source: 04-calculus.tex:504–526. -/
theorem negativePrefix_mixedFiber_zeroSubtrees
    (A B : PacketAtlas Tag F n b) (positive : A.tree.array.IsPositive)
    (p q : Fin m) (π : Space p.val) (sign : Bool) {d : Fin (m + 1)} {μ : Space d.val}
    (htarget : EarlierThanPrefix (completePacketLabel ⟨d, μ⟩) 0 d.val)
    (hq : q.val < d.val) (hchildren : ∀ v ∈ B.tree.children sign q 0, 0 ≤ v)
    (i : RawProductIndex (weightFamily A p π q) (prefixFamily B q 0) sign d μ)
    (hs : UnderPrefix q 0 ⟨d, i.val.2⟩) (hweight : i.val.1 ⟨q.val, hq⟩ ≠ 0) :
    let source : PacketLabel m := ⟨d, i.val.1⟩
    EarlierThanPrefix (completePacketLabel source) 0 d.val ∧
      ZeroSubtree A.tree source ∧ EarlierSubtreesZero A.tree (completePacketLabel source) d.val := by
  let source : PacketLabel m := ⟨d, i.val.1⟩
  have hpair : i.val ∈ rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ :=
    (finite_rawPrefixProductFiber A.tree B.tree sign _ μ).mem_toFinset.mp i.property
  have hsource : EarlierThanPrefix (completePacketLabel source) 0 d.val := by
    obtain ⟨j, hj, hfirst, hneg⟩ := htarget
    by_cases hle : q ≤ j
    · have hbefore (l : Fin m) (hl : l < j) :
          μ ⟨l.val, (Fin.lt_def.mp hl).trans hj⟩ = 0 := by
        simpa only [completePacketLabel, dif_pos ((Fin.lt_def.mp hl).trans hj), Pi.zero_apply]
          using hfirst l hl
      have hprefix : UnderPrefix q 0 ⟨d, μ⟩ := by
        refine ⟨hq.le, fun l => ?_⟩
        exact hbefore ⟨l.val, l.isLt.trans q.isLt⟩ (Fin.lt_def.mpr (l.isLt.trans_le hle))
      have htargetAt : μ ⟨q.val, hq⟩ ≤ 0 := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (hbefore q hlt).le
        · subst q
          exact (show μ ⟨j.val, hj⟩ < 0 by
            simpa only [completePacketLabel, dif_pos hj, Pi.zero_apply] using hneg).le
      obtain ⟨hparent, _, hschild, hsum⟩ := collision_at_zero_parents hq hpair hprefix hs
      have hnonpos : i.val.1 ⟨q.val, hq⟩ ≤ 0 := by linarith [hchildren _ hschild]
      exact earlierThanZero_of_first_negative hq hparent (lt_of_le_of_ne hnonpos hweight)
    · have hjq : j < q := lt_of_not_ge hle
      obtain ⟨_, hsZero⟩ := hs
      have hagree (l : Fin m) (hl : l < q) :
          completePacketLabel source l = completePacketLabel ⟨d, μ⟩ l := by
        have hl' : l.val < q.val := hl
        have hzero : i.val.2 ⟨l.val, hl'.trans hq⟩ = 0 := hsZero ⟨l.val, hl'⟩
        have hsum : i.val.1 ⟨l.val, hl'.trans hq⟩ + i.val.2 ⟨l.val, hl'.trans hq⟩ =
            μ ⟨l.val, hl'.trans hq⟩ := congrFun hpair.2.2 _
        simpa only [source, completePacketLabel, dif_pos (hl'.trans hq), hzero, add_zero]
          using hsum
      exact ⟨j, hj, fun l hl => (hagree l (hl.trans hjq)).trans (hfirst l hl),
        (hagree j hjq).trans_lt hneg⟩
  exact ⟨hsource, zeroSubtrees_of_earlierThanZero positive hsource⟩

/-- An active mixed term at a negative zero-prefix child uses a negative
source prefix. The first negative coordinate is at the symbol's owner, and
the later source coordinates are retained in both zero-subtree conclusions.
Source: 04-calculus.tex:504–526. -/
theorem negativeChild_mixedFiber_zeroSubtrees
    (A B : PacketAtlas Tag F n b) (positive : A.tree.array.IsPositive)
    (p q j : Fin m) (π : Space p.val) (sign : Bool) {a : ℝ} (ha : a < 0) (hq : q ≤ j)
    (hchildren : ∀ v ∈ B.tree.children sign q 0, 0 ≤ v)
    (i : RawProductIndex (weightFamily A p π q) (prefixFamily B q 0) sign
      (PacketLabel.child j 0 a).1 (PacketLabel.child j 0 a).2)
    (hs : UnderPrefix q 0 ⟨(PacketLabel.child j 0 a).1, i.val.2⟩)
    (hweight : i.val.1 ⟨q.val, Nat.lt_succ_of_le hq⟩ ≠ 0) :
    let source : PacketLabel m := ⟨(PacketLabel.child j 0 a).1, i.val.1⟩
    ZeroSubtree A.tree source ∧ EarlierSubtreesZero A.tree (completePacketLabel source) source.1.val := by
  let target := PacketLabel.child j 0 a
  have hj : j.val < target.1.val := Nat.lt_succ_self _
  have hprefix : UnderPrefix j 0 target := ⟨hj.le, zeroPrefixChild_coord j a⟩
  have hnegative : target.2 ⟨j.val, hj⟩ < 0 := by
    change target.2 (Fin.last j.val) < 0
    simpa only [target, PacketLabel.child, Fin.snoc_last] using ha
  have htarget := earlierThanZero_of_first_negative hj hprefix hnegative
  exact (negativePrefix_mixedFiber_zeroSubtrees A B positive p q π sign htarget
    (Nat.lt_succ_of_le hq) hchildren i hs hweight).2

/-- If the only opposing children at each owning band have exponent zero,
the mixed sum vanishes on every representative of the zero prefix. -/
theorem zeroPrefix_mixedRaw_value
    (A : PacketAtlas Tag F n b) (B : Fin m → PacketAtlas Tag F n b)
    (p j : Fin m) (π : Space p.val) (sign : Bool)
    (hcollision : ∀ q, q < j → ∀ a ∈ A.tree.children sign q 0,
      ∀ c ∈ (B q).tree.children sign q 0, a + c = 0 → a = 0)
    (r : (mixedRaw A B p π sign ⟨j.castSucc, 0⟩).Representative)
    (x : ComplexSpace (n + k)) :
    (mixedRaw A B p π sign ⟨j.castSucc, 0⟩).value r x = 0 := by
  let mixed (L : List (Fin m)) : LiftedFunction Tag (n + k) :=
    L.foldr (fun q acc => liftedAdd
      (liftedRawProduct (weightFamily A p π q) (prefixFamily (B q) q 0)
        sign j.castSucc 0) acc) (liftedConstant Tag (n + k) 0)
  have hzero : ∀ (L : List (Fin m)), (∀ q ∈ L, q < j) →
      ∀ r : (mixed L).Representative, (mixed L).value r x = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ r
      rfl
    | cons q L ih =>
      intro hL r
      have hq : q < j := hL q (List.mem_cons_self ..)
      change (liftedRawProduct (weightFamily A p π q) (prefixFamily (B q) q 0)
        sign j.castSucc 0).value r.repF x + (mixed L).value r.repG x = 0
      rw [weightedProduct_value_zero_of_collisions A (B q) p q π sign (Fin.lt_def.mp hq)
        ⟨(Fin.lt_def.mp hq).le, fun _ => rfl⟩ (hcollision q hq)]
      rw [ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)), add_zero]
  exact hzero ((bandsFrom p).toList.filter fun q => q.val < j.val)
    (fun q hq => Fin.lt_def.mpr
      (of_decide_eq_true (List.mem_filter.mp hq).2)) r

/-- For a retained zero branch the local identity uses the derivative's own
slot representative and the original common domain of the mixed sum. -/
theorem derivative_zero_prefix_local_of_mixed_zero
    (A : PacketAtlas Tag F n b) (B : Fin m → PacketAtlas Tag F n b)
    (p j : Fin m) (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) (sign : Bool)
    (hreach : reachableRawPrefix A.tree sign (Nat.le_of_lt j.isLt) (0 : Space j.val))
    (hmixed : ∀ r x, x ∈ (mixedRaw A B p π sign ⟨j.castSucc, 0⟩).domain r →
      (mixedRaw A B p π sign ⟨j.castSucc, 0⟩).value r x = 0) :
    ∀ (r : (derivRaw A B p π slot sign ⟨j.castSucc, 0⟩).Representative) x,
      x ∈ (derivRaw A B p π slot sign ⟨j.castSucc, 0⟩).domain r →
      ∃ (W : Set (ComplexSpace (n + k)))
        (s : (A.raw sign ⟨j.castSucc, 0⟩).Representative),
        IsOpen W ∧ x ∈ W ∧ W ⊆ (derivRaw A B p π slot sign ⟨j.castSucc, 0⟩).domain r ∧
        (A.raw sign ⟨j.castSucc, 0⟩).tag s =
          (derivRaw A B p π slot sign ⟨j.castSucc, 0⟩).tag r ∧
        W ⊆ (A.raw sign ⟨j.castSucc, 0⟩).domain s ∧
        Set.EqOn ((derivRaw A B p π slot sign ⟨j.castSucc, 0⟩).value r)
          (complexIndependentJet [slot] ((A.raw sign ⟨j.castSucc, 0⟩).value s)) W := by
  classical
  let g := A.raw sign ⟨j.castSucc, 0⟩
  let tail := mixedRaw A B p π sign ⟨j.castSucc, 0⟩
  have hslot : derivSlotTerm A slot sign ⟨j.castSucc, 0⟩ = liftedIndependentJet g [slot] := by
    unfold derivSlotTerm
    rw [ite_eq_left hreach]
  by_cases hband : j.castSucc.val ≤ p.val
  · rw [derivRaw, ite_eq_left hband, hslot]
    intro r x hx
    exact ⟨g.domain r, r, g.domain_open r, hx, subset_rfl, rfl, subset_rfl, fun _ _ => rfl⟩
  · rw [derivRaw, ite_eq_right hband, hslot]
    intro r x hx
    let raw := liftedAdd (liftedIndependentJet g [slot]) tail
    refine ⟨raw.domain r, r.repF, raw.domain_open r, hx, subset_rfl,
      r.coherentF, Set.inter_subset_left, ?_⟩
    intro y hy
    change complexIndependentJet [slot] (g.value r.repF) y + tail.value r.repG y = _
    rw [hmixed r.repG y hy.2, add_zero]

/-- Supply the local zero-prefix identity on the original derivative raws when
the zero branches are reachable and the exponents in actual owning collisions
vanish. -/
theorem derivative_zero_prefix_identity_of_collisions
    (C Q : PacketCore Tag F n b) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (p : Fin m) (π : Space p.val)
    (hraw : ∀ sign (j : Fin m), Q.raw sign ⟨j.castSucc, 0⟩ =
      derivRaw C.toPacketAtlas (fun q => (S q slot).atlas) p π slot sign ⟨j.castSucc, 0⟩)
    (hreach : ∀ sign (j : Fin m),
      reachableRawPrefix C.tree sign (Nat.le_of_lt j.isLt) (0 : Space j.val))
    (hcollision : ∀ sign q, ∀ a ∈ C.tree.children sign q 0,
      ∀ c ∈ (S q slot).atlas.tree.children sign q 0, a + c = 0 → a = 0) :
    ZeroPrefixDerivativeIdentity C Q [slot] where
  local_identity := by
    intro sign j
    rw [hraw sign j]
    exact derivative_zero_prefix_local_of_mixed_zero C.toPacketAtlas
      (fun q => (S q slot).atlas) p j π slot sign (hreach sign j)
      (fun r x _ => zeroPrefix_mixedRaw_value C.toPacketAtlas
        (fun q => (S q slot).atlas) p j π sign
        (fun q _ => hcollision sign q) r x)

#print axioms zeroPrefixChild_earlierWeightedProduct_value
#print axioms negativeChild_owningFiber
#print axioms negativePrefix_mixedFiber_zeroSubtrees
#print axioms negativeChild_mixedFiber_zeroSubtrees
#print axioms zeroPrefix_mixedRaw_value
#print axioms derivative_zero_prefix_local_of_mixed_zero
#print axioms derivative_zero_prefix_identity_of_collisions

end Hilbert16.InversePackets.DatumEstimates
