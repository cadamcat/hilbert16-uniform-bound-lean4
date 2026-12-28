import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpandAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # The zero-prefix raws of the derivative packets along a word, at one exponent

The decay chain of `PositiveDerivChain` read at one exponent and at finitely many labels. The first label of a pair of a
product fiber of a label is the label minus the symbol label, and the later coordinates of the symbol labels may be
negative, so the labels read are kept finitely many by caps on their coordinates: the labels reachable in a tree with
every coordinate at most a bound are finitely many, since each child set is finite below every bound, and so are their
product fibers along the finitely many words shorter than a bound, whose first labels then have their coordinates at
most a larger bound. One cap for each number of derivatives spent, zero when the whole budget `L` is spent, is fixed by
the chain and `L`. Along a sequence of lifted points, when the raw values at the reachable negative labels within the
caps decay at the exponent `A` and the symbol jets at the second labels of their product fibers grow at the exponent
`G ≥ 0`, the jets of these raws along a word `v` decay at `A - |v| G`, and the zero-prefix raw of the packet of a word
of length at most `L` differs from the jet of the word of the zero-prefix raw of the packet by a sequence decaying at
`A - (L + 1) G`. So one exponent `A`, fixed after the growth exponent `G`, gives every exponent asked at the end, and
only finitely many labels are read. Source: `04-calculus.tex:351–402,494–537`, in particular the finitely many relevant
terms at a fixed budget, `04-calculus.tex:515–519`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A label vector with every coordinate at most `B`. -/
def CoordsLE {d : ℕ} (B : ℝ) (α : Space d) : Prop := ∀ i, α i ≤ B

theorem CoordsLE.mono {d : ℕ} {B B' : ℝ} {α : Space d} (h : CoordsLE B α) (hB : B ≤ B') : CoordsLE B' α :=
  fun i => (h i).trans hB

theorem coordsLE_zero {d : ℕ} {B : ℝ} (hB : 0 ≤ B) : CoordsLE B (0 : Space d) := fun _ => hB

/-- The labels with every coordinate at most a bound reachable in a tree are finitely many. -/
theorem finite_coordsLE_reachable (T : PacketTree m n b) (sign : Bool) {d : ℕ} (hd : d ≤ m) (B : ℝ) :
    {β : Space d | reachableRawPrefix T sign hd β ∧ CoordsLE B β}.Finite := by
  induction d with
  | zero => exact Set.toFinite _
  | succ d ih =>
    have hd' : d ≤ m := by omega
    have hK := ih hd'
    have hfin := hK.biUnion (fun p _ => (T.children_left_finite sign ⟨d, by omega⟩ p B).image
      (fun c => (Fin.snoc p c : Space (d + 1))))
    apply hfin.subset
    rintro β ⟨reach, capped⟩
    have hp : Fin.init β ∈ {β : Space d | reachableRawPrefix T sign hd' β ∧ CoordsLE B β} :=
      ⟨reachableRawPrefix_init T sign reach, fun i => capped i.castSucc⟩
    exact Set.mem_biUnion hp ⟨β (Fin.last d), ⟨reachableRawPrefix_last T sign reach, capped _⟩,
      Fin.snoc_init_self β⟩

namespace DerivativeChain

variable {C : PacketCore Tag F n b} {hm : 0 < m}

/-- A cap step for the product fibers of the derivative steps along the words shorter than `L`: a larger bound `B'`
which bounds the coordinates of the first labels of the product fibers of every reachable label with its coordinates
at most `B`. -/
def FiberCapStep (Dc : DerivativeChain C hm) (L : ℕ) (B B' : ℝ) : Prop :=
  B ≤ B' ∧ ∀ (w : List (ComplexDerivativeSlot (n + k))) (slot : ComplexDerivativeSlot (n + k)) (q : Fin m)
    (sign : Bool) (e : Fin (m + 1)) (α : Space e.val), w.length < L →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → CoordsLE B α →
    ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
      (prefixFamily (Dc.symbols w slot q) q 0) sign e α, CoordsLE B' p.val.1

/-- Every bound has a cap step: the reachable labels within it are finitely many for each of the finitely many words,
slots, bands, sides and label bands, and each has a finite product fiber. -/
theorem exists_fiberCapStep (Dc : DerivativeChain C hm) (L : ℕ) (B : ℝ) : ∃ B' : ℝ, Dc.FiberCapStep L B B' := by
  classical
  set X : Set ℝ := ⋃ w ∈ {w : List (ComplexDerivativeSlot (n + k)) | w.length < L},
    ⋃ (slot : ComplexDerivativeSlot (n + k)) (q : Fin m) (sign : Bool) (e : Fin (m + 1)),
      ⋃ α ∈ {α : Space e.val | reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α ∧
        CoordsLE B α},
        Set.range (fun y : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
          (prefixFamily (Dc.symbols w slot q) q 0) sign e α × Fin e.val => y.1.val.1 y.2) with hXdef
  have hW : {w : List (ComplexDerivativeSlot (n + k)) | w.length < L}.Finite :=
    (List.finite_length_le (ComplexDerivativeSlot (n + k)) L).subset fun w (hw : w.length < L) =>
      show w.length ≤ L from le_of_lt hw
  have hX : X.Finite :=
    hW.biUnion fun w _ => Set.finite_iUnion fun slot => Set.finite_iUnion fun q => Set.finite_iUnion fun sign =>
      Set.finite_iUnion fun e => (finite_coordsLE_reachable (Dc.packet w).tree sign
        (Nat.lt_succ_iff.mp e.isLt) B).biUnion fun α _ => Set.finite_range _
  obtain ⟨M, hM⟩ := hX.bddAbove
  refine ⟨max B M, le_max_left _ _, fun w slot q sign e α hw hr hB p i => le_max_of_le_right (hM ?_)⟩
  rw [hXdef]
  refine Set.mem_biUnion hw ?_
  simp only [Set.mem_iUnion]
  exact ⟨slot, q, sign, e, α, ⟨hr, hB⟩, (p, i), rfl⟩

/-- A cap step, chosen. -/
def capStep (Dc : DerivativeChain C hm) (L : ℕ) (B : ℝ) : ℝ := Classical.choose (Dc.exists_fiberCapStep L B)

theorem capStep_spec (Dc : DerivativeChain C hm) (L : ℕ) (B : ℝ) : Dc.FiberCapStep L B (Dc.capStep L B) :=
  Classical.choose_spec (Dc.exists_fiberCapStep L B)

/-- The cap of the labels read with `j` derivatives of the budget `L` spent: zero when the whole budget is spent, one
cap step more for each derivative less. -/
def readCap (Dc : DerivativeChain C hm) (L j : ℕ) : ℝ := (Dc.capStep L)^[L - j] 0

theorem iterate_capStep_mono (Dc : DerivativeChain C hm) (L a c : ℕ) :
    (Dc.capStep L)^[a] 0 ≤ (Dc.capStep L)^[a + c] 0 := by
  induction c with
  | zero => exact le_rfl
  | succ c ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (Dc.capStep_spec L _).1

theorem readCap_anti (Dc : DerivativeChain C hm) (L : ℕ) {j j' : ℕ} (h : j ≤ j') :
    Dc.readCap L j' ≤ Dc.readCap L j := by
  unfold readCap
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left h L)
  rw [hc]
  exact Dc.iterate_capStep_mono L _ c

theorem readCap_nonneg (Dc : DerivativeChain C hm) (L j : ℕ) : 0 ≤ Dc.readCap L j := by
  have h := Dc.iterate_capStep_mono L 0 (L - j)
  rw [Nat.zero_add, Function.iterate_zero_apply] at h
  exact h

theorem readCap_succ (Dc : DerivativeChain C hm) {L j : ℕ} (hj : j < L) :
    Dc.readCap L j = Dc.capStep L (Dc.readCap L (j + 1)) := by
  unfold readCap
  have h : L - j = (L - (j + 1)) + 1 := by omega
  rw [h, Function.iterate_succ_apply']

/-- One derivative less spent: the first labels of the product fibers of a reachable label within the cap of `j + 1`
derivatives spent have their coordinates within the cap of `j`. -/
theorem fiber_readCap (Dc : DerivativeChain C hm) {L j : ℕ} (hj : j < L)
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w.length < L) (slot : ComplexDerivativeSlot (n + k)) (q : Fin m)
    {sign : Bool} {e : Fin (m + 1)} {α : Space e.val}
    (hr : reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α)
    (hα : CoordsLE (Dc.readCap L (j + 1)) α)
    (p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
      (prefixFamily (Dc.symbols w slot q) q 0) sign e α) :
    CoordsLE (Dc.readCap L j) p.val.1 := by
  rw [Dc.readCap_succ hj]
  exact (Dc.capStep_spec L _).2 w slot q sign e α hw hr hα p

/-- The labels read below the words of length at most `L`: every coordinate within the cap of no derivative spent. -/
def ReadLabel (Dc : DerivativeChain C hm) (L : ℕ) {d : ℕ} (α : Space d) : Prop := CoordsLE (Dc.readCap L 0) α

theorem readLabel_of_coordsLE (Dc : DerivativeChain C hm) {L j d : ℕ} {α : Space d}
    (h : CoordsLE (Dc.readCap L j) α) : Dc.ReadLabel L α :=
  h.mono (Dc.readCap_anti L (Nat.zero_le j))

theorem readLabel_zero (Dc : DerivativeChain C hm) (L : ℕ) {d : ℕ} : Dc.ReadLabel L (0 : Space d) :=
  coordsLE_zero (Dc.readCap_nonneg L 0)

/-- A label with no positive coordinate is read. -/
theorem readLabel_of_nonpos (Dc : DerivativeChain C hm) (L : ℕ) {d : ℕ} {α : Space d} (h : ∀ i, α i ≤ 0) :
    Dc.ReadLabel L α :=
  fun i => (h i).trans (Dc.readCap_nonneg L 0)

/-- The reachable labels read are finitely many. -/
theorem finite_readLabel_reachable (Dc : DerivativeChain C hm) (L : ℕ) (T : PacketTree m n b) (sign : Bool) {d : ℕ}
    (hd : d ≤ m) : {β : Space d | reachableRawPrefix T sign hd β ∧ Dc.ReadLabel L β}.Finite :=
  finite_coordsLE_reachable T sign hd _

/-- Along a sequence of lifted points at which the derivative raws at the zero and negative labels read of a band have
representatives, with the raw values at the reachable negative labels read decaying at `A` and the symbol jets at the
second labels of their product fibers growing at `G ≥ 0`, for the packets of the words of length at most `L`, the jets
of the raws at the reachable negative labels within the cap of `|v|` derivatives spent along a word `v` decay at
`A - |v| G`, when the length of `v` added to that of the packet's word is at most `L`. Source: `04-calculus.tex:504–534`. -/
theorem decayAt_negative (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) {A G : ℝ} (hG : 0 ≤ G) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α → Dc.ReadLabel L α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowthAt G (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z) :
    ∀ (v w : List (ComplexDerivativeSlot (n + k))) (α : Space e.val), v.length + w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α →
      CoordsLE (Dc.readCap L v.length) α →
      DecayAt (A - v.length * G) (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) v) Z := by
  suffices main : ∀ (M : ℕ) (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ M →
      ∀ w (α : Space e.val), v.length + w.length ≤ L →
        reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
        FirstNegative α → CoordsLE (Dc.readCap L v.length) α →
        DecayAt (A - v.length * G) (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) v) Z from
    fun v => main v.length v le_rfl
  intro M
  induction M with
  | zero =>
    intro v hv w α hvw hreach hneg hnp
    have hv0 : v = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hv)
    subst hv0
    simpa using values w α (by simpa using hvw) hreach hneg (Dc.readLabel_of_coordsLE hnp)
  | succ M ih =>
    intro v hv w α hvw hreach hneg hnp
    rcases List.eq_nil_or_concat v with rfl | ⟨v', slot, rfl⟩
    · simpa using values w α (by simpa using hvw) hreach hneg (Dc.readLabel_of_coordsLE hnp)
    rw [List.concat_eq_append] at hv hvw hnp ⊢
    have hlenR : (((v' ++ [slot]).length : ℕ) : ℝ) = (v'.length : ℝ) + 1 := by simp
    rw [hlenR]
    rw [List.length_append, List.length_singleton] at hv hvw hnp
    have hv' : v'.length ≤ M := by omega
    have hread := Dc.readLabel_of_coordsLE hnp
    have next := ih v' hv' (slot :: w) α (by rw [List.length_cons]; omega)
      (reachableRawPrefix_mono hreach fun i π c hc => Dc.children_step w slot sign i π c hc) hneg
      (hnp.mono (Dc.readCap_anti L (Nat.le_succ _)))
    have repsD : ∀ᶠ q in atTop, Nonempty (RepresentativeAt
        (derivRaw (Dc.packet w).toPacketAtlas (Dc.symbols w slot) ⟨0, hm⟩ 0 slot sign ⟨e, α⟩) (t q) (x q)) :=
      (reps w slot α (by omega) (Or.inr hneg) hread hreach).mono fun q h => by rw [← Dc.raw_step]; exact h
    have mixed := decayAt_mixedJet (Dc.packet w).toPacketAtlas (Dc.symbols w slot) hm slot sign e α t x Z v'
      (a := A - ((v'.length : ℝ) + 1) * G) (G := G)
      repsD (Or.inr hneg) (fun q => Dc.symbol_nonneg w slot q sign)
      (fun q _ p hβn u hu => by
        obtain ⟨reach₁, -, -⟩ := (Set.Finite.mem_toFinset _).mp p.property
        have hnp₁ := Dc.fiber_readCap (j := v'.length) (by omega) (w := w) (by omega) slot q hreach hnp p
        have h := ih u (hu.trans hv') w p.val.1 (by omega) reach₁ hβn (hnp₁.mono (Dc.readCap_anti L hu))
        have hlen : (u.length : ℝ) ≤ v'.length := by exact_mod_cast hu
        exact h.mono (by nlinarith) hZ)
      (fun q hq p u hu => growth w slot q (by omega) hq α (Or.inr hneg) hread hreach p u (by omega))
    have nextM : DecayAt (A - ((v'.length : ℝ) + 1) * G)
        (fun q => germJet ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q) v') Z :=
      next.mono (by nlinarith) hZ
    refine (nextM.sub mixed).congr ?_
    filter_upwards [repsD] with q ⟨r⟩
    rw [germJet_slot_eq (Dc.packet w).toPacketAtlas (Dc.symbols w slot) hm slot sign e α r hreach v', Dc.raw_step]

/-- Under the same premises, with the zero prefixes reachable in every packet of the chain, the zero-prefix raw of the
packet of `u ++ w` along `v` differs from that of the packet of `w` along `v ++ u` by a sequence decaying at
`A - (L + 1) G`, when the three lengths add up to at most `L`. Source: `04-calculus.tex:356–402,494–537`. -/
theorem decayAt_zero_shift (Dc : DerivativeChain C hm) (L : ℕ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) {A G : ℝ} (hG : 0 ≤ G) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q)
    (reps : ∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q)))
    (values : ∀ w (α : Space e.val), w.length ≤ L →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α → Dc.ReadLabel L α →
      DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z)
    (growth : ∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
      reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
      ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
        (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
      ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
        ExpGrowthAt G (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z)
    (zeroReach : ∀ w, reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val)) :
    ∀ (u w v : List (ComplexDerivativeSlot (n + k))), u.length + w.length + v.length ≤ L →
      DecayAt (A - ((L : ℝ) + 1) * G) (fun q => germJet ((Dc.packet (u ++ w)).raw sign ⟨e, 0⟩) (t q) (x q) v -
        germJet ((Dc.packet w).raw sign ⟨e, 0⟩) (t q) (x q) (v ++ u)) Z := by
  have negative := Dc.decayAt_negative L sign e t x Z hG hZ reps values growth
  have zeroRead : Dc.ReadLabel L (0 : Space e.val) := Dc.readLabel_zero L
  intro u
  induction u with
  | nil =>
    intro w v _
    exact (DecayAt.zero).congr (Eventually.of_forall fun q => by simp)
  | cons s u ih =>
    intro w v huv
    rw [List.length_cons] at huv
    have hlen : (u ++ w).length = u.length + w.length := List.length_append
    have repsD : ∀ᶠ q in atTop, Nonempty (RepresentativeAt
        (derivRaw (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) ⟨0, hm⟩ 0 s sign ⟨e, 0⟩) (t q) (x q)) :=
      (reps (u ++ w) s 0 (by omega) (Or.inl rfl) zeroRead (zeroReach _)).mono fun q h => by
        rw [← Dc.raw_step]; exact h
    have mixed := decayAt_mixedJet (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) hm s sign e 0 t x Z v
      (a := A - ((L : ℝ) + 1) * G) (G := G) repsD (Or.inl rfl) (fun q => Dc.symbol_nonneg (u ++ w) s q sign)
      (fun q _ p hβn u' hu' => by
        obtain ⟨reach₁, -, -⟩ := (Set.Finite.mem_toFinset _).mp p.property
        have hnp₁ := Dc.fiber_readCap (j := u'.length) (by omega) (w := u ++ w) (by omega) s q (zeroReach _)
          (coordsLE_zero (Dc.readCap_nonneg L _)) p
        have h := negative u' (u ++ w) p.val.1 (by omega) reach₁ hβn hnp₁
        have hlenu : (u'.length : ℝ) ≤ L := by exact_mod_cast (by omega : u'.length ≤ L)
        exact h.mono (by nlinarith) hZ)
      (fun q hq p u' hu' => growth (u ++ w) s q (by omega) hq 0 (Or.inl rfl) zeroRead (zeroReach _) p u' (by omega))
    have hv : (v ++ [s]).length = v.length + 1 := by rw [List.length_append, List.length_singleton]
    refine (mixed.add (ih w (v ++ [s]) (by omega))).congr ?_
    filter_upwards [repsD] with q ⟨r⟩
    have step := germJet_slot_eq (Dc.packet (u ++ w)).toPacketAtlas (Dc.symbols (u ++ w) s) hm s sign e 0 r
      (zeroReach _) v
    rw [← Dc.raw_step] at step
    have hassoc : v ++ [s] ++ u = v ++ s :: u := by simp
    change germJet ((Dc.packet (s :: (u ++ w))).raw sign ⟨e, 0⟩) (t q) (x q) v -
        germJet ((Dc.packet w).raw sign ⟨e, 0⟩) (t q) (x q) (v ++ s :: u) = _
    rw [← hassoc, step]
    ring

/-- The premises of the decay at one exponent along a sequence of lifted points at the labels of one band, for the
packets of the words of length at most `L`: representatives of the derivative raws at the reachable zero and negative
labels read, decay at `A` of the raw values at those negative labels and growth at `G` of the symbol jets at the second
labels of their product fibers. -/
def DecayAlongAt (Dc : DerivativeChain C hm) (L : ℕ) (A G : ℝ) (sign : Bool) (e : Fin (m + 1)) (t : ℕ → Tag)
    (x : ℕ → ComplexSpace (n + k)) (Z : ℕ → ℝ) : Prop :=
  (∀ w slot (α : Space e.val), w.length < L → (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    ∀ᶠ q in atTop, Nonempty (RepresentativeAt ((Dc.packet (slot :: w)).raw sign ⟨e, α⟩) (t q) (x q))) ∧
  (∀ w (α : Space e.val), w.length ≤ L →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α → FirstNegative α → Dc.ReadLabel L α →
    DecayAt A (fun q => germJet ((Dc.packet w).raw sign ⟨e, α⟩) (t q) (x q) []) Z) ∧
  (∀ w slot (q : Fin m), w.length < L → q ∈ mixedBands hm e → ∀ α : Space e.val,
    (α = 0 ∨ FirstNegative α) → Dc.ReadLabel L α →
    reachableRawPrefix (Dc.packet w).tree sign (Nat.lt_succ_iff.mp e.isLt) α →
    ∀ p : RawProductIndex (weightFamily (Dc.packet w).toPacketAtlas ⟨0, hm⟩ 0 q)
      (prefixFamily (Dc.symbols w slot q) q 0) sign e α,
    ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ L →
      ExpGrowthAt G (fun i => germJet ((Dc.symbols w slot q).raw sign ⟨e, p.val.2⟩) (t i) (x i) u) Z)

/-- The asymptotic identity of the zero-prefix raws along a word of length at most `L` at the exponent
`A - (L + 1) G`, from the premises of the decay at one exponent. -/
theorem decayAt_word_of (Dc : DerivativeChain C hm) {L : ℕ} {A G : ℝ} {sign : Bool} {e : Fin (m + 1)}
    {t : ℕ → Tag} {x : ℕ → ComplexSpace (n + k)} {Z : ℕ → ℝ}
    (reach : reachableRawPrefix C.tree sign (Nat.lt_succ_iff.mp e.isLt) (0 : Space e.val)) (hG : 0 ≤ G)
    (hZ : ∀ᶠ q in atTop, 0 ≤ Z q) (h : Dc.DecayAlongAt L A G sign e t x Z)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word.length ≤ L) :
    DecayAt (A - ((L : ℝ) + 1) * G) (fun q => germJet ((Dc.packet word).raw sign ⟨e, 0⟩) (t q) (x q) [] -
      germJet (C.raw sign ⟨e, 0⟩) (t q) (x q) word) Z := by
  have h' := Dc.decayAt_zero_shift L sign e t x Z hG hZ h.1 h.2.1 h.2.2
    (Dc.zero_reach_of_reach reach) word [] [] (by simpa using hword)
  simp only [List.append_nil, List.nil_append] at h'
  rw [Dc.empty] at h'
  exact h'

end DerivativeChain

#print axioms finite_coordsLE_reachable
#print axioms DerivativeChain.exists_fiberCapStep
#print axioms DerivativeChain.readCap_anti
#print axioms DerivativeChain.readCap_nonneg
#print axioms DerivativeChain.fiber_readCap
#print axioms DerivativeChain.finite_readLabel_reachable
#print axioms DerivativeChain.decayAt_negative
#print axioms DerivativeChain.decayAt_zero_shift
#print axioms DerivativeChain.decayAt_word_of

end Hilbert16.CleanRoom
