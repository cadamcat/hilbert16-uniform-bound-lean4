import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.CleanRoom.Calculus.PositiveJointFixed
import Hilbert16.CleanRoom.Calculus.PositiveFreeFixed
/-! # The joint source of the decay after a free derivative at leaves fixed by the words

The leaf of the earliest free index `l` of a word has one exponent `a > 0` at the node of `l`, below every positive
child of the zero prefix at that node in the packets of the words up to a length (finitely many left-finite child sets,
so `a` is fixed by the words). Then every earlier child of the leaf has a zero subtree in the packet of the word: before
the node and below zero by positivity, the zero child at the node by the free derivative (named premise of the chain,
`04-calculus.tex:588–592`), and every label through `a` or a positive coordinate below it at the node because these are
no children there (`absent_leaf`). So one small closed ball about the germ serves the terminal families along certified
families at the free leaves and at the read leaves together, and with the joint transport into that ball the joint
source of the free decay at one exponent follows.
Source: `03-separation.tex:91–112,1094–1166,1211–1427`; `04-calculus.tex:575–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
  Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

/-- In a positive packet whose zero child at a node has a zero subtree, the leaf with one exponent `a > 0` at the node,
below every positive child of the zero prefix there, has zero earlier subtrees at every band. -/
theorem earlierZero_of_free (positive : C.tree.array.IsPositive) {node : Fin m}
    (zero : ZeroSubtree C.tree (PacketLabel.child node 0 0)) {a : ℝ} (ha : 0 < a)
    (below : ∀ (sign : Bool) (c : ℝ), c ∈ C.tree.children sign node 0 → 0 < c → a < c)
    (p : Fin m) (c : ℝ) (hc : c < (Pi.single node a : Space m) p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (Pi.single node a) p) c) := by
  have hsingle : ∀ i : Fin m, i < node → (Pi.single node a : Space m) i = 0 := fun i hi => by
    simp [ne_of_lt hi]
  rcases lt_or_ge node p with hnp | hpn
  · -- after the node: every label of the subtree passes through `a` at the node, which is no child there
    intro sign ν extension
    have hpre : ∀ i : Fin m, i < p → exponentCoordinates m ν i = (Pi.single node a : Space m) i := by
      intro i hi
      have hi' : i.val < p.val := hi
      have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
      change exponentCoordinates m ν i = (Fin.snoc (prefixCoefficients (Pi.single node a) p) c :
        Space (p.val + 1)) ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
      rw [Fin.snoc_castSucc] at member
      exact member
    have hnode : exponentCoordinates m ν node = a := by
      rw [hpre node hnp]
      simp
    have hzero : PacketLabel.takePrefix (exponentCoordinates m ν) node = 0 := by
      funext i
      have hi : (⟨i.val, lt_trans i.isLt node.isLt⟩ : Fin m) < node := Fin.lt_def.mpr i.isLt
      exact (hpre _ (hi.trans hnp)).trans (hsingle _ hi)
    have h := C.tree.absent_leaf sign (exponentCoordinates m ν) node (by
      rw [hzero, hnode]
      intro hmem
      exact lt_irrefl a (below sign a hmem ha))
    simpa only [exponentOfCoordinates_coordinates] using h
  · have hpre0 : prefixCoefficients (Pi.single node a : Space m) p = 0 := prefixCoefficients_lastZero hpn hsingle
    rw [hpre0]
    have hzero_pre : prefixCoefficients (0 : Space m) p = 0 := by
      funext i
      rfl
    rcases lt_or_ge c 0 with hneg | hnn
    · have h := earlierZero_of_firstNegative positive (Or.inl rfl) p c (by simpa using hneg)
      rwa [hzero_pre] at h
    · rcases lt_or_eq_of_le hpn with hlt | rfl
      · exfalso
        have h0 : (Pi.single node a : Space m) p = 0 := hsingle p hlt
        linarith
      · have hca : c < a := by simpa using hc
        rcases lt_or_eq_of_le hnn with hpos | rfl
        · -- a positive coordinate below `a` at the node: no child there
          intro sign ν extension
          have hpre : ∀ i : Fin m, i < p → exponentCoordinates m ν i = 0 := by
            intro i hi
            have hi' : i.val < p.val := hi
            have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
            change exponentCoordinates m ν i = (Fin.snoc (0 : Space p.val) c : Space (p.val + 1))
              ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
            rw [Fin.snoc_castSucc] at member
            exact member
          have hp : exponentCoordinates m ν p = c := by
            have active := extension (Fin.last p.val)
            change exponentCoordinates m ν p = (Fin.snoc (0 : Space p.val) c : Space (p.val + 1)) (Fin.last p.val)
              at active
            rw [Fin.snoc_last] at active
            exact active
          have hzero : PacketLabel.takePrefix (exponentCoordinates m ν) p = 0 := by
            funext i
            exact hpre _ (Fin.lt_def.mpr i.isLt)
          have h := C.tree.absent_leaf sign (exponentCoordinates m ν) p (by
            rw [hzero, hp]
            intro hmem
            exact lt_irrefl a ((below sign c hmem hpos).trans hca))
          simpa only [exponentOfCoordinates_coordinates] using h
        · exact zero

/-- The last coordinate of the vector of the free leaf of exponent `a` is its last exponent. -/
theorem freeLeafAt_last (hm : 0 < m) (node : Fin m) (a : ℝ) :
    (Pi.single node a : Space m) (lastBand hm) = (freeLeafAt hm node a).2 := by
  unfold freeLeafAt
  by_cases hn : node < lastBand hm
  · rw [if_pos hn]
    simp [Pi.single_apply, ne_of_gt hn]
  · rw [if_neg hn]
    have he : node = lastBand hm := le_antisymm (lastBand_ge hm node) (not_lt.mp hn)
    rw [he]
    simp

variable {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m}

/-- The zero child at the node of the earliest free index of a word has a zero subtree in the packet of the word
(named premise of the chain): the free derivative kills the terms whose first active index is after the node.
Source: `04-calculus.tex:588–592`. -/
def FreeZeroSubtrees (Dc : DerivativeChain C hm) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (l : Fin k), EarliestFreeDerivative (F := F) w l →
    ZeroSubtree (Dc.packet w).tree (PacketLabel.child (F.freeNode l) 0 0)

/-- One exponent `a > 0` below every positive child of the zero prefix at every node in the packets of the words up to
a length: the child sets are left-finite and the words, sides and nodes are finitely many. -/
theorem exists_free_exponent (Dc : DerivativeChain C hm) (L : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ L →
      ∀ (sign : Bool) (node : Fin m) (c : ℝ), c ∈ (Dc.packet w).tree.children sign node 0 → 0 < c → a < c := by
  classical
  set X : Set ℝ := ⋃ w ∈ {w : List (ComplexDerivativeSlot (n + k)) | w.length ≤ L},
    ⋃ (sign : Bool) (node : Fin m), (Dc.packet w).tree.children sign node 0 ∩ Set.Iic 1 with hX
  have hfin : X.Finite := (List.finite_length_le _ L).biUnion fun w _ =>
    Set.finite_iUnion fun sign => Set.finite_iUnion fun node =>
      (Dc.packet w).tree.children_left_finite sign node 0 1
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on (hfin.inter_of_left (Set.Ioi 0)) id (fun x hx => hx.2)
  refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) one_half_pos, fun w hw sign node c hc hpos => ?_⟩
  by_cases hc1 : c ≤ 1
  · have hmem : c ∈ X ∩ Set.Ioi 0 := by
      refine ⟨?_, hpos⟩
      rw [hX]
      exact Set.mem_biUnion (x := w) hw (Set.mem_iUnion.mpr ⟨sign, Set.mem_iUnion.mpr ⟨node, ⟨hc, hc1⟩⟩⟩)
    have h := hδle c hmem
    simp only [id] at h
    linarith [min_le_left (δ / 2) (1 / 2)]
  · linarith [min_le_right (δ / 2) (1 / 2)]

/-- The free leaves of exponent `a` of the words up to a length: each word with the leaf of exponent `a` at the node of
an earliest free index. -/
def FreeLeaves (Dc : DerivativeChain C hm) (L : ℕ) (a : ℝ) :
    Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) :=
  {x | x.1.length ≤ L ∧ ∃ l : Fin k, EarliestFreeDerivative (F := F) x.1 l ∧ x.2 = freeLeafAt hm (F.freeNode l) a}

/-- The free leaves are finitely many. -/
theorem finite_freeLeaves (Dc : DerivativeChain C hm) (L : ℕ) (a : ℝ) : (FreeLeaves Dc L a).Finite := by
  refine ((List.finite_length_le (ComplexDerivativeSlot (n + k)) L).biUnion fun w _ =>
    Set.finite_range fun l : Fin k => (w, freeLeafAt hm (F.freeNode l) a)).subset ?_
  rintro ⟨w, y⟩ ⟨hw, l, -, hy⟩
  refine Set.mem_biUnion (x := w) hw ⟨l, ?_⟩
  simp only at hy
  rw [hy]

end Hilbert16.CleanRoom
