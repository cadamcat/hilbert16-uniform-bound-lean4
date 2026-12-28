import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NegativeChildUpgrade
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformChildStep
import Hilbert16.Separation.Pending.UniformEarlierUpgrades
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
import Hilbert16.Separation.UniformRootFamily
/-!
# The uniform leaf chain along a controlled family from zero earlier subtrees

The first-band uniform prefixes, then at each coordinate of a leaf the uniform child step, as for the first paired leaf,
when only the earlier children of the leaf's prefixes are known to have zero subtrees. The exponent-zero leaf of a
packet whose negative prefixes have zero subtrees is such a leaf, whether or not its own coefficient vanishes.
Source: 03-separation.tex:1065–1116,1146–1162,1211–1299,1336–1427; 04-calculus.tex:561–575.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) :
    SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
   h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
   h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
   h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem samePacketPath_cast_right {R₁ R₂ R₃ : PacketRequest m n k b}
    {T : PacketTest F n b R₁} {U : PacketTest F n b R₂}
    {U' : PacketTest F n b R₃} (hreq : R₃ = R₂)
    (htest : hreq ▸ U' = U)
    (h : SamePacketPath T U) : SamePacketPath T U' := by
  cases hreq
  cases htest
  exact h

private theorem uniformPrefixFamily_request_cast_index {D : PacketData C}
    {p p' : Fin m} {ell : Space m} (e : p = p') (P : UniformPrefixFamily D p ell) :
    (e ▸ P).request = P.request := by
  cases e
  rfl

private theorem uniformPrefixFamily_request_cast_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) :
    (e ▸ P).request = P.request := by
  cases e
  rfl

private theorem uniformPrefixFamily_test_cast_index {D : PacketData C}
    {p p' : Fin m} {ell : Space m} (e : p = p') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ∃ hreq : (e ▸ P).request = P.request,
      hreq ▸ (e ▸ P).source.family.test q = P.source.family.test q := by
  cases e
  exact ⟨rfl, rfl⟩

private theorem uniformPrefixFamily_test_cast_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ∃ hreq : (e ▸ P).request = P.request,
      hreq ▸ (e ▸ P).source.family.test q = P.source.family.test q := by
  cases e
  exact ⟨rfl, rfl⟩

private theorem uniformPrefixFamily_anchor_eq_index {D : PacketData C}
    {p p' : Fin m} {ell : Space m} (e : p = p') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ((e ▸ P).source.family.test q).workingAnchor = (P.source.family.test q).workingAnchor := by
  cases e
  rfl

private theorem uniformPrefixFamily_anchor_eq_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ((e ▸ P).source.family.test q).workingAnchor = (P.source.family.test q).workingAnchor := by
  cases e
  rfl

private theorem uniformPrefixFamily_lift_eq_index {D : PacketData C}
    {p p' : Fin m} {ell : Space m} (e : p = p') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ((e ▸ P).source.evaluation q).lift = (P.source.evaluation q).lift := by
  cases e
  rfl

private theorem uniformPrefixFamily_lift_eq_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    ((e ▸ P).source.evaluation q).lift = (P.source.evaluation q).lift := by
  cases e
  rfl

private theorem uniformPrefixFamily_ordinary_eq_index {D : PacketData C}
    {p p' : Fin m} {ell : Space m} (e : p = p') (P : UniformPrefixFamily D p ell) :
    (e ▸ P).request.ordinary = P.request.ordinary := by
  cases e
  rfl

private theorem uniformPrefixFamily_ordinary_eq_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) :
    (e ▸ P).request.ordinary = P.request.ordinary := by
  cases e
  rfl

private theorem uniformPrefixFamily_member_eq_coeff {D : PacketData C}
    {p : Fin m} {ell ell' : Space m} (e : ell = ell') (P : UniformPrefixFamily D p ell) (q : ℕ) :
    (e ▸ P).member q = e ▸ (P.member q) := by
  cases e
  rfl

/-- Along a controlled family without retained joins whose paths are anchored at its working
anchors, whose room lies in the item domains of the first-band request, and whose room fits the
child requests of a leaf whose earlier children have zero subtrees (at every band before the last, at its exponent
and the earlier children below it, on any request whose room lies in the family's), the uniform leaf chain exists.
Source: 03-separation.tex:1065–1116,1146–1162,1211–1299,1336–1427. -/
theorem exists_uniform_leaf_chain_of_zero_earlier (D : PacketData C) (ν : Retest.FlagExponent m)
    (earlierZero : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m ν p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a))
    (successors : PacketSuccessorFamilies D)
    (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R
      (firstLeafRootRequest F R (exponentCoordinates m ν)) U → closure R.ordinary.larger ⊆ U)
    (fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
      R'.ordinary.larger ⊆ R.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m ν p ∨
        c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) →
        ∀ ε (hε : 0 < ε),
        OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε)) :
    Nonempty (UniformFirstLeafChain D ν S) := by
  classical
  let exp : Space m := exponentCoordinates m ν
  obtain ⟨P₀, ρ₀, hρ₀, hext, hord, hrel⟩ :=
    exists_uniform_root_family D ν successors R S hS no_joins anchored rootItems
  let earlierFor : ∀ (p : Fin m) (hp : p.val + 1 < m)
      (G : UniformPrefixFamily D p exp), G.request.ordinary.larger ⊆ R.ordinary.larger →
      UniformEarlierUpgrades G (exp p) := fun p hp G hG =>
    (exists_uniform_earlier_upgrades D successors G (exp p) hp (fun c hc =>
      earlierZero p c (Set.mem_Iio.mp hc.2))
      (fun c hc ε hε => fits p hp G.request hG c (Or.inr hc) ε hε)).some
  let stepChoice : ∀ (p : Fin m) (hp : p.val + 1 < m)
      (G : UniformPrefixFamily D p exp) (hG : G.request.ordinary.larger ⊆ R.ordinary.larger),
      ∃ (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update exp p (exp p)))
        (I : ∀ q, ChildIsolation (G.member q) (exp p) ((earlierFor p hp G hG).upgrades q) hp),
        (∀ q, (I q).next = P'.member q) ∧ LaterRequestExtension G.request P'.request ∧
        P'.request.ordinary.larger ⊆ G.request.ordinary.larger ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧
        ∀ q, SamePacketPath (G.source.family.test q) (P'.source.family.test q) ∧
          (P'.source.family.test q).workingAnchor = (G.source.family.test q).workingAnchor + ρ ∧
          (P'.source.evaluation q).lift = (G.source.evaluation q).lift :=
    fun p hp G hG => exists_uniform_child_step D successors G (exp p) hp (earlierFor p hp G hG)
      (fun ε hε => fits p hp G.request hG (exp p) (Or.inl rfl) ε hε)
  let stepP' : ∀ (p : Fin m) (hp : p.val + 1 < m) (G : UniformPrefixFamily D p exp)
      (hG : G.request.ordinary.larger ⊆ R.ordinary.larger),
      UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update exp p (exp p)) :=
    fun p hp G hG => (stepChoice p hp G hG).choose
  let stepI : ∀ (p : Fin m) (hp : p.val + 1 < m) (G : UniformPrefixFamily D p exp)
      (hG : G.request.ordinary.larger ⊆ R.ordinary.larger) (q : ℕ),
      ChildIsolation (G.member q) (exp p) ((earlierFor p hp G hG).upgrades q) hp :=
    fun p hp G hG => (stepChoice p hp G hG).choose_spec.choose
  let stepSpec : ∀ (p : Fin m) (hp : p.val + 1 < m) (G : UniformPrefixFamily D p exp)
      (hG : G.request.ordinary.larger ⊆ R.ordinary.larger),
      (∀ q, (stepI p hp G hG q).next = (stepP' p hp G hG).member q) ∧
      LaterRequestExtension G.request (stepP' p hp G hG).request ∧
      (stepP' p hp G hG).request.ordinary.larger ⊆ G.request.ordinary.larger ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∀ q, SamePacketPath (G.source.family.test q) ((stepP' p hp G hG).source.family.test q) ∧
        ((stepP' p hp G hG).source.family.test q).workingAnchor =
          (G.source.family.test q).workingAnchor + ρ ∧
        ((stepP' p hp G hG).source.evaluation q).lift = (G.source.evaluation q).lift :=
    fun p hp G hG => (stepChoice p hp G hG).choose_spec.choose_spec
  let updateEq : ∀ p : Fin m, Function.update exp p (exp p) = exp := by
    intro p
    funext j
    by_cases hj : j = p <;> simp [hj]
  let nodeAtS : ∀ i (hi : i < m),
      {G : UniformPrefixFamily D ⟨i, hi⟩ exp // G.request.ordinary.larger ⊆ R.ordinary.larger} :=
    fun i => Nat.rec
      (motive := fun i => (hi : i < m) →
        {G : UniformPrefixFamily D ⟨i, hi⟩ exp // G.request.ordinary.larger ⊆ R.ordinary.larger})
      (fun hi => by
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        exact ⟨hroot ▸ P₀, Set.Subset.trans
          (subset_of_eq (congrArg OrdinaryRoom.larger (uniformPrefixFamily_ordinary_eq_index hroot P₀)))
          hord⟩)
      (fun i prev hi => by
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : UniformPrefixFamily D p exp := (prev hip).1
        exact ⟨updateEq p ▸ stepP' p hp G (prev hip).2,
          Set.Subset.trans (subset_of_eq (congrArg OrdinaryRoom.larger
              (uniformPrefixFamily_ordinary_eq_coeff (updateEq p) (stepP' p hp G (prev hip).2))))
            (Set.Subset.trans (stepSpec p hp G (prev hip).2).2.2.1 (prev hip).2)⟩)
      i
  let nodeAt : ∀ i (hi : i < m), UniformPrefixFamily D ⟨i, hi⟩ exp :=
    fun i hi => (nodeAtS i hi).1
  have nodeOrd : ∀ i (hi : i < m), (nodeAt i hi).request.ordinary.larger ⊆ R.ordinary.larger :=
    fun i hi => (nodeAtS i hi).2
  have nodeAt_zero (hi : 0 < m) :
      nodeAt 0 hi =
        (show C.firstBand = (⟨0, hi⟩ : Fin m) from by
          apply Fin.ext
          exact C.firstBand_zero) ▸ P₀ := by
    rfl
  have nodeAt_succ (i : ℕ) (hi : i + 1 < m) :
      nodeAt (i + 1) hi =
        let p : Fin m := ⟨i, by omega⟩
        let hp : p.val + 1 < m := by omega
        updateEq p ▸ stepP' p hp (nodeAt i (by omega)) (nodeOrd i (by omega)) := by
    rfl
  have pathAt : ∀ i (hi : i < m) q,
      SamePacketPath (S.family.test q) ((nodeAt i hi).source.family.test q) := by
    intro i
    induction i with
    | zero =>
        intro hi q
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        rcases uniformPrefixFamily_test_cast_index hroot P₀ q with ⟨hreq, htest⟩
        exact samePacketPath_cast_right hreq htest (hrel q).1
    | succ i ih =>
        intro hi q
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : UniformPrefixFamily D p exp := nodeAt i hip
        have hprev := ih hip q
        let P' := stepP' p hp G (nodeOrd i hip)
        obtain ⟨_, _, hstep'⟩ := (stepSpec p hp G (nodeOrd i hip)).2.2.2
        have hstep := hstep' q
        rw [nodeAt_succ i hi]
        rcases uniformPrefixFamily_test_cast_coeff (updateEq p) P' q with ⟨hreq, htest⟩
        exact samePacketPath_trans hprev (samePacketPath_cast_right hreq htest hstep.1)
  have anchorAt : ∀ i (hi : i < m), ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ q,
      ((nodeAt i hi).source.family.test q).workingAnchor = (S.family.test q).workingAnchor + ρ := by
    intro i
    induction i with
    | zero =>
        intro hi
        refine ⟨ρ₀, hρ₀, fun q => ?_⟩
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        have ha := uniformPrefixFamily_anchor_eq_index hroot P₀ q
        rw [ha]
        exact (hrel q).2.1
    | succ i ih =>
        intro hi
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : UniformPrefixFamily D p exp := nodeAt i hip
        obtain ⟨ρ₀, hρ₀, hprev⟩ := ih hip
        let P' := stepP' p hp G (nodeOrd i hip)
        obtain ⟨ρ, hρ, hstep⟩ := (stepSpec p hp G (nodeOrd i hip)).2.2.2
        refine ⟨ρ₀ + ρ, add_nonneg hρ₀ hρ, fun q => ?_⟩
        rw [nodeAt_succ i hi]
        dsimp only []
        have ha := uniformPrefixFamily_anchor_eq_coeff (updateEq p) P' q
        rw [ha, (hstep q).2.1, hprev q, add_assoc]
  have liftsAt : ∀ i (hi : i < m) q,
      ((nodeAt i hi).source.evaluation q).lift = (S.evaluation q).lift := by
    intro i
    induction i with
    | zero =>
        intro hi q
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        have hlift := uniformPrefixFamily_lift_eq_index hroot P₀ q
        rw [hlift]
        exact (hrel q).2.2
    | succ i ih =>
        intro hi q
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : UniformPrefixFamily D p exp := nodeAt i hip
        have hprev := ih hip q
        let P' := stepP' p hp G (nodeOrd i hip)
        obtain ⟨_, _, hstep'⟩ := (stepSpec p hp G (nodeOrd i hip)).2.2.2
        have hstep := hstep' q
        rw [nodeAt_succ i hi]
        dsimp only []
        have hlift := uniformPrefixFamily_lift_eq_coeff (updateEq p) P' q
        rw [hlift, hstep.2.2, hprev]
  let node : ∀ p : Fin m, UniformPrefixFamily D p exp := fun p =>
    if hp : p.val = 0 then
      (Fin.ext (C.firstBand_zero.trans hp.symm)) ▸ P₀
    else nodeAt p.val p.isLt
  have node_eq (p : Fin m) : node p = nodeAt p.val p.isLt := by
    by_cases hp : p.val = 0
    · cases p with
      | mk i hi =>
        simp only at hp
        subst i
        rw [nodeAt_zero hi]
        simp [node]
    · simp [node, hp]
  have node_ord : ∀ p : Fin m, (node p).request.ordinary.larger ⊆ R.ordinary.larger := fun p => by
    rw [node_eq p]
    exact nodeOrd p.val p.isLt
  have extension : LaterRequestExtension R (node C.firstBand).request := by
    simpa [node, C.firstBand_zero] using hext
  refine ⟨{
    node := node
    extension := extension
    ordinary := node_ord
    same_path := fun p q => by
      rw [node_eq p]
      exact pathAt p.val p.isLt q
    anchor := fun p => by
      rw [node_eq p]
      exact anchorAt p.val p.isLt
    lifts := fun p q => by
      rw [node_eq p]
      exact liftsAt p.val p.isLt q
    earlier := fun p hp => earlierFor p hp (node p) (node_ord p)
    step := fun p hp q => stepI p hp (node p) (node_ord p) q
    step_next := by
      intro p hp q
      change HEq (stepI p hp (node p) (node_ord p) q).next ((node ⟨p.val + 1, hp⟩).member q)
      have key : ∀ (X : UniformPrefixFamily D p exp) (hX : X.request.ordinary.larger ⊆ R.ordinary.larger),
          X = nodeAt p.val p.isLt →
          HEq (stepI p hp X hX q).next ((node ⟨p.val + 1, hp⟩).member q) := by
        intro X hX hXeq
        subst hXeq
        rw [node_eq ⟨p.val + 1, hp⟩]
        rw [nodeAt_succ p.val hp]
        dsimp only []
        let G := nodeAt p.val p.isLt
        let P' := stepP' p hp G (nodeOrd p.val p.isLt)
        have hnext := (stepSpec p hp G (nodeOrd p.val p.isLt)).1 q
        have hmem := uniformPrefixFamily_member_eq_coeff (updateEq p) P' q
        rw [hmem, ← hnext]
        exact (rec_heq_of_heq (updateEq p) HEq.rfl).symm
      exact key (node p) (node_ord p) (node_eq p)
  }⟩

/-- The zero exponent has zero coordinates. -/
private theorem exponentCoordinates_zero_exponent :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (0 : Retest.FlagExponent (m + 1))).1 = (0 : ℝ) := rfl
    have htail0 : (ofLex (0 : Retest.FlagExponent (m + 1))).2 = (0 : Retest.FlagExponent m) := rfl
    calc exponentCoordinates (m + 1) (0 : Retest.FlagExponent (m + 1))
        = Fin.cons (0 : ℝ) (0 : Space m) := by
          simp only [exponentCoordinates, hhead, htail0, ih]
      _ = 0 := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp

/-- For a packet whose negative prefixes have zero subtrees, the earlier children of the exponent-zero leaf have zero
subtrees. Source: `04-calculus.tex:494–537`. -/
theorem zeroLeaf_earlier_zeroSubtree (positive : C.tree.array.IsPositive) (p : Fin m) (a : ℝ)
    (ha : a < exponentCoordinates m (0 : Retest.FlagExponent m) p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m 0) p) a) := by
  rw [exponentCoordinates_zero_exponent] at ha ⊢
  have hprefix : prefixCoefficients (0 : Space m) p = 0 := by
    funext l
    rfl
  rw [hprefix]
  exact negativeChild_zeroSubtree positive p (by simpa using ha)

#print axioms exists_uniform_leaf_chain_of_zero_earlier

#print axioms zeroLeaf_earlier_zeroSubtree

end Hilbert16.CleanRoom
