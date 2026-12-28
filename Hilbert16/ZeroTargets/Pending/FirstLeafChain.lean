import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Normalization
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.ZeroTargets.EarlierFold
import Hilbert16.ZeroTargets.Pending.FirstLeafNormalization
import Hilbert16.ZeroTargets.PrelimPackage
import Hilbert16.ZeroTargets.SubtreePrelim
/-!
Zero subtrees: the first-leaf chain from its first-band prefix.
Source: 03-separation.tex:1065–1116,1211–1299.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint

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

private theorem selectedPrefix_test_cast_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    ∃ hreq : (V.state (e ▸ G).history).request = (V.state G.history).request,
      hreq ▸ (e ▸ G).test = G.test := by
  cases e
  exact ⟨rfl, rfl⟩

private theorem selectedPrefix_test_cast_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    ∃ hreq : (V.state (e ▸ G).history).request = (V.state G.history).request,
      hreq ▸ (e ▸ G).test = G.test := by
  cases e
  exact ⟨rfl, rfl⟩

private theorem selectedPrefix_anchor_eq_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    (e ▸ G).test.workingAnchor = G.test.workingAnchor := by
  cases e
  rfl

private theorem selectedPrefix_anchor_eq_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    (e ▸ G).test.workingAnchor = G.test.workingAnchor := by
  cases e
  rfl

private theorem selectedPrefix_lift_eq_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    ((e ▸ G).evaluation ()).lift = ((G.evaluation ()).lift) := by
  cases e
  rfl

private theorem selectedPrefix_lift_eq_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    ((e ▸ G).evaluation ()).lift = ((G.evaluation ()).lift) := by
  cases e
  rfl

theorem firstLeafIsolation_of_root (D : PacketData C) (V : PacketPathSupply C D)
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν) (h : V.History)
    (G₀ : SelectedCoupledPrefix V C.firstBand (exponentCoordinates m ν))
    (hext : LaterRequestExtension (V.state h).request G₀.request)
    (hpath : SamePacketPath ((V.state h).family.test ()) G₀.test)
    (hanchor : ((V.state h).family.test ()).workingAnchor ≤ G₀.test.workingAnchor)
    (hlifts : (G₀.evaluation ()).lift = ((V.state h).evaluation ()).lift) :
    Nonempty (FirstLeafIsolation V ν h) := by
  classical
  let exp : Space m := exponentCoordinates m ν
  let earlierFor : ∀ (p : Fin m) (hp : p.val + 1 < m)
      (G : SelectedCoupledPrefix V p exp),
      EarlierChildrenUpgraded G (exp p) := by
    intro p hp G
    apply earlierUpgrades_of_step
    intro c hc below
    apply Classical.choice
    have belowC : EarlierChildrenUpgraded G c := by
      intro c' hc'
      apply below c'
      · exact ⟨hc'.1, Set.mem_Iio.mpr
          (lt_trans (Set.mem_Iio.mp hc'.2) (Set.mem_Iio.mp hc.2))⟩
      · exact Set.mem_Iio.mp hc'.2
    apply earlierChildUpgrade_of_prelim (earlier := belowC) (hp := hp)
    · exact firstPaired_earlier_child first p c (Set.mem_Iio.mp hc.2)
    · intro I B
      exact Packages.separation_zero_subtree_preliminary D V I.next.coupled
        (SelectedCoupledFamily.singleton I.next) I.next.control B
        (coupledSubtreeZero_of_child_zero
          (firstPaired_earlier_child first p c (Set.mem_Iio.mp hc.2)))
  let stepFor : ∀ (p : Fin m) (hp : p.val + 1 < m)
      (G : SelectedCoupledPrefix V p exp),
      ChildIsolation G (exp p) (earlierFor p hp G) hp := by
    intro p hp G
    exact (Packages.separation_finite_child_isolation G (exp p)
      (earlierFor p hp G) hp).some
  let updateEq : ∀ p : Fin m, Function.update exp p (exp p) = exp := by
    intro p
    funext j
    by_cases hj : j = p <;> simp [hj]
  let nodeAt : ∀ i (hi : i < m), SelectedCoupledPrefix V ⟨i, hi⟩ exp :=
    fun i => Nat.rec
      (motive := fun i => (hi : i < m) → SelectedCoupledPrefix V ⟨i, hi⟩ exp)
      (fun hi => by
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        exact hroot ▸ G₀)
      (fun i prev hi => by
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : SelectedCoupledPrefix V p exp := prev hip
        let I := stepFor p hp G
        exact updateEq p ▸ I.next)
      i
  have nodeAt_zero (hi : 0 < m) :
      nodeAt 0 hi =
        (show C.firstBand = (⟨0, hi⟩ : Fin m) from by
          apply Fin.ext
          exact C.firstBand_zero) ▸ G₀ := by
    rfl
  have nodeAt_succ (i : ℕ) (hi : i + 1 < m) :
      nodeAt (i + 1) hi =
        let p : Fin m := ⟨i, by omega⟩
        let hp : p.val + 1 < m := by omega
        updateEq p ▸ (stepFor p hp (nodeAt i (by omega))).next := by
    rfl
  have pathAt : ∀ i (hi : i < m),
      SamePacketPath ((V.state h).family.test ()) (nodeAt i hi).test := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        rcases selectedPrefix_test_cast_index hroot G₀ with ⟨hreq, htest⟩
        exact samePacketPath_cast_right hreq htest hpath
    | succ i ih =>
        intro hi
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : SelectedCoupledPrefix V p exp := nodeAt i hip
        have hprev := ih hip
        have hstep := (stepFor p hp G).same_path
        rw [nodeAt_succ i hi]
        let I := stepFor p hp G
        rcases selectedPrefix_test_cast_coeff (updateEq p) I.next with ⟨hreq, htest⟩
        exact samePacketPath_trans hprev (samePacketPath_cast_right hreq htest hstep)
  have anchorAt : ∀ i (hi : i < m),
      ((V.state h).family.test ()).workingAnchor ≤ (nodeAt i hi).test.workingAnchor := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        have ha : (hroot ▸ G₀).test.workingAnchor = G₀.test.workingAnchor :=
          selectedPrefix_anchor_eq_index hroot G₀
        rw [ha]
        exact hanchor
    | succ i ih =>
        intro hi
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : SelectedCoupledPrefix V p exp := nodeAt i hip
        have hprev := ih hip
        let I := stepFor p hp G
        rw [nodeAt_succ i hi]
        dsimp only []
        change ((V.state h).family.test ()).workingAnchor ≤
          (updateEq p ▸ I.next).test.workingAnchor
        have ha : (updateEq p ▸ I.next).test.workingAnchor = I.next.test.workingAnchor :=
          selectedPrefix_anchor_eq_coeff (updateEq p) I.next
        rw [ha]
        exact le_trans hprev I.anchor
  have liftsAt : ∀ i (hi : i < m),
      ((nodeAt i hi).evaluation ()).lift = ((V.state h).evaluation ()).lift := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hroot : C.firstBand = (⟨0, hi⟩ : Fin m) := by
          apply Fin.ext
          exact C.firstBand_zero
        rw [nodeAt_zero hi]
        have hlift : ((hroot ▸ G₀).evaluation ()).lift = ((G₀.evaluation ()).lift) :=
          selectedPrefix_lift_eq_index hroot G₀
        rw [hlift]
        exact hlifts
    | succ i ih =>
        intro hi
        have hip : i < m := by omega
        let p : Fin m := ⟨i, hip⟩
        have hp : p.val + 1 < m := by simpa [p] using hi
        let G : SelectedCoupledPrefix V p exp := nodeAt i hip
        have hprev := ih hip
        let I := stepFor p hp G
        rw [nodeAt_succ i hi]
        dsimp only []
        change ((updateEq p ▸ I.next).evaluation ()).lift = ((V.state h).evaluation ()).lift
        have hlift : ((updateEq p ▸ I.next).evaluation ()).lift = ((I.next.evaluation ()).lift) :=
          selectedPrefix_lift_eq_coeff (updateEq p) I.next
        rw [hlift, I.lifts]
        exact hprev
  let node : ∀ p : Fin m, SelectedCoupledPrefix V p exp := fun p =>
    if hp : p.val = 0 then
      (Fin.ext (C.firstBand_zero.trans hp.symm)) ▸ G₀
    else nodeAt p.val p.isLt
  have node_eq (p : Fin m) : node p = nodeAt p.val p.isLt := by
    by_cases hp : p.val = 0
    · cases p with
      | mk i hi =>
        simp only at hp
        subst i
        simp [node, nodeAt]
    · simp [node, hp]
  let terminalEarlier : EarlierTerminalZero
      (nodeAt (packetLastBand C).val (packetLastBand C).isLt)
      (exp (packetLastBand C)) := by
    intro c hc sign
    have hca : c < exp (packetLastBand C) := Set.mem_Iio.mp hc.2
    have hbefore : ∀ i : Fin m, i < packetLastBand C →
        (Function.update exp (packetLastBand C) c) i = exp i := by
      intro i hi
      have hne : i ≠ packetLastBand C := ne_of_lt hi
      simp [Function.update_of_ne hne]
    have hstrict : (Function.update exp (packetLastBand C) c) (packetLastBand C) <
        exp (packetLastBand C) := by
      simp [hca]
    have hlt := exponentOfCoordinates_lt_of_first_difference
      (Function.update exp (packetLastBand C) c) exp (packetLastBand C) hbefore hstrict
    have hltν : exponentOfCoordinates m (Function.update exp (packetLastBand C) c) < ν := by
      simpa only [exp, exponentOfCoordinates_coordinates] using hlt
    exact first.2 sign (exponentOfCoordinates m (Function.update exp (packetLastBand C) c)) hltν
  let terminal := (Packages.separation_terminal_isolation
    (nodeAt (packetLastBand C).val (packetLastBand C).isLt)
    (exp (packetLastBand C)) (packetLastBand_last C) terminalEarlier).some
  have terminalEarlierForNode : EarlierTerminalZero (node (packetLastBand C))
      (exp (packetLastBand C)) := by
    rw [node_eq]
    exact terminalEarlier
  have terminalForNode : TerminalIsolation (node (packetLastBand C))
      (exp (packetLastBand C)) (packetLastBand_last C) terminalEarlierForNode := by
    rw [node_eq]
    exact terminal
  obtain ⟨terminalCut, hwin⟩ :=
    Hilbert16.PackageProofs.FirstLeafIsolation.exists_terminal_in_window terminalForNode
  refine ⟨{
    node := node
    extension := by simpa [node, C.firstBand_zero] using hext
    same_path := fun p => by
      rw [node_eq p]
      exact pathAt p.val p.isLt
    anchor := fun p => by
      rw [node_eq p]
      exact anchorAt p.val p.isLt
    lifts := fun p => by
      rw [node_eq p]
      exact liftsAt p.val p.isLt
    earlier := fun p hp => earlierFor p hp (node p)
    step := fun p hp => stepFor p hp (node p)
    step_next := by
      intro p hp
      change HEq (stepFor p hp (node p)).next (node ⟨p.val + 1, hp⟩)
      rw [node_eq p, node_eq ⟨p.val + 1, hp⟩]
      rw [nodeAt_succ p.val hp]
      dsimp only []
      let I := stepFor p hp (nodeAt p.val p.isLt)
      change HEq I.next (updateEq p ▸ I.next)
      exact (rec_heq_of_heq (updateEq p) HEq.rfl).symm
    terminal_earlier := terminalEarlierForNode
    terminal := terminalCut
    normalization := terminal_first_leaf_normalization terminalCut hwin
  }⟩

end Hilbert16.ZeroTargets
